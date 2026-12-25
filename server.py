"""
AI Music Studio - a private music studio (DAW) that Claude operates for you.

Claude connects at   https://YOUR-SITE/<STUDIO_KEY>/mcp
You upload vocals at https://YOUR-SITE/upload
Finished songs are   https://YOUR-SITE/tracks/<song>.mp3

The web server stays small. Every heavy audio job runs in a separate short-lived
process, so the studio fits on a free 512 MB host.
"""

import difflib
import functools
import hashlib
import hmac
import html
import json
import math
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import zipfile
from pathlib import Path
from typing import Annotated, Literal

# ----------------------------------------------------------------------------
# 1. SETTINGS
# ----------------------------------------------------------------------------

BASE = Path(os.environ.get("STUDIO_DIR", "/app"))
SOUNDFONT = Path(os.environ.get("SOUNDFONT", str(BASE / "soundfont.sf2")))
UPLOADS = BASE / "uploads"
SAMPLES = BASE / "samples"  # built-in public domain sounds from the Sonic Pi project
TRACKS = BASE / "tracks"
PROJECTS = BASE / "projects"
CACHE = BASE / "cache"

PORT = int(os.environ.get("PORT") or 7860)
SR = 44100
BLOCK = 1 << 17  # audio is mixed about 3 seconds at a time to save memory
SCAN = 2048
LISTEN_RATE, LISTEN_HOP = 22050, 256  # what librosa hears when it follows a voice
MAX_SONG_SECONDS = 15 * 60
MAX_CLIP_SECONDS = 10 * 60
MAX_NOTES = 20000
MAX_TRACKS = 40
MAX_UPLOAD_BYTES = 200 * 1024 * 1024
WAIT_SECONDS = float(os.environ.get("WAIT_SECONDS") or 90)
JOB_TIMEOUT = 40 * 60
CACHE_LIMIT_BYTES = 1024 ** 3
KEEP_RENDERS = 60
AUDIO_TYPES = {".mp3", ".wav", ".m4a", ".ogg", ".oga", ".opus", ".aac",
               ".flac", ".webm", ".mp4", ".3gp", ".amr"}
ENGINE = "1"  # change this to ignore old cached audio

# Only letters, numbers, - and _ are used, so the key is always safe in a link.
KEY = re.sub(r"[^A-Za-z0-9_-]", "", os.environ.get("STUDIO_KEY", ""))
KEY_OK = len(KEY) >= 12


def find_public_url() -> str:
    env = os.environ.get
    if env("PUBLIC_URL"):
        url = env("PUBLIC_URL")
    elif env("SPACE_HOST"):
        url = "https://" + env("SPACE_HOST").split(",")[0]
    elif env("RENDER_EXTERNAL_URL"):
        url = env("RENDER_EXTERNAL_URL")
    elif env("RAILWAY_PUBLIC_DOMAIN"):
        url = "https://" + env("RAILWAY_PUBLIC_DOMAIN")
    else:
        url = f"http://localhost:{PORT}"
    return url.strip().rstrip("/")


PUBLIC_URL = find_public_url()


class StudioError(Exception):
    """A problem explained in plain words, safe to show to Claude and the user."""


# ----------------------------------------------------------------------------
# 2. MUSIC KNOWLEDGE (instrument names, drums, notes, keys)
# ----------------------------------------------------------------------------

GM = {
    "Piano": ["Acoustic Grand Piano", "Bright Acoustic Piano", "Electric Grand Piano",
              "Honky-tonk Piano", "Electric Piano 1", "Electric Piano 2", "Harpsichord", "Clavinet"],
    "Chromatic Percussion": ["Celesta", "Glockenspiel", "Music Box", "Vibraphone", "Marimba",
                             "Xylophone", "Tubular Bells", "Dulcimer"],
    "Organ": ["Drawbar Organ", "Percussive Organ", "Rock Organ", "Church Organ", "Reed Organ",
              "Accordion", "Harmonica", "Tango Accordion"],
    "Guitar": ["Nylon Guitar", "Steel Guitar", "Jazz Electric Guitar", "Clean Electric Guitar",
               "Muted Electric Guitar", "Overdriven Guitar", "Distortion Guitar", "Guitar Harmonics"],
    "Bass": ["Acoustic Bass", "Fingered Electric Bass", "Picked Electric Bass", "Fretless Bass",
             "Slap Bass 1", "Slap Bass 2", "Synth Bass 1", "Synth Bass 2"],
    "Strings": ["Violin", "Viola", "Cello", "Contrabass", "Tremolo Strings", "Pizzicato Strings",
                "Orchestral Harp", "Timpani"],
    "Ensemble": ["String Ensemble 1", "String Ensemble 2", "Synth Strings 1", "Synth Strings 2",
                 "Choir Aahs", "Voice Oohs", "Synth Voice", "Orchestra Hit"],
    "Brass": ["Trumpet", "Trombone", "Tuba", "Muted Trumpet", "French Horn", "Brass Section",
              "Synth Brass 1", "Synth Brass 2"],
    "Reed": ["Soprano Sax", "Alto Sax", "Tenor Sax", "Baritone Sax", "Oboe", "English Horn",
             "Bassoon", "Clarinet"],
    "Pipe": ["Piccolo", "Flute", "Recorder", "Pan Flute", "Blown Bottle", "Shakuhachi",
             "Whistle", "Ocarina"],
    "Synth Lead": ["Square Lead", "Sawtooth Lead", "Calliope Lead", "Chiff Lead", "Charang Lead",
                   "Voice Lead", "Fifths Lead", "Bass and Lead"],
    "Synth Pad": ["New Age Pad", "Warm Pad", "Polysynth Pad", "Choir Pad", "Bowed Pad",
                  "Metallic Pad", "Halo Pad", "Sweep Pad"],
    "Synth Effects": ["Rain", "Soundtrack", "Crystal", "Atmosphere", "Brightness", "Goblins",
                      "Echoes", "Sci-fi"],
    "World": ["Sitar", "Banjo", "Shamisen", "Koto", "Kalimba", "Bagpipe", "Fiddle", "Shanai"],
    "Percussive": ["Tinkle Bell", "Agogo", "Steel Drums", "Woodblock", "Taiko Drum",
                   "Melodic Tom", "Synth Drum", "Reverse Cymbal"],
    "Sound Effects": ["Guitar Fret Noise", "Breath Noise", "Seashore", "Bird Tweet",
                      "Telephone Ring", "Helicopter", "Applause", "Gunshot"],
}
GM_NAMES = [name for family in GM.values() for name in family]

DRUM_KITS = {0: "Standard", 8: "Room", 16: "Power", 24: "Electronic", 25: "TR-808",
             32: "Jazz", 40: "Brush", 48: "Orchestra"}

DRUMS = {"kick": 36, "kick2": 35, "sidestick": 37, "rimshot": 37, "snare": 38, "clap": 39,
         "snare2": 40, "low_tom": 45, "mid_tom": 47, "high_tom": 50, "floor_tom": 43,
         "closed_hat": 42, "hihat": 42, "pedal_hat": 44, "open_hat": 46, "crash": 49,
         "crash2": 57, "ride": 51, "ride_bell": 53, "china": 52, "splash": 55,
         "tambourine": 54, "cowbell": 56, "high_bongo": 60, "low_bongo": 61,
         "high_conga": 63, "low_conga": 64, "shaker": 70, "claves": 75, "woodblock": 76,
         "triangle": 81}

NOTE_BASE = {"C": 0, "D": 2, "E": 4, "F": 5, "G": 7, "A": 9, "B": 11}
NOTE_NAMES = ["C", "C#", "D", "D#", "E", "F", "F#", "G", "G#", "A", "A#", "B"]

SCALES = {
    "major": [0, 2, 4, 5, 7, 9, 11],
    "minor": [0, 2, 3, 5, 7, 8, 10],
    "harmonic minor": [0, 2, 3, 5, 7, 8, 11],
    "melodic minor": [0, 2, 3, 5, 7, 9, 11],
    "dorian": [0, 2, 3, 5, 7, 9, 10],
    "phrygian": [0, 1, 3, 5, 7, 8, 10],
    "lydian": [0, 2, 4, 6, 7, 9, 11],
    "mixolydian": [0, 2, 4, 5, 7, 9, 10],
    "major pentatonic": [0, 2, 4, 7, 9],
    "minor pentatonic": [0, 3, 5, 7, 10],
    "blues": [0, 3, 5, 6, 7, 10],
    "chromatic": list(range(12)),
}
SCALE_ALIASES = {"": "major", "maj": "major", "ionian": "major", "min": "minor", "m": "minor",
                 "natural minor": "minor", "aeolian": "minor", "pentatonic": "major pentatonic"}


def parse_key(text: str) -> tuple[int, list[int], str]:
    """'F# minor' -> (6, scale steps, 'F# minor')"""
    raw = str(text).strip().replace("♯", "#").replace("♭", "b")
    if raw.lower() in ("chromatic", "any", "none"):
        return 0, SCALES["chromatic"], "chromatic"
    match = re.fullmatch(r"([A-Ga-g])(#|b|\s+sharp\b|\s+flat\b)?(.*)", raw)
    if match:
        root = NOTE_BASE[match[1].upper()]
        accidental = (match[2] or "").strip()
        root += {"#": 1, "sharp": 1, "b": -1, "flat": -1}.get(accidental, 0)
        rest = match[3].strip(" -_")
        scale = "major" if rest == "M" else rest.lower()
        scale = SCALE_ALIASES.get(scale, scale)
        if scale in SCALES:
            sign = {"sharp": "#", "flat": "b"}.get(accidental, accidental)
            return root % 12, SCALES[scale], f"{match[1].upper()}{sign} {scale}"
    raise StudioError(f"I don't understand the key '{text}'. Try 'C major', 'A minor' or "
                      f"'F# minor'. Scales: {', '.join(SCALES)}.")


def parse_time_signature(text: str) -> tuple[str, float]:
    match = re.fullmatch(r"\s*(\d{1,2})\s*/\s*(2|4|8|16)\s*", str(text))
    if not match or int(match[1]) == 0:
        raise StudioError(f"I don't understand the time signature '{text}'. Try '4/4' or '6/8'.")
    return f"{int(match[1])}/{match[2]}", int(match[1]) * 4 / int(match[2])


def parse_pitch(value, drums: bool) -> int:
    text = str(value).strip()
    number = None
    if re.fullmatch(r"\d+(\.0+)?", text):
        number = int(float(text))
    elif drums:
        number = DRUMS.get(re.sub(r"[\s-]+", "_", text.lower()))
    if number is None:
        match = re.fullmatch(r"([A-Ga-g])([#b♯♭]?)(-?\d)", text)
        if match:
            shift = {"#": 1, "♯": 1, "b": -1, "♭": -1}.get(match[2], 0)
            number = 12 * (int(match[3]) + 1) + NOTE_BASE[match[1].upper()] + shift
    if number is None or not 0 <= number <= 127:
        hint = f" Drum names: {', '.join(DRUMS)}." if drums else ""
        raise StudioError(f"I don't understand the note '{value}'. Use a name like 'C4' or 'F#3' "
                          f"(C4 = 60 = middle C) or a number from 0 to 127.{hint}")
    return number


def check_range(label: str, value: float, low: float, high: float) -> float:
    value = float(value)
    if not math.isfinite(value) or not low <= value <= high:
        raise StudioError(f"{label} must be between {low:g} and {high:g} (got {value:g}).")
    return value


def to_db(value: float) -> float:
    return round(20 * math.log10(max(float(value), 1e-6)), 1)


# ----------------------------------------------------------------------------
# 3. AUDIO ENGINE (runs only inside the separate worker process)
# ----------------------------------------------------------------------------

def run_tool(command: list, what: str) -> str:
    done = subprocess.run([str(part) for part in command], capture_output=True,
                          text=True, errors="replace")
    if done.returncode != 0:
        print(done.stderr[-2000:], file=sys.stderr)
        last = (done.stderr.strip().splitlines() or ["unknown error"])[-1]
        raise StudioError(f"{what} failed: {last[:300]}")
    return done.stderr + done.stdout


def cached(kind: str, recipe, build, suffix: str = ".wav") -> Path:
    """Reuse audio made earlier from the same recipe, otherwise build it now."""
    text = json.dumps([ENGINE, kind, recipe], sort_keys=True)
    path = CACHE / f"{kind}-{hashlib.sha256(text.encode()).hexdigest()[:24]}{suffix}"
    if path.exists():
        os.utime(path)
        return path
    partial = path.with_name("partial-" + path.name)
    try:
        build(partial)
        partial.replace(path)
    finally:
        partial.unlink(missing_ok=True)
    return path


def fingerprint(path: Path) -> list:
    info = path.stat()
    return [path.name, info.st_size, info.st_mtime_ns]


def library() -> list[str]:
    return sorted(p.stem for p in SAMPLES.glob("*.flac"))


def sound_path(filename: str) -> Path:
    """Find an uploaded file, or a built-in sound such as 'bd_haus'."""
    name = Path(str(filename)).name
    built_in = SAMPLES / f"{name.removesuffix('.flac')}.flac"
    for path in (UPLOADS / name, built_in):
        if name and path.is_file():
            return path
    names = sorted(p.name for p in UPLOADS.iterdir() if p.is_file())
    close = difflib.get_close_matches(name, names + library(), n=3, cutoff=0.5)
    hint = f" Did you mean: {', '.join(close)}?" if close else ""
    raise StudioError(f"There is no sound called '{filename}'.{hint} Uploads: {', '.join(names[:30]) or 'none yet'}. "
                      f"The user can add recordings at {PUBLIC_URL}/upload (free hosts wipe uploads when they "
                      "go to sleep). Built-in sounds are in list_sample_library.")


def render_midi(track: dict, bpm: float) -> Path:
    """Notes -> MIDI file (mido) -> sound (FluidSynth)."""
    import mido

    def build(out: Path):
        tick = 480
        by_pitch: dict[int, list] = {}
        for pitch, start, length, velocity in sorted(track["notes"], key=lambda n: (n[1], n[0])):
            by_pitch.setdefault(pitch, []).append([start, start + length, velocity])
        events = []
        for pitch, notes in by_pitch.items():
            for i, (start, end, velocity) in enumerate(notes):
                if i + 1 < len(notes):  # a repeated note must end before it plays again
                    end = min(end, notes[i + 1][0])
                on, off = round(start * tick), round(end * tick)
                if off <= on:
                    continue
                events.append((on, 1, pitch, velocity))
                events.append((off, 0, pitch, 0))
        events.sort()
        channel = 9 if track["drums"] else 0
        midi = mido.MidiFile(ticks_per_beat=tick)
        lane = mido.MidiTrack()
        midi.tracks.append(lane)
        lane.append(mido.MetaMessage("set_tempo", tempo=mido.bpm2tempo(bpm)))
        lane.append(mido.Message("program_change", channel=channel, program=track["program"]))
        now = 0
        for at, is_on, pitch, velocity in events:
            lane.append(mido.Message("note_on" if is_on else "note_off", channel=channel,
                                     note=pitch, velocity=velocity, time=at - now))
            now = at
        # 3 quiet seconds so the last note can ring out
        lane.append(mido.Message("control_change", channel=channel, control=7, value=100,
                                 time=round(3 * bpm / 60 * tick)))
        lane.append(mido.MetaMessage("end_of_track", time=0))
        with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
            song = Path(tmp) / "notes.mid"
            midi.save(song)
            run_tool(["fluidsynth", "-ni", "-q", "-R", "0", "-C", "0", "-g", "1.5", "-r", SR,
                      "-o", "synth.dynamic-sample-loading=1", "-o", "synth.polyphony=256",
                      "-T", "wav", "-O", "float", "-F", out, SOUNDFONT, song], "Playing the instrument")
        if not out.exists() or out.stat().st_size < 100:
            raise StudioError("FluidSynth made no sound. The SoundFont file may be missing.")

    return cached("midi", [track["notes"], track["program"], track["drums"], bpm], build)


def probe(path: Path) -> dict:
    """Length and channel count of an audio file. Raises if it is not audio."""
    done = subprocess.run(["ffprobe", "-v", "error", "-select_streams", "a:0", "-show_entries",
                           "stream=channels,duration:format=duration", "-of", "json", str(path)],
                          capture_output=True, text=True, errors="replace")
    try:
        data = json.loads(done.stdout)
        stream = data["streams"][0]
        seconds = float(data.get("format", {}).get("duration") or stream.get("duration") or 0)
        return {"channels": int(stream["channels"]), "seconds": seconds}
    except (ValueError, KeyError, IndexError):
        raise StudioError(f"'{path.name}' is not an audio file I can read.") from None


def decode(src: Path, out: Path, start: float, end: float):
    """Any phone recording -> clean 44.1 kHz audio, trimmed."""
    channels = 1 if probe(src)["channels"] == 1 else 2
    cut = ["-ss", f"{start:.4f}"] if start > 0 else []
    length = min(end - start, MAX_CLIP_SECONDS) if end > 0 else MAX_CLIP_SECONDS
    run_tool(["ffmpeg", "-v", "error", "-y", *cut, "-i", src, "-t", f"{length:.4f}", "-vn",
              "-ac", channels, "-ar", SR, "-c:a", "pcm_f32le", "-f", "wav", out],
             f"Reading '{src.name}'")


def listen(what: str, src: Path, out: Path):
    """librosa needs a lot of memory, so it listens in its own process and then goes away."""
    done = subprocess.run([sys.executable, os.path.abspath(__file__), "--listen", what, str(src), str(out)],
                          capture_output=True, text=True, errors="replace")
    if done.returncode != 0:
        print(done.stderr[-2000:], file=sys.stderr)
        raise StudioError("Listening to the recording failed. If it is very long, trim it and try again.")


def listen_main(what: str, src: str, out: str):
    import numpy as np

    if what == "tempo":
        import librosa
        audio, rate = librosa.load(src, sr=None)
        tempo, _ = librosa.beat.beat_track(y=audio, sr=rate)
        Path(out).write_text(str(float(np.atleast_1d(tempo)[0])))
    else:
        notes, voiced = pitch_curve(src)
        with open(out, "wb") as file:
            np.savez(file, notes=notes, voiced=voiced)


def detect_bpm(src: Path) -> float:
    def build(out: Path):
        with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
            wav = Path(tmp) / "a.wav"
            run_tool(["ffmpeg", "-v", "error", "-y", "-i", src, "-t", "75", "-vn", "-ac", "1",
                      "-ar", LISTEN_RATE, wav], f"Reading '{src.name}'")
            listen("tempo", wav, out)

    bpm = float(cached("bpm", fingerprint(src), build, ".txt").read_text())
    if bpm <= 0:
        raise StudioError(f"I could not hear a beat in '{src.name}'. Call add_audio_track again "
                          "with source_bpm set to its real tempo.")
    return bpm


def stretch_ratio(track: dict) -> tuple[float, float]:
    """(speed change, tempo the file was recorded at)"""
    if not track["stretch_to_bpm"]:
        return 1.0, 0.0
    if track["source_bpm"]:
        return track["stretch_to_bpm"] / track["source_bpm"], track["source_bpm"]
    heard = detect_bpm(sound_path(track["file"]))
    # Beat detectors often hear half or double time, so take the gentlest stretch.
    best = min((heard / 2, heard, heard * 2),
               key=lambda b: abs(math.log(track["stretch_to_bpm"] / b)))
    return track["stretch_to_bpm"] / best, best


def pitch_curve(wav: str):
    """Sung pitch over time (as fractional MIDI notes) plus where there is a voice."""
    import librosa
    import numpy as np
    import soundfile as sf

    frame, low, high = 2048, 65.0, 1000.0
    window = frame - int(LISTEN_RATE / low) - 2
    step = 1500  # about 17 seconds at a time
    f0, clarity, level = [], [], []
    with sf.SoundFile(wav) as file:
        count = 1 + file.frames // LISTEN_HOP
        for first in range(0, count, step):
            size = min(step, count - first)
            begin = first * LISTEN_HOP - frame // 2
            file.seek(max(begin, 0))
            piece = file.read((size - 1) * LISTEN_HOP + frame + min(begin, 0), dtype="float32")
            piece = np.pad(piece, (max(-begin, 0), 0))
            piece = np.pad(piece, (0, (size - 1) * LISTEN_HOP + frame - len(piece)))
            found = librosa.yin(piece, fmin=low, fmax=high, sr=LISTEN_RATE, frame_length=frame,
                                hop_length=LISTEN_HOP, center=False)
            frames = np.lib.stride_tricks.sliding_window_view(piece, frame)[::LISTEN_HOP]
            for pitch, wave in zip(found, frames):
                lag = int(round(LISTEN_RATE / pitch))
                a, b = wave[:window], wave[lag:lag + window]
                energy = math.sqrt(float(a @ a) * float(b @ b))
                clarity.append(float(a @ b) / energy if energy > 1e-9 else 0.0)
                level.append(math.sqrt(float(a @ a) / window))
            f0.append(found)
    f0, clarity, level = np.concatenate(f0), np.array(clarity), np.array(level)
    loud = np.percentile(level, 95)
    voiced = (clarity > 0.75) & (level > max(loud * 0.05, 1e-3)) & (f0 > low * 1.02) & (f0 < high * 0.98)
    # Ignore blips shorter than ~45 ms: they are consonants or noise, not notes.
    edges = np.flatnonzero(np.diff(np.concatenate([[0], voiced.astype(int), [0]])))
    for a, b in zip(edges[::2], edges[1::2]):
        if b - a < 4:
            voiced[a:b] = False
    return 69 + 12 * np.log2(np.maximum(f0, 1.0) / 440), voiced


def scan(src: Path) -> dict:
    """Find the loudest and quietest moments, and whether left and right are the same."""
    import numpy as np
    import soundfile as sf

    quiet, side, middle = [], 0.0, 0.0
    with sf.SoundFile(src) as file:
        frames = file.frames
        for block in file.blocks(SCAN * 64, dtype="float32", always_2d=True, fill_value=0):
            quiet.append(np.abs(block).max(axis=1).reshape(-1, SCAN).max(axis=1))
            side += float(((block[:, 0] - block[:, -1]) ** 2).sum())
            middle += float(((block[:, 0] + block[:, -1]) ** 2).sum())
    envelope = np.concatenate(quiet) if quiet else np.zeros(1)
    return {"frames": frames, "envelope": envelope, "peak": float(envelope.max()),
            "mono": side <= 1e-3 * middle}


def reshape_audio(src: Path, out: Path, ratio: float = 1.0, pitch=0.0, level: bool = False):
    """Change speed (ratio) and pitch (a number, or a function of time) in pieces of up to a minute.
    Long recordings are cut at their quietest moments, so the seams cannot be heard."""
    import numpy as np
    import pedalboard
    import soundfile as sf

    info = scan(src)
    total, longest, fade = info["frames"], 60 * SR, 512
    cuts = [0]
    while total - cuts[-1] > longest:
        first = (cuts[-1] + longest // 2) // SCAN
        last = min(cuts[-1] + longest, total - SR) // SCAN
        cuts.append((first + int(np.argmin(info["envelope"][first:last]))) * SCAN + SCAN // 2)
    cuts.append(total)
    gain = 0.7 / info["peak"] if level else 1.0
    change = callable(pitch) or pitch != 0 or abs(ratio - 1) > 1e-3
    where = [round(c / ratio) for c in cuts] if change else cuts
    tail = None
    with sf.SoundFile(src) as source, \
            sf.SoundFile(out, "w", SR, 1 if info["mono"] else 2, subtype="FLOAT", format="WAV") as target:
        for i, (a, b) in enumerate(zip(cuts[:-1], cuts[1:])):
            stop = min(b + fade, total)
            source.seek(a)
            piece = source.read(stop - a, dtype="float32", always_2d=True).T
            piece = (piece.mean(axis=0, keepdims=True) if info["mono"] else piece) * np.float32(gain)
            if change:
                piece = np.ascontiguousarray(piece)
                bend = pitch(np.arange(a, stop)) if callable(pitch) else float(pitch)
                # high_quality=False is the engine that keeps drum hits in time (within about 1 ms,
                # against 30 ms), and it tunes voices just as accurately in less time.
                piece = pedalboard.time_stretch(piece, SR, stretch_factor=ratio, high_quality=False,
                                                pitch_shift_in_semitones=bend)
                size = round(stop / ratio) - where[i]
                piece = np.pad(piece[:, :size], ((0, 0), (0, max(size - piece.shape[1], 0))))
            if tail is not None:
                size = min(tail.shape[1], piece.shape[1])
                ramp = np.linspace(0, 1, size, dtype="float32")
                piece[:, :size] = piece[:, :size] * ramp + tail[:, :size] * (1 - ramp)
            body = where[i + 1] - where[i]
            tail = piece[:, body:]
            edge = min(256, body // 2)  # tiny fades so the start and end never click
            if i == 0:
                piece[:, :edge] *= np.linspace(0, 1, edge, dtype="float32")
            if stop == total and b == total:
                piece[:, body - edge:body] *= np.linspace(1, 0, edge, dtype="float32")
            target.write(piece[:, :body].T)


def autotune(src: Path, out: Path, key: str, strength: float) -> dict:
    """Pull every sung note toward the nearest note of the key."""
    import numpy as np
    from scipy.ndimage import median_filter, uniform_filter1d

    root, scale, _ = parse_key(key)
    allowed = np.array([n for n in range(128) if (n - root) % 12 in scale], dtype=float)
    with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
        small, answer = Path(tmp) / "small.wav", Path(tmp) / "pitch.npz"
        run_tool(["ffmpeg", "-v", "error", "-y", "-i", src, "-ac", "1", "-ar", LISTEN_RATE, small],
                 "Preparing the vocal")
        listen("pitch", small, answer)
        with np.load(answer) as data:
            notes, voiced = data["notes"], data["voiced"]
    if voiced.sum() < 8:
        raise StudioError("I could not hear a clear singing voice in this track, so there is nothing "
                          "to tune. Auto-tune needs one voice on its own, without music behind it.")

    target = np.zeros(len(notes))
    edges = np.flatnonzero(np.diff(np.concatenate([[0], voiced.astype(int), [0]])))
    for a, b in zip(edges[::2], edges[1::2]):
        # Average over about one vibrato cycle, so wobbles don't change the chosen note.
        smooth = uniform_filter1d(median_filter(notes[a:b], size=5, mode="nearest"), size=17, mode="nearest")
        note_now = None
        for i, sung in enumerate(smooth, start=a):
            nearest = allowed[np.argmin(np.abs(allowed - sung))]
            if note_now is None or abs(sung - nearest) + 0.1 < abs(sung - note_now):
                note_now = nearest
            target[i] = note_now
    move = np.where(voiced, np.clip(target - notes, -3, 3) * strength, 0.0)
    move = uniform_filter1d(move, size=1 + 2 * round(1 + 4 * (1 - strength)))
    grid = np.arange(len(move)) * LISTEN_HOP * SR / LISTEN_RATE
    reshape_audio(src, out, pitch=lambda at: np.interp(at, grid, move))

    off = np.abs(notes - target)[voiced]
    used = sorted({int(n) for n in target[voiced]})
    return {"cents_off_key_before": round(float(np.median(off)) * 100),
            "seconds_of_singing_found": round(float(voiced.sum()) * LISTEN_HOP / LISTEN_RATE, 1),
            "notes_sung": [f"{NOTE_NAMES[n % 12]}{n // 12 - 1}" for n in used]}


def render_clip(track: dict) -> tuple[Path, dict]:
    """Vocals and loops: trim -> level, stretch and pitch -> auto-tune."""
    import soundfile as sf

    src = sound_path(track["file"])
    ratio, source_bpm = stretch_ratio(track)
    info = {"source_bpm": round(source_bpm, 1)} if source_bpm else {}
    if not 0.25 <= ratio <= 4:
        raise StudioError(f"Going from {source_bpm:.0f} to {track['stretch_to_bpm']:g} BPM is too far. "
                          "The change must stay within 4x.")

    def build(out: Path):
        with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
            raw = Path(tmp) / "raw.wav"
            decode(src, raw, track["trim_start"], track["trim_end"])
            if sf.info(str(raw)).frames < SR // 100:
                raise StudioError(f"Nothing is left of '{src.name}' after trimming. "
                                  f"The file is {probe(src)['seconds']:.1f} seconds long.")
            if scan(raw)["peak"] < 1e-4:
                raise StudioError(f"'{src.name}' is silent in that part.")
            # Phone recordings vary a lot in volume, so level=True brings all to the same peak.
            reshape_audio(raw, out, ratio, track["pitch"], level=True)

    recipe = [fingerprint(src), track["trim_start"], track["trim_end"], round(ratio, 5), track["pitch"]]
    path = cached("clip", recipe, build)
    tune = track.get("autotune")
    if tune:
        plain = path
        report: dict = {}

        def build_tuned(out: Path):
            report.update(autotune(plain, out, tune["key"], tune["strength"]))

        path = cached("tuned", [recipe, tune["key"], tune["strength"]], build_tuned)
        notes = path.with_suffix(".json")
        if report:
            notes.write_text(json.dumps(report))
        if notes.exists():
            info.update(json.loads(notes.read_text()))
    info["seconds"] = round(sf.info(str(path)).duration, 2)
    return path, info


def render_samples(track: dict, bpm: float) -> Path:
    """Place one sound (pydub) at every trigger beat."""
    import numpy as np
    import pedalboard
    import soundfile as sf
    from pydub import AudioSegment

    src = sound_path(track["file"])

    def build(out: Path):
        shot = AudioSegment.from_file(src, duration=60)
        shot = shot.set_frame_rate(SR).set_channels(2).set_sample_width(2)
        if len(shot) < 5 or shot.max == 0:
            raise StudioError(f"'{src.name}' is empty or silent.")
        if track["reverse"]:
            shot = shot.reverse()
        shot = shot.fade_out(min(10, len(shot) // 2))
        audio = np.array(shot.get_array_of_samples(), dtype="float32").reshape(-1, 2).T / 32768
        audio *= 0.8 / float(np.abs(audio).max())
        if track["pitch"]:
            audio = pedalboard.time_stretch(np.ascontiguousarray(audio), SR, high_quality=False,
                                            pitch_shift_in_semitones=float(track["pitch"]))
        audio = audio.T
        starts = [round(beat * 60 / bpm * SR) for beat in track["triggers"]]
        with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
            timeline = np.memmap(Path(tmp) / "timeline", dtype="float32", mode="w+",
                                 shape=(max(starts) + len(audio), 2))
            for start in starts:
                timeline[start:start + len(audio)] += audio
            with sf.SoundFile(out, "w", SR, 2, subtype="FLOAT", format="WAV") as file:
                for at in range(0, len(timeline), BLOCK):
                    file.write(timeline[at:at + BLOCK])
            del timeline

    return cached("sample", [fingerprint(src), track["triggers"], track["pitch"], track["reverse"], bpm], build)


def fx_board(fx: dict):
    """The effects rack for one track (Spotify's pedalboard)."""
    import pedalboard as pb

    rack = []
    if fx["highpass_hz"]:
        rack += [pb.HighpassFilter(fx["highpass_hz"]), pb.HighpassFilter(fx["highpass_hz"])]
    if fx["lowpass_hz"]:
        rack += [pb.LowpassFilter(fx["lowpass_hz"]), pb.LowpassFilter(fx["lowpass_hz"])]
    if fx["distortion_db"]:
        # Distortion adds a lot of level, so take most of it back.
        rack += [pb.Distortion(drive_db=fx["distortion_db"]), pb.Gain(-0.6 * fx["distortion_db"])]
    if fx["compression_ratio"] > 1:
        threshold, ratio = fx["compression_threshold_db"], fx["compression_ratio"]
        rack += [pb.Compressor(threshold_db=threshold, ratio=ratio, attack_ms=8, release_ms=120),
                 pb.Gain(-threshold * (1 - 1 / ratio) * 0.4)]
    if fx["chorus_mix"]:
        rack.append(pb.Chorus(rate_hz=1.2, depth=0.25, centre_delay_ms=7, feedback=0, mix=fx["chorus_mix"]))
    if fx["delay_seconds"] and fx["delay_mix"]:
        rack.append(pb.Delay(delay_seconds=fx["delay_seconds"], feedback=0.35, mix=fx["delay_mix"]))
    if fx["reverb_room"]:
        wet = fx["reverb_mix"]
        rack.append(pb.Reverb(room_size=fx["reverb_room"], damping=0.5, width=1.0,
                              wet_level=wet * 0.6, dry_level=0.5 * (1 - wet * 0.5)))
    return pb.Pedalboard(rack)


def fx_tail(fx: dict) -> float:
    """How many seconds of echo to keep after a track stops."""
    tail = 0.2
    if fx["delay_seconds"] and fx["delay_mix"]:
        tail += fx["delay_seconds"] * 7
    if fx["reverb_room"]:
        tail += 1.5 + 5 * fx["reverb_room"]
    return tail


def audible(project: dict) -> list[dict]:
    tracks = project["tracks"]
    solo = [t for t in tracks if t["mixer"]["solo"] and not t["mixer"]["mute"]]
    return solo or [t for t in tracks if not t["mixer"]["mute"]]


def mixdown(project: dict, out: Path, stems_dir: Path | None) -> dict:
    """Mix all tracks into one file, a few seconds at a time, and measure as we go."""
    import numpy as np
    import soundfile as sf

    tracks = audible(project)
    if not tracks:
        raise StudioError("There is nothing to play: the project has no tracks, or all are muted.")
    bpm = project["bpm"]
    lanes = []
    for track in tracks:
        offset = 0
        if track["type"] == "midi":
            path = render_midi(track, bpm)
        elif track["type"] == "sample":
            path = render_samples(track, bpm)
        else:
            path, _ = render_clip(track)
            offset = round(track["start_beat"] * 60 / bpm * SR)
        file = sf.SoundFile(path)
        mixer = track["mixer"]
        gain = 10 ** (mixer["volume_db"] / 20)
        angle = (mixer["pan"] + 1) * math.pi / 4
        stem = None
        if stems_dir:
            stem = sf.SoundFile(stems_dir / f"{len(lanes)}.wav", "w", SR, 2, subtype="FLOAT")
        lanes.append({"name": track["name"], "file": file, "offset": offset, "stem": stem,
                      "end": offset + file.frames + round(fx_tail(track["fx"]) * SR),
                      "board": fx_board(track["fx"]),
                      "gain": np.array([[gain * math.sqrt(2) * math.cos(angle)],
                                        [gain * math.sqrt(2) * math.sin(angle)]], dtype="float32"),
                      "peak": 0.0, "energy": []})

    total = min(max(lane["end"] for lane in lanes), (MAX_SONG_SECONDS + 60) * SR)
    peak, last_sound = 0.0, 0
    spectrum = np.zeros(4097)
    left_right = np.zeros(3)
    window = np.hanning(8192).astype("float32")
    with sf.SoundFile(out, "w", SR, 2, subtype="FLOAT", format="WAV") as mix_file:
        for at in range(0, total, BLOCK):
            size = min(BLOCK, total - at)
            mix = np.zeros((2, size), dtype="float32")
            for lane in lanes:
                if at + size <= lane["offset"] or at >= lane["end"]:
                    if lane["stem"]:
                        lane["stem"].write(np.zeros((size, 2), dtype="float32"))
                    continue
                block = np.zeros((2, size), dtype="float32")
                begin = max(lane["offset"] - at, 0)
                position = at + begin - lane["offset"]
                if position < lane["file"].frames:
                    lane["file"].seek(position)
                    data = lane["file"].read(size - begin, dtype="float32", always_2d=True).T
                    block[:, begin:begin + data.shape[1]] = data[:2] if len(data) > 1 else data[0]
                if len(lane["board"]):
                    block = lane["board"](block, SR, reset=False)
                block = block * lane["gain"]
                lane["peak"] = max(lane["peak"], float(np.abs(block).max()))
                chunks = block[:, :size // 4410 * 4410].reshape(2, -1, 4410)
                lane["energy"].append((chunks ** 2).mean(axis=(0, 2)))
                if lane["stem"]:
                    lane["stem"].write(block.T)
                mix += block
            loudest = np.abs(mix).max(axis=0)
            heard = np.flatnonzero(loudest > 1e-4)
            if len(heard):
                last_sound = at + int(heard[-1])
                peak = max(peak, float(loudest.max()))
                mono = mix.mean(axis=0)
                for i in range(0, size - 8192, 16384):
                    spectrum += np.abs(np.fft.rfft(mono[i:i + 8192] * window)) ** 2
                left_right += [float(mix[0] @ mix[0]), float(mix[1] @ mix[1]), float(mix[0] @ mix[1])]
            mix_file.write(mix.T)

    levels = []
    for lane in lanes:
        lane["file"].close()
        if lane["stem"]:
            lane["stem"].close()
        energy = np.concatenate(lane["energy"]) if lane["energy"] else np.zeros(1)
        active = energy[energy > 1e-6]
        rms = math.sqrt(float(active.mean())) if len(active) else 0.0
        levels.append({"track": lane["name"], "average_db": to_db(rms), "peak_db": to_db(lane["peak"])})
    if peak < 1e-4:
        raise StudioError("The mix is silent. Check the volumes and which tracks are muted or soloed.")

    freqs = np.fft.rfftfreq(8192, 1 / SR)
    whole = float(spectrum.sum()) or 1.0
    bands = {}
    for name, low, high in (("sub_20_60hz", 20, 60), ("bass_60_250hz", 60, 250),
                            ("low_mid_250_500hz", 250, 500), ("mid_500_2000hz", 500, 2000),
                            ("presence_2_6khz", 2000, 6000), ("air_6_20khz", 6000, 20000)):
        part = float(spectrum[(freqs >= low) & (freqs < high)].sum())
        bands[name] = round(100 * part / whole, 1)
    spread = math.sqrt(left_right[0] * left_right[1])
    return {"frames": min(last_sound + SR // 4, total), "peak_db": to_db(peak), "levels": levels,
            "energy_percent": bands,
            "stereo_correlation": round(float(left_right[2] / spread), 2) if spread > 0 else 1.0}


def loudness(path: Path, seconds: float) -> float:
    text = run_tool(["ffmpeg", "-hide_banner", "-nostats", "-t", f"{seconds:.3f}", "-i", path,
                     "-af", "ebur128", "-f", "null", "-"], "Measuring loudness")
    found = re.findall(r"I:\s+(-?[\d.]+|-inf|nan) LUFS", text)
    value = float(found[-1]) if found else -70.0
    return value if math.isfinite(value) else -70.0


def encode(src: Path, name: str, export_format: str, gain_db: float, seconds: float, title: str) -> list[str]:
    made = []
    for kind in ("mp3", "wav"):
        if export_format not in (kind, "both"):
            continue
        codec = ["-c:a", "libmp3lame", "-b:a", "256k"] if kind == "mp3" else ["-c:a", "pcm_s16le"]
        run_tool(["ffmpeg", "-v", "error", "-y", "-t", f"{seconds:.3f}", "-i", src,
                  "-af", f"volume={gain_db:.2f}dB:precision=float", *codec, "-ar", SR,
                  "-metadata", f"title={title}", TRACKS / f"{name}.{kind}"], f"Saving the {kind}")
        made.append(f"{name}.{kind}")
    return made


def job_render(job: dict) -> dict:
    import numpy as np
    import pedalboard as pb
    import soundfile as sf

    project, drive = job["project"], job["master_drive_db"]
    name = f"{project['slug'][:40]}-{secrets.token_hex(4)}"
    with tempfile.TemporaryDirectory(dir=CACHE) as tmp_name:
        tmp = Path(tmp_name)
        info = mixdown(project, tmp / "mix.wav", tmp if job["export_stems"] else None)
        frames = info["frames"]
        seconds = frames / SR
        # More drive aims for a louder song: 0 -> -15 LUFS, 3 -> -13, 6 -> -11, 12 -> -7.
        goal = -15 + drive * 2 / 3
        level = min(goal - loudness(tmp / "mix.wav", seconds), 40)
        chain = pb.Pedalboard([pb.HighpassFilter(25), pb.Gain(level),
                               pb.Limiter(threshold_db=0, release_ms=120)])
        fade = min(SR // 20, frames)
        peak = 0.0
        with sf.SoundFile(tmp / "mix.wav") as source, \
                sf.SoundFile(tmp / "master.wav", "w", SR, 2, subtype="FLOAT") as target:
            for at in range(0, frames, BLOCK):
                block = source.read(min(BLOCK, frames - at), dtype="float32").T
                block = chain(np.ascontiguousarray(block), SR, reset=False)
                left = frames - np.arange(at, at + block.shape[1])
                block = block * np.minimum(left / fade, 1).astype("float32")
                peak = max(peak, float(np.abs(block).max()))
                target.write(block.T)
        reached = loudness(tmp / "master.wav", seconds)
        trim = min(-1 - 20 * math.log10(max(peak, 1e-6)), goal - reached)  # never above -1 dB peak
        song = encode(tmp / "master.wav", name, job["export_format"], trim, seconds, project["name"])
        result = {"files": song, "seconds": round(seconds, 1),
                  "loudness_lufs": round(reached + trim, 1), "stems": {}}
        if job["export_stems"]:
            top = max(item["peak_db"] for item in info["levels"])
            for i, item in enumerate(info["levels"]):
                safe = re.sub(r"[^A-Za-z0-9]+", "-", item["track"]).strip("-")[:30] or "track"
                result["stems"][item["track"]] = encode(
                    tmp / f"{i}.wav", f"{name}-stem{i + 1}-{safe}", job["export_format"],
                    min(level, -1 - top), seconds, f"{project['name']} - {item['track']}")
    return result


def job_analyze(job: dict) -> dict:
    project = job["project"]
    with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
        mix = Path(tmp) / "mix.wav"
        info = mixdown(project, mix, None)
        seconds = info.pop("frames") / SR
        info["loudness_lufs_before_mastering"] = round(loudness(mix, seconds), 1)
        info["seconds"] = round(seconds, 1)

    tips = []
    bands, levels = info["energy_percent"], info["levels"]
    if bands["sub_20_60hz"] > 40:
        tips.append("Very heavy sub-bass. Try highpass_hz=30-40 on the bass or kick, or lower them.")
    if bands["low_mid_250_500hz"] > 35:
        tips.append("Sounds muddy. Use highpass_hz=120-200 on chords, pads and vocals.")
    if bands["presence_2_6khz"] + bands["air_6_20khz"] < 1:
        tips.append("Sounds dark. Raise hi-hats or bright instruments, or remove lowpass filters.")
    if bands["air_6_20khz"] > 30:
        tips.append("Sounds harsh or hissy. Lower the cymbals or use lowpass_hz=9000-12000 on them.")
    if info["stereo_correlation"] < 0:
        tips.append("Left and right fight each other. Move wide tracks closer to the center.")
    if len(levels) > 1:
        kinds = {t["name"]: t["type"] for t in project["tracks"]}
        vocals = [x["average_db"] for x in levels if kinds[x["track"]] == "audio"]
        others = [x["average_db"] for x in levels if kinds[x["track"]] != "audio"]
        if vocals and others and max(vocals) < max(others) - 3:
            tips.append("The uploaded vocal/loop is quieter than the loudest instrument. "
                        "If it is the lead vocal, raise its volume_db.")
        loudest = max(levels, key=lambda x: x["average_db"])
        for item in levels:
            if item["average_db"] < loudest["average_db"] - 24:
                tips.append(f"'{item['track']}' is probably too quiet to hear.")
    info["tips"] = tips or ["The balance looks healthy."]
    return info


def job_clip(job: dict) -> dict:
    return render_clip(job["track"])[1]


WORK = {"render": job_render, "analyze": job_analyze, "clip": job_clip}


def clean_cache(started: float):
    files = sorted((p for p in CACHE.iterdir() if p.is_file()), key=lambda p: p.stat().st_mtime)
    used = sum(p.stat().st_size for p in files)
    for path in files:
        if used <= CACHE_LIMIT_BYTES or path.stat().st_mtime >= started:
            break
        used -= path.stat().st_size
        path.unlink(missing_ok=True)
    renders = sorted((p for p in TRACKS.iterdir() if p.is_file()), key=lambda p: p.stat().st_mtime)
    for path in renders[:-KEEP_RENDERS]:
        if path.stat().st_mtime < started:
            path.unlink(missing_ok=True)


def worker_main():
    started = time.time()
    job = json.load(sys.stdin)
    try:
        answer = {"ok": WORK[job["kind"]](job)}
    except StudioError as problem:
        answer = {"error": str(problem)}
    except Exception as problem:
        traceback.print_exc()
        answer = {"error": f"Unexpected audio problem: {type(problem).__name__}: {problem}"}
    try:
        clean_cache(started)
    except OSError:
        pass
    print("\n@@RESULT@@" + json.dumps(answer), flush=True)


# ----------------------------------------------------------------------------
# 4. JOBS (the web server hands heavy work to the worker process)
# ----------------------------------------------------------------------------

JOBS: dict[str, dict] = {}
ONE_AT_A_TIME = threading.Lock()


def call_worker(job: dict) -> dict:
    env = {**os.environ, "OMP_NUM_THREADS": "1", "NUMBA_NUM_THREADS": "1", "MALLOC_ARENA_MAX": "2"}
    try:
        done = subprocess.run([sys.executable, os.path.abspath(__file__), "--worker"],
                              input=json.dumps(job), capture_output=True, text=True,
                              errors="replace", env=env, timeout=JOB_TIMEOUT)
    except subprocess.TimeoutExpired:
        raise StudioError("This took too long and was stopped. Try a shorter song or fewer tracks.") from None
    if done.stderr.strip():
        print(done.stderr.strip()[-3000:], file=sys.stderr, flush=True)
    if "@@RESULT@@" not in done.stdout:
        if done.returncode in (-9, 137):
            raise StudioError("The free server ran out of memory. Try a shorter audio file or song.")
        raise StudioError("The audio engine stopped unexpectedly. Please try again.")
    answer = json.loads(done.stdout.rsplit("@@RESULT@@", 1)[1])
    if "error" in answer:
        raise StudioError(answer["error"])
    return answer["ok"]


def start_job(kind: str, payload: dict, finish=None) -> dict:
    job = {"id": secrets.token_hex(4), "kind": kind, "started": time.time(), "done": threading.Event(),
           "result": None, "error": None}
    for old in sorted(JOBS.values(), key=lambda j: j["started"])[:-30]:
        if old["done"].is_set():
            JOBS.pop(old["id"], None)
    JOBS[job["id"]] = job

    def work():
        try:
            with ONE_AT_A_TIME:
                answer = call_worker({"kind": kind, **payload})
            job["result"] = finish(answer) if finish else answer
        except Exception as problem:
            if not isinstance(problem, StudioError):
                traceback.print_exc()
            job["error"] = str(problem) or type(problem).__name__
        finally:
            job["done"].set()

    threading.Thread(target=work, daemon=True).start()
    return report_job(job)


def report_job(job: dict) -> dict:
    if not job["done"].wait(WAIT_SECONDS):
        return {"status": "still working", "job_id": job["id"],
                "seconds_so_far": round(time.time() - job["started"]),
                "next_step": f"Call check_job('{job['id']}') to keep waiting. Do not start it again."}
    if job["error"]:
        raise StudioError(job["error"])
    return {"status": "done", **job["result"]}


# ----------------------------------------------------------------------------
# 5. PROJECTS
# ----------------------------------------------------------------------------

LOCK = threading.RLock()
STATE: dict = {"project": None}

NO_FX = {"highpass_hz": 0.0, "lowpass_hz": 0.0, "compression_ratio": 1.0, "compression_threshold_db": -20.0,
         "reverb_room": 0.0, "reverb_mix": 0.25, "delay_seconds": 0.0, "delay_mix": 0.0,
         "chorus_mix": 0.0, "distortion_db": 0.0}
NO_MIX = {"volume_db": 0.0, "pan": 0.0, "mute": False, "solo": False}


def make_folders():
    for folder in (UPLOADS, TRACKS, PROJECTS, CACHE):
        folder.mkdir(parents=True, exist_ok=True)
    for leftover in CACHE.iterdir():
        if leftover.is_dir():
            shutil.rmtree(leftover, ignore_errors=True)
        elif leftover.name.startswith("partial-"):
            leftover.unlink(missing_ok=True)


def slugify(name: str) -> str:
    slug = re.sub(r"[^\w]+", "-", name.strip().lower()).strip("-_")[:60]
    if not slug:
        raise StudioError("Please give the project a name with letters or numbers in it.")
    return slug


def current() -> dict:
    if STATE["project"] is None:
        raise StudioError("No project is open. Use create_project, or list_projects and load_project. "
                          "If work is missing, the free host went to sleep and wiped its disk: ask the "
                          f"user to restore their backup ZIP at {PUBLIC_URL}/upload, or rebuild the song "
                          "from this conversation.")
    return STATE["project"]


def store(project: dict):
    project["saved_at"] = time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime())
    path = PROJECTS / f"{project['slug']}.json"
    partial = path.with_suffix(".tmp")
    partial.write_text(json.dumps(project), encoding="utf-8")
    partial.replace(path)


def open_latest():
    files = sorted(PROJECTS.glob("*.json"), key=lambda p: p.stat().st_mtime)
    if files:
        STATE["project"] = json.loads(files[-1].read_text(encoding="utf-8"))


def latest(project: dict) -> dict:
    """The newest copy of a project, in case it was opened again while a job was running."""
    opened = STATE["project"]
    if opened and opened["slug"] == project["slug"]:
        return opened
    path = PROJECTS / f"{project['slug']}.json"
    return json.loads(path.read_text(encoding="utf-8")) if path.exists() else project


def find_track(project: dict, name: str) -> dict:
    for track in project["tracks"]:
        if track["name"].lower() == str(name).strip().lower():
            return track
    names = ", ".join(t["name"] for t in project["tracks"]) or "none yet"
    raise StudioError(f"There is no track called '{name}'. Tracks: {names}.")


def put_track(project: dict, name: str, source: dict) -> str:
    """Add a track, or swap the sound of an existing one and keep its mixer and effects."""
    name = str(name).strip()[:60]
    if not name:
        raise StudioError("The track needs a name.")
    for i, old in enumerate(project["tracks"]):
        if old["name"].lower() == name.lower():
            project["tracks"][i] = {"name": old["name"], **source, "mixer": old["mixer"], "fx": old["fx"]}
            store(project)
            return "replaced (kept its mixer and effects)"
    if len(project["tracks"]) >= MAX_TRACKS:
        raise StudioError(f"A project can have at most {MAX_TRACKS} tracks.")
    project["tracks"].append({"name": name, **source, "mixer": dict(NO_MIX), "fx": dict(NO_FX)})
    store(project)
    return "added"


def check_length(beats: float, bpm: float):
    if beats * 60 / bpm > MAX_SONG_SECONDS:
        raise StudioError(f"That would make the song {beats * 60 / bpm / 60:.0f} minutes long. "
                          f"The limit is {MAX_SONG_SECONDS // 60} minutes.")


def project_end_beat(project: dict) -> float:
    ends = [0.0]
    for track in project["tracks"]:
        if track["type"] == "midi":
            ends += [note[1] + note[2] for note in track["notes"]]
        elif track["type"] == "sample":
            ends += track["triggers"]
        else:
            ends.append(track["start_beat"])
    return max(ends)


def describe(track: dict) -> dict:
    info = {"name": track["name"], "type": track["type"]}
    if track["type"] == "midi":
        info["sound"] = (DRUM_KITS.get(track["program"], "Standard") + " drum kit" if track["drums"]
                         else GM_NAMES[track["program"]])
        info["notes"] = len(track["notes"])
    elif track["type"] == "sample":
        info.update(file=track["file"], hits=len(track["triggers"]), pitch_semitones=track["pitch"],
                    reverse=track["reverse"])
    else:
        info.update(file=track["file"], start_beat=track["start_beat"], trim_start_sec=track["trim_start"],
                    trim_end_sec=track["trim_end"], stretch_to_bpm=track["stretch_to_bpm"],
                    pitch_semitones=track["pitch"], autotune=track.get("autotune"))
    info["mixer"] = track["mixer"]
    info["fx"] = {k: v for k, v in track["fx"].items() if v != NO_FX[k]} or "none"
    return info


def overview(project: dict) -> dict:
    _, per_bar = parse_time_signature(project["time_signature"])
    return {"project": project["name"], "bpm": project["bpm"], "key": project["key"],
            "time_signature": project["time_signature"], "beats_per_bar": per_bar,
            "last_beat": round(project_end_beat(project), 2),
            "tracks": [describe(t) for t in project["tracks"]]}


# ----------------------------------------------------------------------------
# 6. TOOLS FOR CLAUDE
# ----------------------------------------------------------------------------

GUIDE = f"""You are the producer and engineer of the user's private music studio. They have no DAW
screen: you do everything with these tools and give them links to listen on their phone.

Workflow: create_project -> add tracks -> set_track_mixer / set_track_fx -> analyze_mix -> render_song.
Always finish by giving the user the listen link as a tappable link.

- Beats count from 0 and one beat is a quarter note. In 4/4, bar 1 = beat 0, bar 2 = beat 4, bar 3 = beat 8.
- For repeating parts write one pattern and use loop_length_beats + loop_count instead of many notes.
- Drums: channel 10, with names such as kick, snare, clap, closed_hat, open_hat, crash.
- For modern drums, prefer the built-in sounds (list_sample_library) such as bd_haus, bd_808, sn_dolf and hat_snap
  with add_sample_pattern. They hit harder than the channel 10 drum kits, so start hats around volume_db -12.
- Vocals and personal samples come from the user's phone via {PUBLIC_URL}/upload. Call list_uploads to see them.
- Vocal starting point: apply_vocal_autotune strength 0.5 (natural) or 1.0 (robotic), then highpass_hz 100,
  compression_ratio 3, reverb_room 0.4, reverb_mix 0.15.
- Leave space: pan supporting parts, keep kick, bass and lead vocal in the center.
- Everything saves by itself, but a free host wipes its disk when it sleeps. After good progress, remind the
  user to tap "Download backup" at {PUBLIC_URL}/upload.
- If a tool answers "still working", call check_job with its job_id until it is done."""


def build_mcp():
    from fastmcp import FastMCP
    from fastmcp.exceptions import ToolError
    from pydantic import BaseModel, BeforeValidator, Field

    mcp = FastMCP("AI Music Studio", instructions=GUIDE)

    def tool(function=None, *, read_only=False, destructive=False):
        if function is None:
            return functools.partial(tool, read_only=read_only, destructive=destructive)

        @functools.wraps(function)
        def safe(*args, **kwargs):
            try:
                return function(*args, **kwargs)
            except StudioError as problem:
                raise ToolError(str(problem)) from None

        mcp.tool(safe, annotations={"readOnlyHint": read_only, "destructiveHint": destructive,
                                    "openWorldHint": False})
        return function

    class Note(BaseModel):
        pitch: int | str | list[int | str] = Field(
            description="'C4' (middle C), 'F#3', a MIDI number 0-127, a drum name such as 'kick', "
                        "or a list of these for a chord")
        start: float = Field(ge=0, description="Beat where the note starts. The song starts at beat 0")
        duration: float = Field(default=1, gt=0, description="Length in beats (quarter note = 1)")
        velocity: int = Field(default=90, ge=1, le=127, description="How hard it is played, 1-127")

    def unwrap(value):
        return json.loads(value) if isinstance(value, str) else value

    Notes = Annotated[list[Note], BeforeValidator(unwrap)]

    def expand_notes(notes: list, drums: bool, bpm: float, loop_length: float, loop_count: int) -> list:
        if not notes:
            raise StudioError("The notes list is empty.")
        single = []
        for note in notes:
            for pitch in note.pitch if isinstance(note.pitch, list) else [note.pitch]:
                single.append([parse_pitch(pitch, drums), round(note.start, 4),
                               round(note.duration, 4), note.velocity])
        loops = check_loops(loop_length, loop_count)
        if len(single) * loops > MAX_NOTES:
            raise StudioError(f"That is {len(single) * loops} notes. The limit per track is {MAX_NOTES}.")
        full = [[p, round(s + i * loop_length, 4), d, v] for i in range(loops) for p, s, d, v in single]
        check_length(max(n[1] + n[2] for n in full), bpm)
        return full

    def check_loops(loop_length: float, loop_count: int) -> int:
        if loop_count > 1 and loop_length <= 0:
            raise StudioError("To loop, set loop_length_beats too (for example 4 for one bar of 4/4).")
        return max(int(check_range("loop_count", loop_count, 1, 2000)), 1)

    # ---- projects ----

    @tool
    def create_project(name: str, bpm: float = 120, key: str = "C major", time_signature: str = "4/4") -> dict:
        """Start a new, empty song and open it. Key examples: 'A minor', 'F# major', 'D dorian'."""
        with LOCK:
            slug = slugify(name)
            if (PROJECTS / f"{slug}.json").exists():
                raise StudioError(f"A project called '{name}' already exists. Open it with load_project, "
                                  "or pick another name.")
            project = {"name": name.strip()[:80], "slug": slug, "bpm": check_range("bpm", bpm, 30, 300),
                       "key": parse_key(key)[2], "time_signature": parse_time_signature(time_signature)[0],
                       "tracks": []}
            store(project)
            STATE["project"] = project
            return overview(project)

    @tool
    def update_project(bpm: float | None = None, key: str | None = None,
                       time_signature: str | None = None) -> dict:
        """Change the tempo, key label or time signature of the open song. Instruments and sample
        patterns follow a new tempo. Uploaded vocals keep their own speed unless stretch_to_bpm is
        used, and changing the key does not move notes that are already written."""
        with LOCK:
            project = current()
            new_bpm = project["bpm"] if bpm is None else check_range("bpm", bpm, 30, 300)
            new_key = project["key"] if key is None else parse_key(key)[2]
            new_time = project["time_signature"] if time_signature is None else parse_time_signature(time_signature)[0]
            check_length(project_end_beat(project), new_bpm)
            project.update(bpm=new_bpm, key=new_key, time_signature=new_time)
            store(project)
            return overview(project)

    @tool
    def save_project() -> dict:
        """Save the open song. (It also saves by itself after every change.)"""
        with LOCK:
            project = current()
            store(project)
            return {"saved": project["name"], "tracks": len(project["tracks"]),
                    "keep_it_safe": f"A free host wipes its disk when it sleeps. Ask the user to open "
                                    f"{PUBLIC_URL}/upload and tap 'Download backup'."}

    @tool
    def load_project(name: str) -> dict:
        """Open a saved song and show its tracks, mixer and effects. Use this to see the current state."""
        with LOCK:
            path = PROJECTS / f"{slugify(name)}.json"
            if not path.exists():
                names = [json.loads(p.read_text(encoding="utf-8"))["name"] for p in PROJECTS.glob("*.json")]
                raise StudioError(f"There is no project called '{name}'. Saved: {', '.join(names) or 'none'}.")
            STATE["project"] = json.loads(path.read_text(encoding="utf-8"))
            return overview(STATE["project"])

    @tool(read_only=True)
    def list_projects() -> dict:
        """List saved songs and show which one is open."""
        with LOCK:
            rows = []
            for path in sorted(PROJECTS.glob("*.json")):
                data = json.loads(path.read_text(encoding="utf-8"))
                rows.append({"name": data["name"], "bpm": data["bpm"], "key": data["key"],
                             "tracks": len(data["tracks"]), "saved_at": data.get("saved_at")})
            opened = STATE["project"]["name"] if STATE["project"] else None
            return {"open_project": opened, "projects": rows}

    # ---- instruments and drums ----

    @tool(read_only=True)
    def list_gm_instruments() -> dict:
        """All 128 instruments with their program numbers, plus drum kits and drum names."""
        numbered, count = {}, 0
        for family, names in GM.items():
            numbered[family] = ", ".join(f"{count + i} {name}" for i, name in enumerate(names))
            count += len(names)
        return {"instruments": numbered,
                "drum_kits_for_channel_10": {str(k): v for k, v in DRUM_KITS.items()},
                "drum_names": DRUMS}

    @tool
    def add_midi_track(track_name: str, program: int, channel: int, notes: Notes,
                       loop_length_beats: float = 0, loop_count: int = 1) -> dict:
        """Add an instrument or drum track (or replace the notes of an existing one).

        program: instrument number 0-127 from list_gm_instruments. On channel 10 it picks the drum kit.
        channel: 10 = drums. Any other number (1-16) = instrument.
        loop_length_beats + loop_count: repeat the whole pattern, e.g. 4 and 8 = one bar played 8 times."""
        with LOCK:
            project = current()
            check_range("channel", channel, 1, 16)
            drums = channel in (9, 10)
            program = int(check_range("program", program, 0, 127))
            full = expand_notes(notes, drums, project["bpm"], loop_length_beats, loop_count)
            state = put_track(project, track_name, {"type": "midi", "program": program,
                                                    "drums": drums, "notes": full})
            return {"result": state, **describe(find_track(project, track_name)),
                    "ends_at_beat": round(max(n[1] + n[2] for n in full), 2)}

    @tool(read_only=True)
    def list_sample_library() -> dict:
        """List the built-in modern sounds: kicks, snares, hats, bass hits, percussion, loops, textures.
        They are public domain, so songs made with them can be released. Use the names in
        add_sample_pattern (one-shots) or add_audio_track (loops and textures)."""
        labels = {"bd": "kicks", "sn": "snares", "hat": "hi-hats", "ride": "rides", "drum": "acoustic drums",
                  "elec": "electronic hits", "perc": "percussion", "bass": "bass hits", "loop": "loops",
                  "arovane": "beat loops", "ambi": "textures", "guit": "guitar", "vinyl": "vinyl noises",
                  "tabla": "tabla", "glitch": "glitches"}
        groups: dict[str, list] = {}
        for name in library():
            groups.setdefault(labels.get(name.split("_")[0], "other"), []).append(name)
        return {"sounds": {k: ", ".join(v) for k, v in groups.items()}}

    @tool
    def add_sample_pattern(track_name: str, sample_filename: str,
                           trigger_beats: Annotated[list[float], BeforeValidator(unwrap)],
                           pitch_semitones: float = 0, reverse: bool = False,
                           loop_length_beats: float = 0, loop_count: int = 1) -> dict:
        """Play a one-shot sound at the given beats: an uploaded file or a name from list_sample_library.

        trigger_beats: e.g. [0, 1, 2, 3] hits on every beat of the first 4/4 bar.
        loop_length_beats + loop_count: repeat that pattern."""
        with LOCK:
            project = current()
            path = sound_path(sample_filename)
            probe(path)
            if not trigger_beats:
                raise StudioError("trigger_beats is empty.")
            loops = check_loops(loop_length_beats, loop_count)
            if len(trigger_beats) * loops > MAX_NOTES:
                raise StudioError(f"Too many hits. The limit is {MAX_NOTES}.")
            hits = sorted({round(check_range("trigger beat", b, 0, 1e6) + i * loop_length_beats, 4)
                           for i in range(loops) for b in trigger_beats})
            check_length(hits[-1], project["bpm"])
            state = put_track(project, track_name, {
                "type": "sample", "file": path.name, "triggers": hits, "reverse": bool(reverse),
                "pitch": check_range("pitch_semitones", pitch_semitones, -24, 24)})
            return {"result": state, **describe(find_track(project, track_name))}

    # ---- vocals and loops ----

    @tool(read_only=True)
    def list_uploads() -> dict:
        """List the vocals and samples the user uploaded from their phone."""
        rows = []
        for path in sorted(UPLOADS.iterdir()):
            if path.is_file():
                try:
                    rows.append({"filename": path.name, "seconds": round(probe(path)["seconds"], 1)})
                except StudioError:
                    continue
        return {"uploads": rows, "upload_page": f"{PUBLIC_URL}/upload",
                "note": "" if rows else "Nothing here yet. Ask the user to open the upload page on their phone."}

    @tool
    def add_audio_track(track_name: str, filename: str, start_beat: float = 0, trim_start_sec: float = 0,
                        trim_end_sec: float = 0, stretch_to_bpm: float = 0, pitch_semitones: float = 0,
                        source_bpm: float = 0) -> dict:
        """Add a recording to the song: an uploaded vocal or loop, or a loop from list_sample_library.

        start_beat: beat in the song where it begins.
        trim_start_sec / trim_end_sec: keep only this part, both measured from the start of the
        original file. trim_end_sec=0 keeps everything to the end.
        stretch_to_bpm: change the speed (not the pitch) to fit this tempo. 0 = leave the speed alone.
        source_bpm: real tempo of the file if known. 0 = detect it, which works for loops with a beat
        but not for a solo voice.
        pitch_semitones: move up or down without changing the speed."""
        with LOCK:
            project = current()
            path = sound_path(filename)
            seconds = probe(path)["seconds"]
            start = check_range("trim_start_sec", trim_start_sec, 0, 36000)
            end = check_range("trim_end_sec", trim_end_sec, 0, 36000)
            if (end and end <= start) or (seconds and start >= seconds):
                raise StudioError(f"That trim leaves nothing. '{path.name}' is {seconds:.1f} seconds long.")
            beat = check_range("start_beat", start_beat, 0, 1e6)
            check_length(beat, project["bpm"])
            track = {"type": "audio", "file": path.name, "start_beat": beat, "trim_start": start,
                     "trim_end": end, "autotune": None,
                     "stretch_to_bpm": check_range("stretch_to_bpm", stretch_to_bpm, 30, 300) if stretch_to_bpm else 0,
                     "source_bpm": check_range("source_bpm", source_bpm, 20, 400) if source_bpm else 0,
                     "pitch": check_range("pitch_semitones", pitch_semitones, -24, 24)}

        def finish(info: dict) -> dict:
            with LOCK:
                now = latest(project)
                for old in now["tracks"]:  # keep auto-tune when the same recording is only moved or trimmed
                    if old["name"].lower() == track_name.strip().lower() and old.get("file") == track["file"]:
                        track["autotune"] = old.get("autotune")
                state = put_track(now, track_name, track)
                length = info.pop("seconds")
                return {"result": state, **describe(find_track(now, track_name)), **info,
                        "length_seconds": length,
                        "ends_at_beat": round(beat + length * now["bpm"] / 60, 2)}

        return start_job("clip", {"track": track}, finish=finish)

    @tool
    def apply_vocal_autotune(track_name: str, key: str = "", strength: float = 0.7) -> dict:
        """Snap a vocal track to the notes of a key.

        key: e.g. 'A minor'. Leave empty to use the song's key.
        strength: 0 = off, 0.3-0.6 = natural, 1.0 = hard robotic effect.
        Works on an audio track with one voice and no music behind it."""
        with LOCK:
            project = current()
            track = find_track(project, track_name)
            if track["type"] != "audio":
                raise StudioError(f"'{track['name']}' is not a vocal. Auto-tune only works on tracks "
                                  "made with add_audio_track.")
            amount = check_range("strength", strength, 0, 1)
            tune = {"key": parse_key(key or project["key"])[2], "strength": amount} if amount else None
            if tune is None:
                track["autotune"] = None
                store(project)
                return {"status": "done", "result": "auto-tune is off", "track": track["name"]}
            wanted = {**track, "autotune": tune}

        def finish(info: dict) -> dict:
            with LOCK:
                now = latest(project)
                find_track(now, track_name)["autotune"] = tune
                store(now)
            return {"result": "auto-tuned", "track": wanted["name"], **tune, **info}

        return start_job("clip", {"track": wanted}, finish=finish)

    # ---- editing ----

    @tool(destructive=True)
    def edit_or_delete_track(track_name: str,
                             action: Literal["view", "replace_notes", "append_notes", "delete"],
                             new_notes: Notes | None = None) -> dict:
        """View, change or delete a track.

        view: show its settings and notes. replace_notes / append_notes: use new_notes (instrument and
        drum tracks; for a sample track the 'start' of each note becomes a trigger beat).
        delete: remove the track. This cannot be undone."""
        with LOCK:
            project = current()
            track = find_track(project, track_name)
            if action == "delete":
                project["tracks"].remove(track)
                store(project)
                return {"deleted": track["name"], "tracks_left": [t["name"] for t in project["tracks"]]}
            if action == "view":
                info = describe(track)
                if track["type"] == "midi":
                    info["pitch_start_duration_velocity"] = sorted(track["notes"], key=lambda n: n[1])[:500]
                elif track["type"] == "sample":
                    info["trigger_beats"] = track["triggers"][:500]
                return info
            if track["type"] == "audio":
                raise StudioError("An uploaded recording has no notes. Use add_audio_track with the same "
                                  "track name to change its trim, position, speed or pitch.")
            keep = action == "append_notes"
            if track["type"] == "midi":
                full = expand_notes(new_notes or [], track["drums"], project["bpm"], 0, 1)
                full = (track["notes"] if keep else []) + full
                if len(full) > MAX_NOTES:
                    raise StudioError(f"The limit per track is {MAX_NOTES} notes.")
                track["notes"] = full
            else:
                if not new_notes:
                    raise StudioError("The notes list is empty.")
                hits = {round(n.start, 4) for n in new_notes} | set(track["triggers"] if keep else [])
                check_length(max(hits), project["bpm"])
                track["triggers"] = sorted(hits)
            store(project)
            return {"result": action, **describe(track)}

    # ---- mixer and effects ----

    @tool
    def set_track_mixer(track_name: str, volume_db: float | None = None, pan: float | None = None,
                        mute: bool | None = None, solo: bool | None = None) -> dict:
        """Set volume, left/right position, mute and solo. Anything you leave out stays as it is.

        volume_db: 0 = original level, -6 = about half as loud in the mix, max +12.
        pan: -1 = left, 0 = center, 1 = right."""
        with LOCK:
            project = current()
            track = find_track(project, track_name)
            new = dict(track["mixer"])
            if volume_db is not None:
                new["volume_db"] = check_range("volume_db", volume_db, -60, 12)
            if pan is not None:
                new["pan"] = check_range("pan", pan, -1, 1)
            if mute is not None:
                new["mute"] = mute
            if solo is not None:
                new["solo"] = solo
            track["mixer"] = new
            store(project)
            return {"track": track["name"], "mixer": new,
                    "you_will_hear": [t["name"] for t in audible(project)]}

    @tool
    def set_track_fx(track_name: str, highpass_hz: float | None = None, lowpass_hz: float | None = None,
                     compression_ratio: float | None = None, reverb_room: float | None = None,
                     delay_seconds: float | None = None, delay_mix: float | None = None,
                     chorus_mix: float | None = None, distortion_db: float | None = None,
                     reverb_mix: float | None = None, compression_threshold_db: float | None = None) -> dict:
        """Set a track's effects. Anything you leave out stays as it is. 0 turns an effect off.

        highpass_hz: cut rumble below this (vocals 80-120). lowpass_hz: cut brightness above this.
        compression_ratio: 1 = off, 2-4 = steady, 8+ = squashed. compression_threshold_db: default -20.
        reverb_room: room size 0-1. reverb_mix: amount of reverb 0-1 (default 0.25).
        delay_seconds: echo time up to 2 (half a beat = 30 / bpm). delay_mix: amount of echo 0-1.
        chorus_mix: 0-1 wide shimmer. distortion_db: 0-40 grit."""
        limits = {"highpass_hz": (highpass_hz, 0, 18000), "lowpass_hz": (lowpass_hz, 0, 20000),
                  "compression_ratio": (compression_ratio, 0, 20), "reverb_room": (reverb_room, 0, 1),
                  "delay_seconds": (delay_seconds, 0, 2), "delay_mix": (delay_mix, 0, 1),
                  "chorus_mix": (chorus_mix, 0, 1), "distortion_db": (distortion_db, 0, 40),
                  "reverb_mix": (reverb_mix, 0, 1), "compression_threshold_db": (compression_threshold_db, -60, 0)}
        with LOCK:
            project = current()
            track = find_track(project, track_name)
            new = dict(track["fx"])
            for name, (value, low, high) in limits.items():
                if value is not None:
                    new[name] = check_range(name, value, low, high)
            new["compression_ratio"] = max(new["compression_ratio"], 1.0)
            if delay_seconds and not new["delay_mix"]:
                new["delay_mix"] = 0.25  # an echo time without an amount would be silent
            track["fx"] = new
            store(project)
            return {"track": track["name"], "fx": new}

    # ---- finishing ----

    @tool(read_only=True)
    def analyze_mix() -> dict:
        """Measure the mix so you can 'hear' it: loudness, level of each track, bass/mid/treble balance,
        stereo width and tips. Use it before rendering, and after big changes."""
        with LOCK:
            snapshot = json.loads(json.dumps(current()))
        return start_job("analyze", {"project": snapshot})

    @tool
    def render_song(export_format: Literal["mp3", "wav", "both"] = "mp3", master_drive_db: float = 3,
                    export_stems: bool = False) -> dict:
        """Mix and master the open song and return links the user can tap to listen.

        master_drive_db: 0 = gentle and dynamic, 3 = balanced, 6-9 = loud and dense, 12 = squashed.
        export_stems: also export every track as its own file."""
        with LOCK:
            snapshot = json.loads(json.dumps(current()))
        drive = check_range("master_drive_db", master_drive_db, 0, 18)

        def finish(info: dict) -> dict:
            def link(name):
                return f"{PUBLIC_URL}/tracks/{name}"
            return {"song": snapshot["name"], "listen": [link(f) for f in info["files"]],
                    "length_seconds": info["seconds"], "loudness_lufs": info["loudness_lufs"],
                    "stems": {track: [link(f) for f in files] for track, files in info["stems"].items()},
                    "note": "Give the user the listen link. Links stop working when a free host goes to "
                            "sleep, so suggest downloading songs they want to keep."}

        return start_job("render", {"project": snapshot, "export_format": export_format,
                                    "master_drive_db": drive, "export_stems": export_stems}, finish=finish)

    @tool(read_only=True)
    def check_job(job_id: str) -> dict:
        """Keep waiting for a job that answered 'still working'."""
        job = JOBS.get(job_id.strip())
        if job is None:
            raise StudioError("I don't know that job. The server may have restarted, so please start it again.")
        return report_job(job)

    return mcp


# ----------------------------------------------------------------------------
# 7. WEB PAGES (upload, songs, backup)
# ----------------------------------------------------------------------------

STYLE = """
:root{color-scheme:light dark;--bg:#f6f4ef;--card:#fff;--ink:#1d1b18;--soft:#6a655c;--line:#ddd7cb;--go:#c2410c}
@media(prefers-color-scheme:dark){:root{--bg:#171512;--card:#221f1b;--ink:#f3efe7;--soft:#a8a196;--line:#3a352e;--go:#f97316}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:17px/1.5 system-ui,sans-serif}
main{max-width:34rem;margin:auto;padding:24px 16px 64px}
h1{font-size:1.6rem;line-height:1.2;margin:0 0 4px}h2{font-size:1.1rem;margin:0 0 8px}
p{margin:0 0 12px}.soft{color:var(--soft);font-size:.95rem}
section{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:18px;margin-top:16px}
.big,button{display:block;width:100%;min-height:56px;padding:14px;border:0;border-radius:12px;background:var(--go);
color:#fff;font:600 1.1rem system-ui,sans-serif;text-align:center;text-decoration:none;cursor:pointer}
.big.main{min-height:120px;font-size:1.35rem;display:flex;align-items:center;justify-content:center}
.plain{background:transparent;color:var(--ink);border:1px solid var(--line)}
:focus-visible{outline:3px solid var(--ink);outline-offset:2px}
input[type=file]{position:absolute;opacity:0;width:1px;height:1px}
input[type=file]:focus-visible+label{outline:3px solid var(--ink);outline-offset:2px}
input[type=password],input[type=text]{width:100%;min-height:52px;padding:12px;margin-bottom:12px;border:1px solid var(--line);
border-radius:12px;background:var(--bg);color:var(--ink);font:16px ui-monospace,monospace}
ul{list-style:none;margin:0;padding:0}li{padding:10px 0;border-top:1px solid var(--line);overflow-wrap:anywhere}
li:first-child{border-top:0}audio{width:100%;margin-top:6px}.gap{margin-top:12px}
#status{margin:12px 0 0;font-weight:600}#status:empty{display:none}
"""

UPLOAD_SCRIPT = """
const status=document.getElementById('status');
document.querySelectorAll('input[type=file]').forEach(box=>box.addEventListener('change',()=>{
  if(!box.files.length)return;
  const data=new FormData();for(const f of box.files)data.append('files',f);
  const call=new XMLHttpRequest();call.open('POST','/upload');call.setRequestHeader('Accept','application/json');
  call.upload.onprogress=e=>{if(e.lengthComputable){const p=Math.round(100*e.loaded/e.total);
    status.textContent=p<100?'Uploading '+p+'%. Keep this page open.':'Checking your file...';}};
  call.onload=()=>{let a={};try{a=JSON.parse(call.responseText)}catch(e){}
    if(!a.list){status.textContent=a.message||'That did not work. Refresh the page and try again.';return}
    status.textContent=a.message;document.getElementById('list').innerHTML=a.list;box.value='';};
  call.onerror=()=>{status.textContent='The connection dropped. Please try again.'};
  status.textContent='Starting...';call.send(data);
}));
document.getElementById('copy').addEventListener('click',async e=>{
  const field=document.getElementById('link');
  try{await navigator.clipboard.writeText(field.value)}catch(err){field.select();document.execCommand('copy')}
  e.target.textContent='Copied';setTimeout(()=>e.target.textContent='Copy connector link',2000);
});
"""


def safe_filename(name: str) -> str:
    path = Path(str(name).replace("\\", "/"))
    stem = re.sub(r"[^\w.-]+", "_", Path(path.name).stem).strip("._-")[:80] or "audio"
    return stem + Path(path.name).suffix.lower()


def free_name(name: str) -> Path:
    path, number = UPLOADS / name, 2
    while path.exists():
        path = UPLOADS / f"{Path(name).stem}-{number}{Path(name).suffix}"
        number += 1
    return path


def valid_project(data) -> bool:
    """Check a project from a backup file before trusting it."""
    try:
        parse_key(data["key"])
        parse_time_signature(data["time_signature"])
        check_range("bpm", data["bpm"], 30, 300)
        if not data["name"] or slugify(data["name"]) != data["slug"] or len(data["tracks"]) > MAX_TRACKS:
            return False
        for track in data["tracks"]:
            if set(track["mixer"]) != set(NO_MIX) or set(track["fx"]) != set(NO_FX):
                return False
            describe(track)
        project_end_beat(data)
        return True
    except (StudioError, KeyError, TypeError, ValueError, IndexError, AttributeError):
        return False


def restore_backup(archive_path: Path) -> list[str]:
    restored, room = [], 1024 ** 3
    with zipfile.ZipFile(archive_path) as archive:
        for item in archive.infolist():
            folder, _, name = item.filename.rpartition("/")
            room -= item.file_size
            if item.is_dir() or room < 0 or not name:
                continue
            if folder == "projects" and name.endswith(".json") and item.file_size < 20_000_000:
                try:
                    data = json.loads(archive.read(item))
                except ValueError:
                    continue
                if valid_project(data):
                    with LOCK:
                        store(data)
                        STATE["project"] = data
                    restored.append(f"song: {data['name']}")
            elif folder == "uploads" and Path(name).suffix.lower() in AUDIO_TYPES:
                target = UPLOADS / safe_filename(name)
                with archive.open(item) as source, open(target, "wb") as out:
                    shutil.copyfileobj(source, out)
                restored.append(target.name)
    if not restored:
        raise StudioError("I found no songs or recordings in that ZIP. Use a backup made on this page.")
    return restored


def keep_upload(name: str, source) -> list[str]:
    """Check one uploaded file and keep it. Returns the saved names."""
    ending = Path(name).suffix.lower()
    if ending != ".zip" and ending not in AUDIO_TYPES:
        raise StudioError(f"{name}: please use mp3, wav, m4a or ogg.")
    handle, tmp_name = tempfile.mkstemp(dir=CACHE, prefix="partial-", suffix=ending)
    tmp = Path(tmp_name)
    try:
        with os.fdopen(handle, "wb") as out:
            shutil.copyfileobj(source, out)
        if ending == ".zip":
            try:
                return restore_backup(tmp)
            except zipfile.BadZipFile:
                raise StudioError(f"{name}: this ZIP is damaged.") from None
        try:
            probe(tmp)
        except StudioError:
            raise StudioError(f"{name}: this is not an audio file I can read.") from None
        target = free_name(safe_filename(name))
        tmp.chmod(0o644)
        shutil.move(tmp, target)
        return [target.name]
    finally:
        tmp.unlink(missing_ok=True)


def add_web_pages(mcp):
    from starlette.background import BackgroundTask
    from starlette.concurrency import run_in_threadpool
    from starlette.responses import FileResponse, HTMLResponse, JSONResponse, PlainTextResponse, RedirectResponse

    ticket = hmac.new(KEY.encode(), b"studio-cookie", hashlib.sha256).hexdigest()

    def page(title: str, body: str, code: int = 200):
        return HTMLResponse(
            f"<!doctype html><html lang=en><meta charset=utf-8><meta name=viewport "
            f"content='width=device-width,initial-scale=1'><meta name=robots content=noindex>"
            f"<title>{html.escape(title)}</title><style>{STYLE}</style><main>{body}</main></html>",
            status_code=code, headers={"Cache-Control": "no-store", "Referrer-Policy": "no-referrer"})

    def unlocked(request) -> bool:
        return KEY_OK and hmac.compare_digest(request.cookies.get("studio", ""), ticket)

    def door(wrong: bool = False):
        if not KEY_OK:
            return page("Set your key", "<h1>One step left</h1><section><p>Your studio is running, but it is "
                        "locked because it has no key yet.</p><p>On your hosting site, add an environment "
                        "variable (or secret) named <b>STUDIO_KEY</b>. Use at least 12 letters and numbers. "
                        "Then restart the studio and refresh this page.</p></section>", 503)
        note = "<p id=status>That key is not right. Please try again.</p>" if wrong else ""
        return page("Open your studio", "<h1>AI Music Studio</h1><section><form method=post action=/login>"
                    "<p><label for=key>Type your studio key. This phone will remember it.</label></p>"
                    "<input id=key type=password name=key autocomplete=current-password required>"
                    f"<button>Open my studio</button>{note}</form></section>", 401 if wrong else 200)

    def upload_list() -> str:
        names = sorted(p.name for p in UPLOADS.iterdir() if p.is_file())
        return "".join(f"<li>{html.escape(n)}</li>" for n in names) or "<li class=soft>Nothing yet.</li>"

    def upload_page(message: str = "", code: int = 200):
        accept = ",".join(["audio/*", *sorted(AUDIO_TYPES)])
        return page("Upload", f"""
<h1>AI Music Studio</h1><p class=soft>Send your recordings to Claude.</p>
<section><form method=post action=/upload enctype=multipart/form-data>
<input type=file id=audio name=files multiple accept="{accept}"><label class="big main" for=audio>Upload vocals or samples</label>
<noscript><button class=gap>Send</button></noscript></form><p id=status role=status>{html.escape(message)}</p></section>
<section><h2>Saved files</h2><ul id=list>{upload_list()}</ul></section>
<section><h2>Your songs</h2><a class="big plain" href=/tracks>Listen to finished songs</a></section>
<section><h2>Backup</h2><p class=soft>Free hosting erases everything when the studio goes to sleep. Download a backup
before you stop, and restore it next time.</p><a class="big plain" href=/backup>Download backup</a>
<form class=gap><input type=file id=zip accept=".zip,application/zip"><label class="big plain" for=zip>Restore a backup</label></form></section>
<section><h2>Connect Claude</h2><p class=soft>Paste this into Claude as a custom connector. Keep it private: anyone who
has this link can use your studio.</p><input type=text id=link readonly aria-label="Connector link"
value="{html.escape(PUBLIC_URL)}/{KEY}/mcp"><button type=button id=copy>Copy connector link</button></section>
<script>{UPLOAD_SCRIPT}</script>""", code)

    @mcp.custom_route("/", methods=["GET", "HEAD"])
    async def home(request):
        return page("AI Music Studio", "<h1>AI Music Studio</h1><p class=soft>The studio is awake.</p>"
                    "<section><a class='big main' href=/upload>Open my studio</a></section>")

    @mcp.custom_route("/healthz", methods=["GET", "HEAD"])
    async def health(request):
        return PlainTextResponse("ok")

    @mcp.custom_route("/login", methods=["POST"])
    async def login(request):
        form = await request.form(max_files=0, max_fields=5)
        typed = re.sub(r"[^A-Za-z0-9_-]", "", str(form.get("key", "")))
        if not KEY_OK or not hmac.compare_digest(typed, KEY):
            return door(wrong=True)
        answer = RedirectResponse("/upload", status_code=303)
        answer.set_cookie("studio", ticket, max_age=365 * 86400, httponly=True, samesite="lax",
                          secure=PUBLIC_URL.startswith("https"))
        return answer

    @mcp.custom_route("/upload", methods=["GET"])
    async def upload_get(request):
        return upload_page() if unlocked(request) else door()

    @mcp.custom_route("/upload", methods=["POST"])
    async def upload_post(request):
        wants_json = "application/json" in request.headers.get("accept", "")

        def reply(message: str, code: int, show_list: bool = True):
            if wants_json:
                extra = {"list": upload_list()} if show_list else {}
                return JSONResponse({"message": message, **extra}, status_code=code)
            return upload_page(message, code) if show_list else page("Upload", f"<h1>{html.escape(message)}</h1>", code)

        if not unlocked(request):
            return reply("Please open the page again and type your key.", 401, False) if wants_json else door()
        size = request.headers.get("content-length", "")
        if not size.isdigit() or int(size) > MAX_UPLOAD_BYTES:
            return reply(f"Too big. The limit is {MAX_UPLOAD_BYTES // 1024 ** 2} MB at a time.", 413, False)
        saved, problems = [], []
        async with request.form(max_files=30, max_fields=5) as form:
            for item in form.getlist("files"):
                if isinstance(item, str) or not item.filename:
                    continue
                try:
                    saved += await run_in_threadpool(keep_upload, item.filename, item.file)
                except StudioError as problem:
                    problems.append(str(problem))
        parts = [f"Saved: {', '.join(saved)}."] if saved else []
        message = " ".join(parts + problems) or "Choose a file first."
        return reply(message, 200 if saved else 400)

    @mcp.custom_route("/tracks", methods=["GET"])
    async def songs(request):
        if not unlocked(request):
            return door()
        files = sorted((p for p in TRACKS.iterdir() if p.is_file()), key=lambda p: -p.stat().st_mtime)
        rows = "".join(f"<li><a href='/tracks/{html.escape(p.name)}'>{html.escape(p.name)}</a>"
                       f"<audio controls preload=none src='/tracks/{html.escape(p.name)}'></audio></li>" for p in files)
        return page("Your songs", "<h1>Your songs</h1><p class=soft>Newest first. Hold a name to download it.</p>"
                    f"<section><ul>{rows or '<li class=soft>No songs yet. Ask Claude to make one.</li>'}</ul></section>"
                    "<p class=gap><a class='big plain' href=/upload>Back</a></p>")

    @mcp.custom_route("/tracks/{name}", methods=["GET", "HEAD"])
    async def song_file(request):
        # Songs have a random code in their name, so a link can be shared without sharing the key.
        path = TRACKS / Path(request.path_params["name"]).name
        if not path.is_file():
            return page("Not found", "<h1>That song is gone</h1><section><p>Free hosting erases songs when the "
                        "studio goes to sleep. Ask Claude to render it again.</p></section>", 404)
        kind = "audio/mpeg" if path.suffix == ".mp3" else "audio/wav"
        return FileResponse(path, media_type=kind)

    @mcp.custom_route("/backup", methods=["GET"])
    async def backup(request):
        if not unlocked(request):
            return door()

        def build() -> Path:
            handle, name = tempfile.mkstemp(dir=CACHE, prefix="partial-", suffix=".zip")
            os.close(handle)
            with zipfile.ZipFile(name, "w", zipfile.ZIP_STORED) as archive:
                for path in PROJECTS.glob("*.json"):
                    archive.write(path, f"projects/{path.name}", zipfile.ZIP_DEFLATED)
                for path in UPLOADS.iterdir():
                    if path.is_file():
                        archive.write(path, f"uploads/{path.name}")
            return Path(name)

        path = await run_in_threadpool(build)
        return FileResponse(path, media_type="application/zip",
                            filename=f"music-studio-backup-{time.strftime('%Y-%m-%d')}.zip",
                            background=BackgroundTask(path.unlink, missing_ok=True))


# ----------------------------------------------------------------------------
# 8. START
# ----------------------------------------------------------------------------

def self_test():
    """Runs while the image is being built. Proves every part works and warms up librosa."""
    import numpy as np
    import soundfile as sf

    make_folders()
    assert len(library()) > 150, "The built-in sounds are missing."
    t = np.arange(SR * 4) / SR
    pitch = 220 * 2 ** (np.repeat([0.4, 2.35, 3.4, -0.4], SR) / 12)
    voice = sum(np.sin(2 * np.pi * k * np.cumsum(pitch) / SR) / k for k in range(1, 8)) * 0.2
    voice *= 0.6 + 0.4 * (np.sin(2 * np.pi * 2 * t) > 0)
    path = UPLOADS / "selftest.wav"
    sf.write(path, voice, SR)
    clip = {"name": "voice", "type": "audio", "file": path.name, "start_beat": 0, "trim_start": 0, "trim_end": 0,
            "stretch_to_bpm": 100, "source_bpm": 0, "pitch": 1, "autotune": {"key": "A minor", "strength": 1.0}}
    piano = {"name": "piano", "type": "midi", "program": 0, "drums": False, "notes": [[60, 0, 1, 90], [64, 1, 1, 90]]}
    drums = {"name": "drums", "type": "midi", "program": 0, "drums": True, "notes": [[36, 0, 1, 100], [38, 1, 1, 100]]}
    hits = {"name": "hits", "type": "sample", "file": path.name, "triggers": [0, 2], "pitch": 2, "reverse": True}
    every_fx = {**NO_FX, "highpass_hz": 80, "lowpass_hz": 9000, "compression_ratio": 3, "reverb_room": 0.3,
                "delay_seconds": 0.2, "delay_mix": 0.2, "chorus_mix": 0.2, "distortion_db": 3}
    kick = {"name": "kick", "type": "sample", "file": "bd_haus", "triggers": [0, 1, 2, 3], "pitch": 0, "reverse": False}
    tracks = [{**t, "mixer": dict(NO_MIX), "fx": dict(every_fx)} for t in (clip, piano, drums, hits, kick)]
    project = {"name": "Self test", "slug": "self-test", "bpm": 120, "key": "A minor",
               "time_signature": "4/4", "tracks": tracks}
    result = call_worker({"kind": "render", "project": project, "export_format": "both",
                          "master_drive_db": 3, "export_stems": True})
    call_worker({"kind": "analyze", "project": project})
    assert len(result["files"]) == 2 and len(result["stems"]) == 5, result
    build_mcp()
    for folder in (UPLOADS, TRACKS, CACHE):
        for leftover in folder.iterdir():
            leftover.unlink()
    print("SELF TEST PASSED", result["seconds"], "seconds of music,", result["loudness_lufs"], "LUFS")


def serve():
    import uvicorn

    make_folders()
    try:
        open_latest()
    except (ValueError, OSError):
        pass
    mcp = build_mcp()
    add_web_pages(mcp)
    # Without a proper key the door stays shut: Claude's address becomes a random secret.
    door = KEY if KEY_OK else secrets.token_urlsafe(32)
    app = mcp.http_app(path=f"/{door}/mcp", transport="http", stateless_http=True,
                       host_origin_protection=False)
    print(f"AI Music Studio is ready. Open {PUBLIC_URL}/upload on your phone.", flush=True)
    if not KEY_OK:
        print("LOCKED: set STUDIO_KEY to at least 12 letters and numbers.", flush=True)
    # The access log is off because Claude's address contains your key.
    uvicorn.run(app, host="0.0.0.0", port=PORT, access_log=False, proxy_headers=True,
                forwarded_allow_ips="*", timeout_keep_alive=65)


if __name__ == "__main__":
    if "--worker" in sys.argv:
        worker_main()
    elif "--listen" in sys.argv:
        listen_main(*sys.argv[2:5])
    elif "--self-test" in sys.argv:
        self_test()
    else:
        serve()
