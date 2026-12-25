FROM python:3.11-slim-bookworm

ENV PYTHONUNBUFFERED=1 \
    STUDIO_DIR=/app \
    SOUNDFONT=/app/soundfont.sf2 \
    NUMBA_CPU_NAME=generic \
    NUMBA_CACHE_DIR=/app/.numba

WORKDIR /app

# 1. Audio programs
RUN apt-get update \
 && apt-get install -y --no-install-recommends \
      ca-certificates fluidsynth ffmpeg libsndfile1 git wget \
 && rm -rf /var/lib/apt/lists/*

# 2. The instrument sounds (FluidR3 General MIDI, 148 MB, from GitHub).
#    If GitHub is down, the same SoundFont is taken from Debian instead.
RUN set -eu; \
    wget -q --tries=3 --timeout=60 -O /app/soundfont.sf2 \
      "https://raw.githubusercontent.com/urish/cinto/f5c3c5fb738af6a75c867cb9991900421c32a8fb/media/FluidR3%20GM.sf2" \
    || { apt-get update; \
         apt-get install -y --no-install-recommends fluid-soundfont-gm; \
         mv /usr/share/sounds/sf2/FluidR3_GM.sf2 /app/soundfont.sf2; \
         rm -rf /var/lib/apt/lists/*; }; \
    head -c 4 /app/soundfont.sf2 | grep -q RIFF; \
    test "$(stat -c %s /app/soundfont.sf2)" -gt 100000000

# 3. Modern drums and loops: Sonic Pi's sample pack from GitHub. It is public domain (CC0).
#    The two "amen" loops are left out because that famous recording belongs to someone.
RUN set -eu; \
    git clone -q --depth 1 --branch v4.6.0 --filter=blob:none --sparse \
      https://github.com/sonic-pi-net/sonic-pi /tmp/sonic-pi; \
    git -C /tmp/sonic-pi sparse-checkout set etc/samples; \
    mkdir -p /app/samples; \
    cp /tmp/sonic-pi/etc/samples/*.flac /tmp/sonic-pi/etc/samples/README.md /app/samples/; \
    rm -rf /tmp/sonic-pi /app/samples/loop_amen*

# 4. Python libraries (build tools are removed again to keep wake-ups fast).
#    The fixed file dates let librosa reuse its warmed-up code after deployment.
COPY requirements.txt .
RUN apt-get update \
 && apt-get install -y --no-install-recommends build-essential \
 && pip install --no-cache-dir -r requirements.txt \
 && apt-get purge -y --auto-remove build-essential \
 && rm -rf /var/lib/apt/lists/* \
 && LIBROSA="$(python -c 'import importlib.util as u; print(u.find_spec("librosa").submodule_search_locations[0])')" \
 && find "$LIBROSA" -name '*.py' -exec touch -d '2025-01-01 00:00:00' {} + \
 && python -m compileall -q -f "$LIBROSA"

# 5. The studio. The self test makes a tiny song with every feature,
#    so a broken build stops here instead of failing later.
COPY server.py .
RUN mkdir -p /app/uploads /app/tracks /app/projects /app/cache /app/.numba \
 && python server.py --self-test \
 && useradd --create-home --uid 1000 studio \
 && chown -R studio:studio /app/uploads /app/tracks /app/projects /app/cache /app/.numba

USER studio
EXPOSE 7860
CMD ["python", "server.py"]
