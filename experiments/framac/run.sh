#!/bin/sh
# Needs Docker. About ten minutes on ten cores, nearly all of it Frama-C under x86 emulation.
cd "$(dirname "$0")"; docker build -q --platform linux/amd64 -t wave-framac .
out=$(mktemp -d); chmod 777 "$out"
r() { docker run --rm --platform linux/amd64 -e PYTHONHASHSEED=0 -e OUT="/out/$1.json" -v "$PWD":/src:ro -v "$out":/out wave-framac sh -c "cd /src && python3 -B $2"; }
r a "bench.py withdraw clamp skip_spaces end_of_text has erase saturating_add table_size" &
r b "bench.py lower_bound insert_sorted sum max_of average number reverse is_sorted" & wait
python3 -B report.py "$out/a.json" "$out/b.json"
r p probes.py; r w "probes.py wide"; r c "probes.py cost"
