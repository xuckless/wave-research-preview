#!/bin/sh
# What a call of an export costs, against the same function in plain C. Run `cargo build` first.
set -e
here=$(cd "$(dirname "$0")" && pwd)
into=$(mktemp -d)
trap 'rm -r "$into"' EXIT
# Away from the header here, which was written by hand.
cp "$here/cost.c" "$here/cost_plain.c" "$here/stats.wave" "$into"
wave=$here/../../target/debug/wave
cd "$into"
export WAVE_CACHE="$into/cache"
"$wave" build --lib stats.wave
clang -O3 -ffp-contract=off -c cost_plain.c
clang -O3 cost.c cost_plain.o libstats.a -lm -o cost
./cost
