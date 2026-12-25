#!/bin/sh
# Checks words.wave, has Clang compare it with the headers, and runs it under sanitizers.
#     experiments/bind/words/run.sh DIR      # an empty folder; after `cargo build`
set -eu
here=$(cd "$(dirname "$0")" && pwd)
wave=$here/../../../target/debug/wave
out=$1
rm -f "$out"/words.db*
"$wave" check "$here/words.wave"
python3 "$here/../against.py" "$here/words.wave" "$here/glue.h"
"$wave" run "$here/words.wave" "$out/words.db" </dev/null || echo "wave run: $?"
"$wave" build "$here/words.wave" --sanitize -o "$out/words"
"$out/words" "$out/words.db" <"$here/../../../SPEC.md"
echo "again, into the same file:"
"$out/words" "$out/words.db" </dev/null
"$out/words" /no/such/folder/words.db </dev/null || echo "without a file: $?"
