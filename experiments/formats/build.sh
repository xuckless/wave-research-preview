#!/bin/sh
# Builds what run.py compares into FOLDER/bin, and the files into FOLDER/d. Nothing is fetched: who is not there is left out.
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$here/../..
mkdir -p "$1/bin"
cd "$1"
"$root/target/release/wave" build "$here/ours.wave" -o "$PWD/bin/ours"

cpu= rust_cpu=
if [ "$(uname -m)" = x86_64 ]; then cpu=-march=x86-64-v3 rust_cpu="-C target-cpu=x86-64-v3"; fi
clang -O3 $cpu -w "$here/system.c" -o bin/system -lz -l:libyyjson.so.0 -l:libdeflate.so.0 || echo "without yyjson, libdeflate and zlib"
# Cargo writes beside its settings, so it gets a copy.
cp -r "$here/rust" .
for more in "" raw zlibrs; do
    RUSTFLAGS=$rust_cpu CARGO_TARGET_DIR=$PWD/rust/target cargo build --offline --release -q --manifest-path rust/Cargo.toml ${more:+--features $more} \
        && cp rust/target/release/fast "bin/rust${more:+-$more}" || echo "without serde_json and flate2 $more"
done
(cd "$here/go" && GOAMD64=v3 GOPROXY=off CGO_ENABLED=0 go build -o "$OLDPWD/bin/go" .) || echo "without Go"
python3 "$here/files.py" d "$root" "$root/target/release/wave"
