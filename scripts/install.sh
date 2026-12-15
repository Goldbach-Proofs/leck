#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$root"
if [ "$#" -gt 1 ]; then
    echo "usage: $0 [install-prefix]" >&2
    exit 2
fi
prefix=${1:-"$HOME/.local"}
host=$(rustc -vV | sed -n 's/^host: //p')
# Keep host binaries separate from both plain Cargo builds and archives.
out="$root/target/install"
lake build leck-worker
cargo build --release --locked --features malachite --target "$host" --target-dir "$out"
install -d "$prefix/bin"
install -m 0755 .lake/build/bin/leck-worker "$prefix/bin/leck-worker"
for tool in leck leck-kernel; do
    install -m 0755 "$out/$host/release/$tool" "$prefix/bin/$tool"
    "$prefix/bin/$tool" --version
done
