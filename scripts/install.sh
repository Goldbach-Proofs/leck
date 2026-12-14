#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$root"
prefix=${1:-"$HOME/.local"}
lake build leck-worker
cargo build --locked --release
cargo build --locked --release --manifest-path kernel/Cargo.toml
install -d "$prefix/bin"
install -m 0755 .lake/build/bin/leck-worker "$prefix/bin/leck-worker"
install -m 0755 target/release/leck "$prefix/bin/leck"
install -m 0755 kernel/target/release/leck-kernel "$prefix/bin/leck-kernel"
"$prefix/bin/leck" --version
