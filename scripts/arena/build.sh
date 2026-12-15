#!/usr/bin/env bash
# Build the standalone checker. PGO uses only the standard library's Init module.
set -euo pipefail
target=$(rustc -vV | sed -n 's/^host: //p')
dest="$PWD/kernel/target/arena"
binary="$dest/$target/release/leck-kernel"
build=(cargo build --release --locked --features malachite -p leck-kernel
       --target "$target" --target-dir "$dest")
# Setting RUSTFLAGS overrides the checkout's Cargo defaults. Preserve the
# local CPU default unless the benchmark host specifies its own flags.
: "${RUSTFLAGS=-Ctarget-cpu=native}"
export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }-Csymbol-mangling-version=v0"
if [[ $# == 0 ]]; then
    "${build[@]}"
    exit
fi

profile=$(mktemp -d)
trap 'rm -rf -- "$profile"' EXIT
input=$1
if [[ "$input" == --train-init ]]; then
    # Arena builds the checker before preparing any tests. Use the project's
    # pinned Lean toolchain to generate the training corpus independently.
    input="$profile/init.ndjson"
    "$(lean --print-prefix)/bin/leanexport" Init > "$input"
fi
python3 - "$input" <<'PY'
import sys
from pathlib import Path
sys.path.insert(0, "scripts/arena")
from inputs import select

init = next(c for c in select("mathlib") if c.name == "init")
init.check(Path(sys.argv[1]))
PY
profdata="$(rustc --print sysroot)/lib/rustlib/$target/bin/llvm-profdata"
if [[ ! -x "$profdata" ]]; then
    # Arena's Nix environment supplies the matching LLVM tools on PATH.
    profdata=llvm-profdata
fi
mkdir "$profile/raw"
RUSTFLAGS="$RUSTFLAGS -Cprofile-generate=$profile/raw" "${build[@]}"
LLVM_PROFILE_FILE="$profile/raw/%p-%m.profraw" "$binary" -j 4 "$input"
"$profdata" merge -o "$profile/merged.profdata" "$profile"/raw/*.profraw
RUSTFLAGS="$RUSTFLAGS -Cprofile-use=$profile/merged.profdata" "${build[@]}"
