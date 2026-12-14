#!/usr/bin/env bash
# Build the standalone checker. PGO uses only the standard library's Init module.
set -euo pipefail
target=$(rustc -vV | sed -n 's/^host: //p')
dest="$PWD/kernel/target/arena"
binary="$dest/$target/release/leck-kernel"
build=(cargo build --manifest-path kernel/Cargo.toml --bin leck-kernel --locked --release
       --features malachite --target "$target" --target-dir "$dest")
# Keep codegen identical on runners with and without AVX-512, including the software counter.
export RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Csymbol-mangling-version=v0"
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
