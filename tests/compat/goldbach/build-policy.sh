#!/bin/sh
# Build the optional offline policy executable in a separate Lake project.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "$here/../../.." && pwd)
source_file=$(realpath "$1")
dest=$(realpath -m "$2")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -R "$repo/lean" "$work/lean"
cp "$repo/lean-toolchain" "$repo/lakefile.toml" "$work/"
cp "$here/Policy.lean" "$work/lean/GoldPolicy.lean"
python3 - "$source_file" "$work/lean/GoldRef.lean" <<'PY'
import hashlib, pathlib, sys
src, out = map(pathlib.Path, sys.argv[1:])
assert hashlib.sha256(src.read_bytes()).hexdigest() == "bb384ada2062a38b813dda5fea8ae971d1768e5450d78e04fc85202c964f9dfe"
entry = "unsafe def main (args : List String)"
s = src.read_text()
assert s.count(entry) == 1
out.write_text(s.replace(entry, "unsafe def goldenMain (args : List String)"))
PY
cat >>"$work/lakefile.toml" <<'TOML'

[[lean_lib]]
name = "GoldRef"

[[lean_exe]]
name = "leck-fixture-policy"
root = "GoldPolicy"
supportInterpreter = true
TOML
cd "$work"
lake build leck-fixture-policy
install -m 0755 .lake/build/bin/leck-fixture-policy "$dest"
