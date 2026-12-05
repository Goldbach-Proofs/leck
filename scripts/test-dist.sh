#!/bin/sh
# Build and exercise an archive, or validate existing assets from a matching source checkout.
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
case $# in
  0) assets="$scratch/assets"; python3 "$root/scripts/dist.py" "$assets" ;;
  1) assets=$(realpath "$1") ;;
  *) echo "usage: $0 [asset-directory]" >&2; exit 2 ;;
esac
version=$(python3 -c 'import sys,tomllib; print(tomllib.load(open(sys.argv[1], "rb"))["package"]["version"])' "$root/Cargo.toml")
stem="leck-v$version-x86_64-unknown-linux-gnu"
(cd "$assets" && sha256sum -c "$stem.tar.gz.sha256")
tar xzf "$assets/$stem.tar.gz" -C "$scratch"
package="$scratch/$stem"
export PATH="$package/bin:$PATH" XDG_CACHE_HOME="$scratch/cache"
unset LECK_WORKER
test "$(leck --version)" = "leck $version"
cd "$package/examples/specification"
test "$(leck-worker version)" = "$(lean --githash)"
leck match +Lab.Proof --theorem Lab.answer --expect expected.txt --context +Lab.Spec \
  --goal-max-heartbeats 300000 --artifact-dir "$scratch/store" --json > "$scratch/match.json"
printf '0 = 1\n' > "$scratch/other.txt"
if leck match +Lab.Proof --theorem Lab.refutes --expect "$scratch/other.txt" --artifact-dir "$scratch/store" --json > "$scratch/mismatch.json"; then
  echo "expected a goal mismatch" >&2; exit 1
else
  test "$?" -eq 1
fi
python3 prepare.py
leck verify --prepared proof.json --artifact-dir "$scratch/store" --json > "$scratch/reuse.json"
python3 - "$scratch" <<'PY'
import json, sys
from pathlib import Path
root = Path(sys.argv[1])
matched, refused, reused = (json.loads((root / file).read_bytes())
                            for file in ("match.json", "mismatch.json", "reuse.json"))
assert matched["schema_version"] == 2 and matched["matches_goal"] and matched["code"] == "matched"
assert matched["goal_source"]["context"]["module"] == "Lab.Spec"
assert matched["goal_source"]["limits"] == {"maxHeartbeats": 300000}
assert refused["code"] == "goal_mismatch" and refused["module_outcome"] == "verified"
assert refused["matches_goal"] is False
assert reused["outcome"] == "verified" and all(m["state"] == "reused" for m in reused["modules"])
print("Packaged binaries, documented filenames, scoped match, refusal and cache reuse passed.")
PY
