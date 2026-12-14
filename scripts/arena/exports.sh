#!/usr/bin/env bash
# On a cache miss, use Arena's generator at the revision that published the input hashes.
set -euo pipefail
suite=$1
arena=$2
root=$(pwd)
revision=$(python3 scripts/arena/inputs.py --revision)
git init -q "$arena"
git -C "$arena" fetch -q --depth=1 https://github.com/leanprover/lean-kernel-arena.git "$revision"
git -C "$arena" checkout -q --detach FETCH_HEAD
test "$(git -C "$arena" rev-parse HEAD)" = "$revision"

python3 -m venv "$arena/venv"
"$arena/venv/bin/pip" install --disable-pip-version-check \
    'pyyaml==6.0.3' 'jsonschema==4.26.0' 'markdown==3.10' 'jinja2==3.1.6'
if ! command -v elan >/dev/null; then
    curl -fsSL --retry 3 https://raw.githubusercontent.com/leanprover/elan/v4.1.2/elan-init.sh -o "$arena/elan-init.sh"
    sh "$arena/elan-init.sh" -y --default-toolchain none
    export PATH="$HOME/.elan/bin:$PATH"
fi
mapfile -t cases < <(python3 "$root/scripts/arena/inputs.py" --list "$suite")
((${#cases[@]} > 0))
cd "$arena"
# Some upstream hooks use Bash builtins. Python's shell=True picks dash on Ubuntu.
# Change only the launcher in a temporary copy, keeping the test definitions intact.
sed 's/run_cmd(pre_build, cwd=work_dir, shell=True,/run_cmd(["bash", "-c", pre_build], cwd=work_dir,/' \
    lka.py > lka-bash.py
venv/bin/python lka-bash.py build-test "${cases[@]}"
