#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$root"
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo clippy --locked --workspace --all-targets --all-features -- -D warnings
cargo test --locked --workspace
cargo test --locked -p leck-kernel --features worker,malachite
cargo build --locked --bins --example judge
lake build leck-worker Leck:shared
lake env lean tests/Audit.lean
lake env python3 tests/mixed-goal/run.py
sh scripts/test-nat-export.sh
export LECK_BIN="$root/target/debug/leck" LECK_WORKER="$root/.lake/build/bin/leck-worker"
cargo test --locked --test session -- --ignored
python3 tests/integration.py
python3 tests/theorems.py
python3 tests/goal.py
python3 tests/public_api.py
python3 tests/concurrency.py
python3 scripts/benchmark.py --binary "$LECK_BIN" --runs 1 --depth 8 --require-overlap
# Exercise the installed pair before building a portable archive in the same checkout.
(
    prefix=$(mktemp -d)
    trap 'rm -rf -- "$prefix"' EXIT
    unset LECK_WORKER
    ./scripts/install.sh "$prefix"
    "$prefix/bin/leck-kernel" -j 2 kernel/src/input/fixtures/pair-eta.ndjson
    cd examples/specification
    LECK_KERNEL=independent "$prefix/bin/leck" match +Lab.Proof --theorem Lab.answer \
        --expect expected.txt --context +Lab.Spec --artifact-dir "$prefix/store"
)
sh "$root/scripts/test-dist.sh"
