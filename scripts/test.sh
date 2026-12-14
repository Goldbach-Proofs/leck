#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$root"
cargo fmt --all -- --check
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked
cargo fmt --manifest-path kernel/Cargo.toml -- --check
cargo clippy --locked --manifest-path kernel/Cargo.toml --all-targets --all-features -- -D warnings
cargo test --locked --manifest-path kernel/Cargo.toml --features worker
cargo test --locked --manifest-path kernel/Cargo.toml --features worker,malachite
cargo build --locked --bins --example judge
lake build leck-worker Leck:shared
sh scripts/test-nat-export.sh
export LECK_BIN="$root/target/debug/leck" LECK_WORKER="$root/.lake/build/bin/leck-worker"
cargo test --locked --test session -- --ignored
python3 tests/integration.py
python3 tests/theorems.py
python3 tests/goal.py
python3 tests/public_api.py
python3 tests/concurrency.py
python3 scripts/benchmark.py --binary "$LECK_BIN" --runs 1 --depth 8 --require-overlap
python3 "$root/scripts/test-dist.py"
