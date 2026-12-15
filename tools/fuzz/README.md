# `tools/fuzz` — Structured Differential Fuzzer for `leck-kernel`

Standalone, opt-in differential fuzzer comparing `leck-kernel` against:
1. **Self-differential modes (Layer 1)**: `compute=on` vs `compute=off` (ordinary conversion fallback), low-threshold high-frequency GC, large-heap GC / deferred-projection paths, and multi-threaded `-j N` execution.
2. **Lean 4.36.0's official kernel (Layers 1 & 2)**: a persistent `leck-fuzz-oracle` process wrapping `LeanExport.parseStream` and `Kernel.Environment.replay` (matching `leanchecker --from-export`), with a fresh `mkEmptyEnvironment` per case, per-case wall-clock timeout, and automatic respawn on timeout or crash.

This crate is intentionally excluded from the root workspace, default `cargo test`, and release archives (`scripts/dist.py`). All build and run artifacts under `tools/fuzz/{target,out,oracle/.lake}` are git-ignored.

## Build

1. Build the persistent official Lean 4.36.0 oracle:

```sh
cd tools/fuzz/oracle
lake build
```

2. Build the Rust fuzzer (add `--features malachite` to fuzz the Malachite backend):

```sh
cargo build --release --manifest-path tools/fuzz/Cargo.toml
```

3. (Optional) Extract a compact Lean 4.36.0 prelude for Layer 1 (`Nat.*` primitives, `List.length`/`List.get*`, `ite`/`dite`, `String`):

```sh
leanexport Init > /tmp/init.ndjson
tools/fuzz/target/release/leck-fuzz extract-prelude \
  --from /tmp/init.ndjson --out tools/fuzz/out/prelude.ndjson
```

## Run

Run both Layer 1 (`compute.rs`/GC/arithmetic generator) and Layer 2 (seed-based semantic mutator):

```sh
tools/fuzz/target/release/leck-fuzz run \
  --layer both \
  --cases 5000 \
  --seed 0x1ecdf022 \
  --oracle tools/fuzz/oracle/.lake/build/bin/leck-fuzz-oracle \
  --prelude tools/fuzz/out/prelude.ndjson \
  --out tools/fuzz/out/run1 \
  --timeout-ms 5000 \
  --gc-threshold 32 \
  --jobs 4
```

Run Layer 1 in-process self-differential only (no Lean oracle required):

```sh
tools/fuzz/target/release/leck-fuzz run \
  --layer 1 --cases 2000 --out tools/fuzz/out/self-diff
```

## Severity buckets & shrinking

Findings are saved under `--out`:
- `P0_false_accept/`: Official kernel rejected while `leck-kernel` accepted (after second-pass `CASE_NORM` level-normalization verification to filter out Lean 4.36.0's `LeanExport.Parse` missing `imax` normalization), or `compute=on` accepted while `compute=off` / GC rejected (explicit 3-state matching so `compute=off` returning `Unsupported` is counted separately rather than misclassified as P0). P0 findings are **always declaration-shrunk first** and deduplicated strictly by the SHA-256 of their canonical `minimal.ndjson` so distinct soundness bugs are never collapsed by generic error lines.
- `P1_false_reject/`: Official kernel accepted while `leck-kernel` rejected or returned `Unsupported` (excluding intentional `kernel/src/prelude.rs` primitive-pin rejections), or `compute=on` rejected/declined while `compute=off` accepted. Automatically declaration-shrunk to `minimal.ndjson`.
- `P2_crash_timeout/`: Panic, crash, abort, timeout, GC `Unsupported` divergence, or `-j 1` vs `-j N` parallel nondeterminism (checked on both Layer 1 and Layer 2).

Each finding directory contains `original.ndjson`, `minimal.ndjson` (for P0/P1), and `report.json`.
