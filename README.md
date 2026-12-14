# Leck

**[`leck-kernel`](docs/independent-kernel.md) is an independent Lean 4 kernel written in Rust.** It reads Lean exports and checks declarations in parallel without loading Lean or Lake.

The **`leck` CLI and [Rust SDK](docs/integration.md)** reuse verified dependencies, match proofs against independently supplied statements and report their axioms.

| Benchmark | Result |
| --- | --- |
| [Mathlib · 739,167 declarations](https://github.com/Goldbach-Proofs/leck/actions/runs/49367293258) | **52.70 Arena seconds** · **1.58 GiB peak RSS** |
| [Lean Kernel Arena self-test](docs/benchmarks.md#lean-kernel-arena) | **278/278** · 150 positive, 98 negative, 30 with either verdict allowed |
| [Erdős 811 · 128 precompiled modules](docs/benchmarks.md#a-128-module-submission) | **145.22 s** with an empty store · **3.47 s** on repeat |

Arena time uses six billion instructions per second. Project times are wall time.

[Benchmarks](docs/benchmarks.md) · [Arena CI](https://github.com/Goldbach-Proofs/leck/actions/workflows/arena.yml) · [Installation](docs/install.md)

## Check a Lean export

Build with Rust 1.89+ and a C compiler. Lean 4.36.0 provides `leanexport` for generating the example input.

```sh
cargo build --release --locked --manifest-path kernel/Cargo.toml
leanexport Init.Prelude > prelude.ndjson
kernel/target/release/leck-kernel -j 4 --stats prelude.ndjson
```

[How it works](docs/independent-kernel.md#how-the-rust-kernel-checks-an-export) · [Rust API](docs/independent-kernel.md#rust-api)

## Check a submission

In the [example project](examples/specification), `Lab.Proof` proves `Lab.IsZero ⟨0⟩`. The judge supplies `expected.txt`. Run from the repository root with [Elan](https://github.com/leanprover/elan) installed.

```sh
./scripts/install.sh "$HOME/.local"
export PATH="$HOME/.local/bin:$PATH"
cd examples/specification

LECK_KERNEL=independent leck match +Lab.Proof --theorem Lab.answer \
  --expect expected.txt --context +Lab.Spec --json
```

| Expected proposition | Module replay | Verdict |
| --- | --- | --- |
| `Lab.IsZero ⟨0⟩` | `verified` | `matched` |
| `Lab.IsZero ⟨1⟩` | `verified` | `goal_mismatch` |

Project verification defaults to Lean's official kernel. The experimental Rust backend has separate cache keys. Lean still elaborates goals and checks the final witness. The host decides [which axioms to allow](docs/integration.md#attach-a-host-policy).

## Incremental and parallel replay

Leck grew out of the [Goldbach proof platform](https://github.com/CGandGameEngineLearner/goldbach-proofs), where hundreds of submissions shared 803 modules. A judge can reuse verified imports across jobs, checkouts and machines while checking each new proof.

```sh
# From the repository root
cd tests/fixtures/diamond
leck verify +Diamond.Main --jobs 2 --threads-per-module 4 --artifact-dir ./store
```

`--jobs` schedules modules. `--threads-per-module` parallelizes replay within one module. `--fresh` rechecks the target while reusing verified imports.

![Two parallel modules reuse a verified import. Four threads check declarations inside Main.](docs/architecture.svg)

## Usage

| Command | Purpose |
| --- | --- |
| `leck verify` | Check a project, module, source file or [prepared graph](docs/integration.md#own-the-prepared-input). |
| `leck inspect` | Report a theorem's type and transitive axioms. |
| `leck goal` | [Freeze a proposition](docs/goal.md). Use `leck goal warm` to prepare Mathlib. |
| `leck match` | Check a theorem against [`--expect FILE` or `--goal-id ID`](docs/theorems-and-goals.md). |
| `leck imports publish` / `validate` | [Share verified imports](docs/pinned-imports.md) through read-only snapshots. |

[Cache keys](docs/artifact-cache.md) · [Parallelism](docs/parallel-replay.md) · [Batch judging](docs/batch.md) · [Run the Arena suite](docs/independent-kernel.md#lean-kernel-arena)

[Apache-2.0](LICENSE). Cargo uses Dashu by default. Arena CI enables [Malachite](docs/redistribution.md) with `--features malachite`.
