# Leck

**[`leck-kernel`](docs/independent-kernel.md) is an independent Lean 4 kernel written in Rust.** It reads Lean exports and checks declarations in parallel without loading Lean or Lake.

The **`leck` CLI and [Rust SDK](docs/integration.md)** reuse verified dependencies, match proofs against independently supplied statements and report their axioms.

[Installation](docs/install.md) · [Kernel design](docs/independent-kernel.md#how-the-rust-kernel-checks-an-export) · [Rust API](docs/independent-kernel.md#rust-api) · [Project benchmarks](docs/benchmarks.md#project-replay)

## Check a Lean export

Build with Rust 1.89+ and a C compiler. Lean 4.36.0 provides `leanexport` for generating the example input.

```sh
cargo build --release --locked --manifest-path kernel/Cargo.toml
leanexport Init.Prelude > prelude.ndjson
kernel/target/release/leck-kernel -j 4 --stats prelude.ndjson
```

## Check a submission

In the [example project](examples/specification), `Lab.Proof` proves `Lab.IsZero ⟨0⟩`. The judge supplies the expected proposition in `expected.txt`.

On Linux or macOS, run from the repository root with Rust 1.89+, a C compiler and [Elan](https://github.com/leanprover/elan). See [installation](docs/install.md#project-verifier-from-source) for Windows.

```sh
./scripts/install.sh "$HOME/.local"
export PATH="$HOME/.local/bin:$PATH"
cd examples/specification

LECK_KERNEL=independent leck match +Lab.Proof --theorem Lab.answer \
  --expect expected.txt --context +Lab.Spec --json
```

| `expected.txt` | `module_outcome` | `code` | `outcome` |
| --- | --- | --- | --- |
| `Lab.IsZero ⟨0⟩` | `verified` | `matched` | `verified` |
| `Lab.IsZero ⟨1⟩` | `verified` | `goal_mismatch` | `rejected` |

Project verification defaults to Lean's official kernel. The experimental Rust backend has separate cache keys. Lean still elaborates goals and checks the final witness. The host decides [which axioms to allow](docs/integration.md#attach-a-host-policy).

## Incremental and parallel replay

On the [Goldbach proof platform](https://github.com/CGandGameEngineLearner/goldbach-proofs), one `import Main` brings in 803 modules. Leck lets judges share verified imports across jobs, checkouts and machines.

```sh
# From the repository root
cd tests/fixtures/diamond
leck verify +Diamond.Main --jobs 2 --threads-per-module 4 --artifact-dir ./store
```

`--jobs` schedules modules. `--threads-per-module` parallelizes replay within one module on either kernel. `--fresh` rechecks the target while reusing verified imports.

![Two parallel modules reuse a verified import. Four threads check declarations inside Main.](docs/architecture.svg)

## Project benchmarks

We ran the Rust kernel on precompiled Goldbach proofs with `--jobs 4 --threads-per-module 1`. Each run started a new process. The first run used an empty store.

| Workload | First run | Repeat | First-run peak PSS |
| --- | ---: | ---: | ---: |
| [Erdős 811](docs/benchmarks.md#a-128-module-submission) · `match` · 128 modules | 145.22 s | 3.47 s | 6.77 GiB |
| [320 submissions](docs/benchmarks.md#a-batch-of-320-submissions) · `verify` · 3,653 modules | 357.80 s | 12.01 s | 15.17 GiB |

## Usage

| Command | Purpose |
| --- | --- |
| `leck verify` | Check a project, module, source file or [prepared graph](docs/integration.md#own-the-prepared-input). |
| `leck inspect` | Report a theorem's type and transitive axioms. |
| `leck goal` | [Freeze a proposition](docs/goal.md). Use `leck goal warm` to prepare Mathlib. |
| `leck match` | Check a theorem against [`--expect FILE` or `--goal-id ID`](docs/theorems-and-goals.md). |
| `leck imports publish` / `validate` | [Share verified imports](docs/pinned-imports.md) through read-only snapshots. |

[Cache keys](docs/artifact-cache.md) · [Parallelism](docs/parallel-replay.md) · [Batch judging](docs/batch.md)

[Apache-2.0](LICENSE). Cargo uses Dashu by default. Enable [Malachite](docs/redistribution.md) with `--features malachite`.
