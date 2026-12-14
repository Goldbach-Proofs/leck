# Leck

Leck is an incremental verifier for Lean 4 with a CLI and a Rust SDK. Give it a submitted module, a theorem name and an independently supplied proposition. It replays declarations with Lean's kernel, checks that the submitted module owns the theorem and that the theorem proves your proposition, and reports the axioms the proof depends on.

Collaborative mathematics CI can share verified dependencies across jobs. AI prover teams can evaluate candidates or use verdicts in reinforcement learning, and competition judges can check entries against fixed problems. The CLI also handles one-off checks. Each worker must match the project's pinned Lean toolchain.

## Why Leck exists

On the Goldbach proof platform, hundreds of submissions could share a library of 803 modules. Lake had already compiled them. Replaying the same dependencies in the kernel could take about 25 minutes on one core, making verification the largest source of CI load. Leck lets another job, checkout or machine reuse a successful replay. [Original verifier](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/67349d60ea6c30fe82b0d548d275b6add5f7aaed/deploy/jenkins/verify_proof.py#L40-L43)

In a single-core benchmark, a resident session judged ten distinct, precompiled proofs using those 803 previously verified imports and a frozen goal. Across three batches the median was **0.60 s per verdict**, with a median **9.35 s** of setup per batch. [Benchmark, cold-store timings and reproduction](https://github.com/Goldbach-Proofs/leck/blob/v0.3.0/tests/compat/goldbach/resident-results.md)

## Install

Download the archive for your platform (`x86_64-unknown-linux-gnu.tar.gz`, `x86_64-pc-windows-msvc.zip`, or `aarch64-apple-darwin.tar.gz`) together with its `.sha256` file into an empty directory. Each archive contains the CLI and matching native worker. Select Lean **4.36.0** in your project via Elan, then unpack and add `bin/` to `PATH`. [Release downloads](https://github.com/Goldbach-Proofs/leck/releases/latest) · [Pinned Lean toolchain](lean-toolchain)

Linux / macOS (Bash):

```sh
sha256sum -c leck-v*.tar.gz.sha256
tar -xzf leck-v*.tar.gz
install -d "$HOME/.local/bin"
install -m 755 ./leck-v*/bin/{leck,leck-worker} "$HOME/.local/bin/"
export PATH="$HOME/.local/bin:$PATH"
leck --version
```

Windows (PowerShell):

```powershell
Expand-Archive -Path .\leck-v*-x86_64-pc-windows-msvc.zip -DestinationPath .\leck
$env:PATH = "$((Resolve-Path .\leck\leck-v*\bin).Path);$env:PATH"
leck --version
```

To build from source on Linux, install Rust 1.89+ and Elan, check out the release, then run `./scripts/install.sh "$HOME/.local"`. Cross-platform release archives are built and verified automatically by `.github/workflows/release.yml` via `python3 scripts/dist.py` and `python3 scripts/test-dist.py`.

Official CLI packages include Malachite (LGPL-3.0-only) for large integers in the experimental Rust kernel, plus the licenses and offline rebuild sources. Ordinary Cargo builds use Dashu. Choose `cargo build --release --locked --features malachite` to match the packaged arithmetic backend. [Components and relinking](docs/redistribution.md)

## Usage

| Command | Operation | Input |
| --- | --- | --- |
| `leck verify` | The compiled declarations in the requested import graph | Whole Lake project, one module or source path, or a prepared manifest |
| `leck goal` | Elaborate, kernel-check (`Prop`), and freeze one proposition; `warm` builds a cross-process Mathlib snapshot | UTF-8 file with optional Lean `import` header + one proposition, or `warm` |
| `leck inspect` | The checked type and transitive axioms of a theorem | One owning module and a fully qualified theorem name |
| `leck match` | Whether the theorem proves exactly the supplied proposition, up to Lean's definitional equality | Same as `inspect`, plus `--expect FILE` or a frozen `--goal-id ID` |
| `leck imports publish` | Verify shared imports and publish a snapshot that workers can mount read-only | Prepared dependency manifest and output directory |
| `leck imports validate` | Check a transferred snapshot and its files against a trusted digest | Snapshot directory and expected SHA-256 |

### Check a project or module

```sh
cd tests/fixtures/diamond
leck verify
leck verify +Diamond.Main --jobs 2 --threads-per-module 4
leck verify Diamond/Main.lean --no-build --json
leck verify +Diamond.Main -o Main.leck
```

`--jobs` runs independent modules in parallel. `--threads-per-module` replays independent declaration groups within one module. Lake builds missing or stale compiled files. `--no-build` asks Lake to require an up-to-date build. `--fresh` requests new kernel replay of each selected target. Imports can still reuse verified records. Point `--artifact-dir DIR` at a store whose writers you trust. [Artifact identity and sharing](docs/artifact-cache.md) · [Scheduling and thread limits](docs/parallel-replay.md)

### Check and freeze a standalone proposition

Write a UTF-8 file with optional Lean `import` lines and one proposition (no `theorem` header or proof):

```lean
-- statement.lean
import Mathlib

∀ n : ℕ, n + 0 = n
```

```sh
# Standalone check (omitted imports default to Lean's implicit Init)
leck goal statement.lean --artifact-dir "$STORE" --json

# Pre-warm a cross-process Mathlib snapshot once per host/toolchain (read-only for future jobs)
leck goal warm --artifact-dir "$STORE" --json

# Match a submitted proof directly against the issued frozen goal ID
leck match +Lab.Proof --theorem Lab.answer --goal-id "$GOAL_ID" --artifact-dir "$STORE" --json
```

`leck goal` handles `False`, polymorphic `let`, `match`, `let rec`, and multi-line commented import headers, while rejecting non-`Prop` terms (`1 + 1`, `Nat`) and type errors with exit code `1` and original file/line/column diagnostics. Missing imports or resource limits exit `2`. Use `./warm` for a file literally named `warm`. [Full `leck goal` reference](docs/goal.md) · [CI zero-Lake integration](docs/integration.md#checking-standalone-statements-in-ci)

### Check one theorem against an independent specification

Run the included two-module example from the repository root.

```sh
cd examples/specification
leck inspect +Lab.Proof --theorem Lab.answer --json
cat expected.txt
# Lab.IsZero ⟨0⟩
leck match +Lab.Proof --theorem Lab.answer --expect expected.txt --context +Lab.Spec --json
```

`Lab.Spec` defines the reading and its predicate. `Lab.Proof` imports it and proves `Lab.answer`. Leck checks the imported specification, elaborates the file in its public scope and asks the kernel to use the selected theorem as a witness. A successful report contains `"module_outcome":"verified"`, `"matches_goal":true` and `"code":"matched"`. For a proposition expressible in the default `Init` scope, omit `--context`. A theorem of `¬ P` matches a file containing `¬ P`. A file containing `P` yields `goal_mismatch`. [Working example](examples/specification) · [Goal scope and report fields](docs/theorems-and-goals.md)

### Process several requests

A Rust service can open a `Session` before it has any target, issue goals, pin shared imports and handle independent requests. The runnable `judge` example takes JSON Lines. Each row selects its own operation, target and optional goal. Run it from the repository root.

```sh
cargo build --release --example judge
lake build leck-worker
export LECK_WORKER="$PWD/.lake/build/bin/leck-worker"
judge="$PWD/target/release/examples/judge"
cd examples/specification
lake build +Lab.Proof:olean
python3 prepare.py
"$judge" --pin-imports library.json ./store --requests requests.jsonl
```

The example reports setup once and a verdict for each request. Exit status is 0 for success, 1 for a completed refusal and 2 for incomplete work. In a batch, the highest status wins. [Batch input and output](docs/batch.md)

### Embed a proof judge

- **Share verified imports.** Processes can open the same immutable snapshot with `Session::open_readonly_imports`, including compiled modules and kernel certificates. [Publishing and validating snapshots](docs/pinned-imports.md#publish-imports-for-multiple-processes)
- **Issue new goals in a resident worker.** `Session::reuse_goal_environment` loads the trusted foundation's syntax extensions once per worker and starts each goal with fresh elaboration state. [Goal environment lifetime](docs/theorems-and-goals.md#issue-several-goals-under-one-foundation)
- **Check a refutation.** Given a frozen goal `P`, `theorem.check_application(&goal, "Not")` checks the submitted theorem against `¬ P` directly. [Proposition operators](docs/theorems-and-goals.md#applying-a-proposition-operator)
- **Apply judging rules in Lean.** A `TheoremInspector` can read premises from a checked theorem. A `GoalPolicy` can enforce an axiom allowlist after a successful kernel match. [Native hooks and Rust integration](docs/integration.md#attach-a-host-policy)

## How replay works

![Algebra and Bounds share a verified dependency and run in parallel. Four threads can then check independent declaration groups inside Main.](docs/architecture.svg)

The Rust driver resolves Lake's import graph or accepts a controller's digest-bound compiled inputs. A native worker replays declarations with the pinned Lean kernel. Successful module records name their inputs, verified dependencies and content-addressed objects. When an input changes, its dependants acquire new keys. A resident session can also keep a checked import graph in memory across submissions. [Pinned imports and worker rotation](docs/pinned-imports.md)

An [experimental Rust kernel](docs/independent-kernel.md) can replay the same declarations or check a Lean export directly. It has a separate cache identity. The official Lean kernel remains the default.

## Compatibility and development

Upgrading from v0.2.0 requires explicit subcommands and a matching worker for theorem queries. Existing compatible module records can be reused. The migration guide covers goals, Rust callers, custom policies and report consumers. Run `./scripts/test.sh` for the full GitHub Actions suite. Run `bash scripts/test-dist.sh` for just the downloadable archive and its bundled examples. The heavyweight platform comparisons have a separate offline harness. [v0.3.0 migration](docs/migration-v0.3.md) · [16 offline reference judgments](https://github.com/Goldbach-Proofs/leck/blob/v0.3.1/tests/compat/goldbach/README.md#v031-results)
