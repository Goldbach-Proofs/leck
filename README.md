# Leck

Leck is an incremental verifier for Lean 4 with a CLI and a Rust SDK. Give it a submitted module, a theorem name and an independently supplied proposition. It replays declarations, checks that the submitted module owns the theorem and that the theorem proves your proposition, and reports the axioms the proof depends on.

**[`leck-kernel`](docs/independent-kernel.md) is an independent Lean 4 kernel written in Rust.** It checks Lean exports on its own and can also replay compiled modules behind the same Leck CLI and SDK. Project verification uses Lean's official kernel by default. The Rust backend is experimental.

Collaborative mathematics CI can share verified dependencies across jobs. AI prover teams can evaluate candidates or use verdicts in reinforcement learning, and competition judges can check entries against fixed problems. The CLI also handles one-off checks. Each worker must match the project's pinned Lean toolchain.

## Why Leck exists

Leck grew out of our work on the [Goldbach proof platform](https://github.com/CGandGameEngineLearner/goldbach-proofs). Hundreds of submissions could share the same 803 modules through a single `import Main`. Lake had already compiled them. Replaying the same dependencies in the kernel could take about 25 minutes and 9 GiB on one core, making verification the largest source of CI load. Leck lets another job, checkout or machine reuse a successful replay. [Original verifier](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/67349d60ea6c30fe82b0d548d275b6add5f7aaed/deploy/jenkins/verify_proof.py#L40-L43)

In an early single-core benchmark, a resident session judged ten distinct, precompiled proofs using those 803 previously verified imports and a frozen goal. Across three batches the median was **0.60 s per verdict**, with a median **9.35 s** of setup per batch. [Benchmark, cold-store timings and reproduction](https://github.com/Goldbach-Proofs/leck/blob/v0.3.0/tests/compat/goldbach/resident-results.md)

Even with every import cached, a single new declaration could take minutes to check. For example, a short proof using `decide +kernel` can require millions of reductions over lists and natural numbers. Some computations exhausted the worker's memory before they finished. We built `leck-kernel` to make that first check faster and use less memory.

## Rust kernel

`leck-kernel` infers types, checks inductive declarations and verifies definitional equality. Parallel workers share an immutable representation of the input. Each worker can reclaim intermediate values during long reductions. A specialized evaluator handles common computations over natural numbers, Booleans and lists. [Kernel design](docs/independent-kernel.md#how-the-rust-kernel-checks-an-export) · [Rust API](docs/independent-kernel.md#rust-api)

We replayed the same precompiled Goldbach modules with each kernel, starting from an empty store each time. Both kernels verified all four workloads with `leck verify --jobs 1 --threads-per-module 4`.

| [Goldbach workload](docs/benchmarks.md#project-replay) | Lean time | Rust time | Lean peak PSS | Rust peak PSS |
| --- | ---: | ---: | ---: | ---: |
| Cell 0 | 175.66 s | 6.85 s | 28.92 GiB | 2.29 GiB |
| Cells 308–309 | 252.87 s | 7.82 s | 11.90 GiB | 1.91 GiB |
| Rows 2 | 56.28 s | 19.41 s | 21.59 GiB | 3.15 GiB |
| 2,791-declaration module | 318.35 s | 49.14 s | 22.09 GiB | 3.17 GiB |

We selected proofs with expensive kernel computations. The table shows wall time and peak sampled proportional set size (PSS) across each job's processes. [Inputs, measurement method and limitations](docs/benchmarks.md#measurement-details)

### Check a Lean export

The [release archive](https://github.com/Goldbach-Proofs/leck/releases/latest) includes a standalone checker and a small export. From the extracted directory, run the example without installing Lean or Lake.

```sh
./bin/leck-kernel -j 4 --stats examples/pair-eta.ndjson
```

You can [create your own export](docs/independent-kernel.md#check-a-lean-export) with Lean 4.36.0. A successful check establishes that the declarations type-check relative to the axioms in the export. To verify that a particular submission solves the assigned problem, use [`leck match`](#check-one-theorem-against-an-independent-specification) with a statement supplied by the judge.

## Install

**For the best performance with the Rust kernel, build Leck on the machine that will run it.** The installer tunes both `leck` and `leck-kernel` for that CPU. Use a [release archive](#release-archives) when one binary must run on different CPUs.

On Linux or macOS, install [rustup](https://rustup.rs/), a C compiler and [Elan](https://github.com/leanprover/elan). Leck requires Rust 1.99 or newer. From the repository root, run the following commands. [Windows source build](docs/install.md#project-verifier-from-source)

```sh
./scripts/install.sh "$HOME/.local"
export PATH="$HOME/.local/bin:$PATH"
leck --version
leck-kernel --version
```

The installer and release archives use [Malachite](docs/redistribution.md) for large integers. Plain Cargo builds use Dashu. To use the Rust kernel for project verification, set `LECK_KERNEL=independent`. [Build options](docs/install.md#build-options)

### Release archives

Starting with v0.5.0, each archive includes `leck`, `leck-worker` and `leck-kernel`. Download the archive for your platform (`x86_64-unknown-linux-gnu.tar.gz`, `x86_64-pc-windows-msvc.zip`, or `aarch64-apple-darwin.tar.gz`) together with its `.sha256` file into an empty directory. For project verification, select Lean **4.36.0** via Elan. The standalone checker can run on its own. [Release downloads](https://github.com/Goldbach-Proofs/leck/releases/latest) · [Pinned Lean toolchain](lean-toolchain)

#### Linux and macOS

```bash
if command -v sha256sum >/dev/null; then
  sha256sum -c leck-v*.tar.gz.sha256
else
  shasum -a 256 -c leck-v*.tar.gz.sha256
fi || exit 1
tar -xzf leck-v*.tar.gz
install -d "$HOME/.local/bin"
install -m 755 ./leck-v*/bin/{leck,leck-worker,leck-kernel} "$HOME/.local/bin/"
export PATH="$HOME/.local/bin:$PATH"
leck --version
leck-kernel --version
```

#### Windows

```powershell
$archive = Get-Item .\leck-v*-x86_64-pc-windows-msvc.zip
$expected = (Get-Content -LiteralPath "$($archive.FullName).sha256" -Raw).Split(' ')[0]
if ((Get-FileHash -LiteralPath $archive.FullName -Algorithm SHA256).Hash -ne $expected) {
    throw "Archive checksum mismatch"
}
Expand-Archive -LiteralPath $archive.FullName -DestinationPath .\leck
$env:PATH = "$((Resolve-Path .\leck\leck-v*\bin).Path);$env:PATH"
leck --version
leck-kernel --version
```

## Usage

| Command | Operation | Input |
| --- | --- | --- |
| `leck verify` | The compiled declarations in the requested import graph | Whole Lake project, one module or source path, or a prepared manifest |
| `leck goal` | Check that a term has type `Prop` and freeze it | UTF-8 file with optional Lean `import` lines and one proposition |
| `leck goal warm` | Prepare a Mathlib environment for use by fresh processes | A project with compiled Mathlib and an artifact directory |
| `leck inspect` | The checked type and transitive axioms of a theorem | One owning module and a fully qualified theorem name |
| `leck match` | Whether the theorem proves exactly the supplied proposition, up to Lean's definitional equality | Same as `inspect`, plus `--expect FILE` or a frozen `--goal-id ID` |
| `leck imports publish` | Verify shared imports and publish a snapshot that workers can mount read-only | Prepared dependency manifest and output directory |
| `leck imports validate` | Check a transferred snapshot and its files against a trusted digest | Snapshot directory and expected SHA-256 |

### Check a project or module

```sh
cd tests/fixtures/diamond
leck verify
LECK_KERNEL=independent leck verify +Diamond.Main --jobs 2 --threads-per-module 4
leck verify Diamond/Main.lean --no-build --json
leck verify +Diamond.Main -o Main.leck
```

Select a replay policy for one invocation with `LECK_KERNEL`. Each policy uses separate verification records. Keeping the same artifact directory lets you switch back without discarding earlier work.

```sh
LECK_KERNEL=independent leck verify +Diamond.Main --fresh
LECK_KERNEL=official leck verify +Diamond.Main --fresh
LECK_KERNEL=hybrid leck verify +Diamond.Main -j4 -t4 --json
```

`--jobs` runs independent modules in parallel. `--threads-per-module` replays independent declaration groups within one module on either kernel. [Hybrid replay](docs/independent-kernel.md#hybrid-replay) starts with Rust. On a checker depth limit, Leck retries just that module once with a single official Lean thread and records which kernel checked each module.

The Rust kernel [shares a 24 GiB soft budget for computed natural numbers](docs/independent-kernel.md#budget-for-computed-naturals) across all replay threads in a process. Set `LECK_KERNEL_BIGINT_MIB=8192` for 8 GiB or `0` to disable eviction. Total process memory can exceed this budget.

If Rust replay reports `checker recursion depth`, see [adjusting replay depth](docs/independent-kernel.md#replay-depth) before raising `LECK_KERNEL_MAX_REC_DEPTH`.

Lake builds missing or stale compiled files. `--no-build` asks Lake to require an up-to-date build. `--fresh` requests new kernel replay of each selected target. Imports can still reuse verified records. Point `--artifact-dir DIR` at a store whose writers you trust. [Artifact identity and sharing](docs/artifact-cache.md) · [Scheduling and thread limits](docs/parallel-replay.md)

### Check and freeze a standalone proposition

Write a UTF-8 file with optional Lean `import` lines and one proposition. Omit the `theorem` header and proof. For example, save this as `statement.lean` in a project with Mathlib installed.

```lean
-- statement.lean
import Mathlib

∀ n : ℕ, n + 0 = n
```

```sh
STORE=$(mktemp -d)
leck goal warm --artifact-dir "$STORE" --json
leck goal statement.lean --artifact-dir "$STORE" --json
```

Warming is optional. A new process can reuse the Mathlib environment even for a proposition it has never seen before. The returned `goal_id` identifies this specific proposition. Without an import header, Leck uses Lean's implicit `Init`.

`leck goal` handles `False`, polymorphic `let`, `match`, `let rec`, and multi-line commented import headers, while rejecting non-`Prop` terms (`1 + 1`, `Nat`) and type errors with exit code `1` and original file/line/column diagnostics. Missing imports or resource limits exit `2`. Use `./warm` for a file literally named `warm`. [Full `leck goal` reference](docs/goal.md) · [CI zero-Lake integration](docs/integration.md#checking-standalone-statements-in-ci)

### Check one theorem against an independent specification

Run the included two-module example from the repository root. The judge supplies `expected.txt` independently of the submission.

```sh
cd examples/specification
leck inspect +Lab.Proof --theorem Lab.answer --json
cat expected.txt
# Lab.IsZero ⟨0⟩
leck match +Lab.Proof --theorem Lab.answer --expect expected.txt --context +Lab.Spec --json
```

`Lab.Spec` defines the reading and its predicate. `Lab.Proof` imports it and proves `Lab.answer`. Leck checks the imported specification, elaborates the file in its public scope and asks the kernel to use the selected theorem as a witness. The same verified module gives different JSON results when the judge changes the expected proposition.

| `expected.txt` | `module_outcome` | `code` | `outcome` |
| --- | --- | --- | --- |
| `Lab.IsZero ⟨0⟩` | `verified` | `matched` | `verified` |
| `Lab.IsZero ⟨1⟩` | `verified` | `goal_mismatch` | `rejected` |

For a proposition expressible in the default `Init` scope, omit `--context`. A theorem of `¬ P` matches a file containing `¬ P`. A file containing `P` yields `goal_mismatch`.

To check several candidates against one frozen problem, issue the goal once. This example continues in `examples/specification` and uses `jq` to read the ID.

```sh
STORE=$(mktemp -d)
printf 'import Lab.Spec\n\nLab.IsZero ⟨0⟩\n' > "$STORE/statement.lean"
GOAL_ID=$(leck goal "$STORE/statement.lean" --artifact-dir "$STORE" --json | jq -er '.goal_id')
leck match +Lab.Proof --theorem Lab.answer --goal-id "$GOAL_ID" --artifact-dir "$STORE" --json
```

[Working example](examples/specification) · [Goal scope and report fields](docs/theorems-and-goals.md)

### Process several requests

A Rust service can open a `Session` before it has any target, issue goals, pin shared imports and handle independent requests. The runnable `judge` example takes JSON Lines. Each row selects its own operation, target and optional goal. Run it from the repository root.

```sh
cargo build --release --locked --example judge
lake build leck-worker
export LECK_WORKER="$PWD/.lake/build/bin/leck-worker"
judge="$PWD/target/release/examples/judge"
cd examples/specification
lake build +Lab.Proof:olean
python3 prepare.py
"$judge" --pin-imports library.json ./store --requests requests.jsonl
```

The example reports setup once and a verdict for each request. Exit status is 0 for success, 1 for a completed refusal and 2 for incomplete work. In a batch, the highest status wins. [Batch input and output](docs/batch.md)

### Share imports across workers

Using the `library.json` created by the previous example, publish the verified library once. Workers can mount the resulting directory read-only. On a receiving machine, validate it against the snapshot ID supplied by the trusted publisher.

```sh
SNAPSHOTS=$(mktemp -d)
snapshot_id=$(leck imports publish --prepared library.json --artifact-dir ./store --output "$SNAPSHOTS" --jobs 4)
leck imports validate "$SNAPSHOTS/$snapshot_id" --expected "$snapshot_id"
```

### Embed a proof judge

- **Select the kernel.** `Session::new_with_kernel(config, Kernel::Independent)` uses Rust for module replay. The SDK defaults to Lean's kernel. [Session API](docs/integration.md)
- **Share verified imports.** Processes can open the same immutable snapshot with `Session::open_readonly_imports`, including compiled modules and kernel certificates. [Publishing and validating snapshots](docs/pinned-imports.md#publish-imports-for-multiple-processes)
- **Issue new goals in a resident worker.** `Session::reuse_goal_environment` loads the trusted foundation's syntax extensions once per worker and starts each goal with fresh elaboration state. [Goal environment lifetime](docs/theorems-and-goals.md#issue-several-goals-under-one-foundation)
- **Check a refutation.** Given a frozen goal `P`, `theorem.check_application(&goal, "Not")` checks the submitted theorem against `¬ P` directly. [Proposition operators](docs/theorems-and-goals.md#applying-a-proposition-operator)
- **Apply judging rules in Lean.** A `TheoremInspector` can read premises from a checked theorem. A `GoalPolicy` can enforce an axiom allowlist after a successful kernel match. [Native hooks and Rust integration](docs/integration.md#attach-a-host-policy)

## How replay works

Leck resolves the import graph through Lake or reads a [prepared manifest](docs/integration.md#own-the-prepared-input). In the diamond example, `Algebra` and `Bounds` both import `Shared`. Once `Shared` is available, two jobs can check those modules concurrently. The diagram shows a larger `Main` with enough independent declaration groups to keep four threads busy.

![Two jobs reuse Shared and check Algebra and Bounds in parallel. Four Rust kernel threads then check declaration groups inside Main.](docs/architecture.svg)

1. **Look up the module.** The verification key covers the kernel, toolchain, trusted foundation, compiled module and its direct imports' keys. Changing `Algebra` changes the keys for `Algebra` and `Main`. The records for `Shared` and `Bounds` remain reusable.
2. **Replay missing work.** The Lean worker restores verified imports and reads the compiled declarations. With `LECK_KERNEL=independent`, Rust alone checks those declarations. Leck publishes a record only after a successful check. A rejection is final in every mode.
3. **Check the requested theorem.** For `match`, Leck checks ownership, audits transitive axioms and asks Lean to use the theorem as a witness for the supplied proposition. A cached module can still yield `goal_mismatch` when the judge changes the problem.

[Replay and kernel selection](docs/independent-kernel.md#check-a-compiled-module) · [Cache keys](docs/artifact-cache.md) · [Pinned imports and worker rotation](docs/pinned-imports.md)

### Incremental replay in practice

We ran the Rust backend on precompiled Goldbach proofs with `--jobs 4 --threads-per-module 1`. Each run started a new process. The first run used an empty store.

| Workload | First run | Repeat | First-run peak PSS |
| --- | ---: | ---: | ---: |
| [Erdős 811](docs/benchmarks.md#a-128-module-submission) · `match` · 128 modules | 145.22 s | 3.47 s | 6.77 GiB |
| [320 submissions](docs/benchmarks.md#a-batch-of-320-submissions) · `verify` · 3,653 modules | 357.80 s | 12.01 s | 15.17 GiB |

On Erdős 811, `--fresh` rechecked the target and reused its 127 imports in **3.57 s**. In the larger batch, all 3,653 records were reusable on the second run. The batch measured module verification. We also ran `match` separately on 19 of the 320 submissions and all 19 matched.
