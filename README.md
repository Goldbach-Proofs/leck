# Leck

Leck is an incremental proof checker for Lean 4. It replays compiled declarations in the Lean kernel, audits the axioms of a named theorem and checks whether that theorem proves a proposition you supply. Independent modules and independent work within a single module can run in parallel.

## Why Leck exists

On the Goldbach proof platform, kernel verification was the largest source of CI load. Hundreds of submissions could share a library of 803 modules. Lake already had their compiled files, yet replaying the same dependencies in the kernel could take about 25 minutes on one core. We wanted a result that another job, checkout or machine could reuse, and a way to use more than one core when the remaining work was concentrated in a single module. [Original verifier](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/67349d60ea6c30fe82b0d548d275b6add5f7aaed/deploy/jenkins/verify_proof.py#L40-L43) · [Measured workloads and baseline](https://github.com/Goldbach-Proofs/leck/blob/v0.3.0/tests/compat/goldbach/resident-results.md)

## Install

The v0.3.2 archive contains the Rust CLI and its matching native Lean worker for Linux x86-64 with glibc 2.39 or newer. The filename uses Rust's target name `x86_64-unknown-linux-gnu`. Select Lean **4.36.0** in your project and put both executables in the same directory on your path. Run these commands in the directory containing the two downloaded assets.

```sh
archive=leck-v0.3.2-x86_64-unknown-linux-gnu.tar.gz
sha256sum -c "$archive.sha256"
tar -xzf "$archive"
install -d "$HOME/.local/bin"
install -m 755 "${archive%.tar.gz}"/bin/{leck,leck-worker} "$HOME/.local/bin/"
export PATH="$HOME/.local/bin:$PATH"
leck --version
```

The installation snippet uses Bash. To build from source on Linux, install Rust 1.89+ and Elan, check out the release, then run `./scripts/install.sh "$HOME/.local"`. [Release downloads](https://github.com/Goldbach-Proofs/leck/releases/tag/v0.3.2) · [Pinned Lean toolchain](lean-toolchain)

## Usage

Choose an explicit command.

| Command | What it checks | Input |
| --- | --- | --- |
| `leck verify` | The compiled declarations in the requested import graph | Whole Lake project, one module or source path, or a prepared manifest |
| `leck inspect` | The checked type and transitive axioms of a theorem | One owning module and a fully qualified theorem name |
| `leck match` | Whether the theorem proves exactly the supplied proposition, up to Lean's definitional equality | Same as `inspect`, plus a UTF-8 file containing one term |

### Check a project or module

```sh
cd tests/fixtures/diamond
leck verify
leck verify +Diamond.Main --jobs 2 --threads-per-module 4
leck verify Diamond/Main.lean --no-build --json
leck verify +Diamond.Main -o Main.leck
```

Lake builds missing or stale compiled files. `--no-build` asks Lake to require an up-to-date build. `--fresh` requests new kernel replay of each selected target. Imports can still reuse verified records. Point `--artifact-dir DIR` at a store whose writers you trust. [Artifact identity and sharing](docs/artifact-cache.md) · [Scheduling and thread limits](docs/parallel-replay.md)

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

The example reports setup once and a verdict for each request. Exit status is 0 for success, 1 for a completed refusal and 2 for incomplete work. In a batch, the highest status wins. [Batch input and output](docs/batch.md) · [Rust and Lean integration](docs/integration.md)

## How replay works

![Algebra and Bounds share a verified dependency and run in parallel. Four threads can then check independent declaration groups inside Main.](docs/architecture.svg)

The Rust driver resolves Lake's import graph or accepts a controller's digest-bound compiled inputs. A native worker replays declarations with the pinned Lean kernel. Successful module records name their inputs, verified dependencies and content-addressed objects. When an input changes, its dependants acquire new keys. A resident session can also keep a checked import graph in memory across submissions. [Pinned imports and worker rotation](docs/pinned-imports.md)

## Compatibility and development

Upgrading from v0.2.0 requires explicit subcommands and a matching worker for theorem queries. Existing compatible module records can be reused. The migration guide covers goals, Rust callers, custom policies and report consumers. Run `./scripts/test.sh` for the full GitHub Actions suite. Run `bash scripts/test-dist.sh` for just the downloadable archive and its bundled examples. The heavyweight platform comparisons have a separate offline harness. [v0.3.0 migration](docs/migration-v0.3.md) · [16 offline reference judgments](https://github.com/Goldbach-Proofs/leck/blob/v0.3.1/tests/compat/goldbach/README.md#v031-results)
