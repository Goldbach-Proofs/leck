# Leck

Leck is an incremental proof checker for Lean 4. It replays proofs in the Lean kernel, checks independent work in parallel, and shares verified dependencies across runs.

Leck targets Lean 4.36.0. The Rust library and CLI use a native worker built against that exact kernel. [Pinned toolchain](lean-toolchain)

## Motivation

Leck grew out of our work on the Goldbach proof platform, where the volume of proof checks was the largest source of load on our CI servers. Many submissions imported the same modules. With only a compilation cache, each job still replayed the same proofs in the kernel. One cold replay of 803 modules took about 25 minutes on a single core. [Goldbach verifier measurements](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/67349d60ea6c30fe82b0d548d275b6add5f7aaed/deploy/jenkins/verify_proof.py#L40-L43)

We wanted one job to verify a dependency and other jobs to reuse that result, even in another checkout or on another machine. When all the remaining work was inside one large module, we also wanted idle cores to help check its independent proofs.

The offline compatibility suite compares complete judgments against the original checker, including the cost of checking a fresh submission against previously verified imports. [GRH and mixed-import measurements](https://github.com/Goldbach-Proofs/leck/blob/v0.2.0/tests/compat/goldbach/README.md#v020-results)

## Quick start

The Linux x86-64 release archive targets glibc 2.39 or later (Ubuntu 24.04). Install `bin/leck` and `bin/leck-worker` next to each other on your path and select Lean 4.36.0 in the project. [Downloads and SHA-256 checksum](https://github.com/Goldbach-Proofs/leck/releases/tag/v0.2.0)

To build the current source on Linux, install Rust 1.89 or later and Elan. The installer takes an optional installation prefix.

```sh
git clone https://github.com/Goldbach-Proofs/leck.git
cd leck
./scripts/install.sh "$HOME/.local"
export PATH="$HOME/.local/bin:$PATH"
cd tests/fixtures/diamond
leck verify +Diamond.Main
leck verify +Diamond.Main --no-build --json
```

The example verifies four modules. An empty store yields four replays on the first run and four cache hits on the second.

## Usage

Run `leck --help` to list the available subcommands. In scripts that relied on v0.2.0's implicit verification, insert `verify` before the target or options.

### `leck verify`

Run `leck verify` in a Lake project to check every module declared by the root package. A module name or source path selects that module and its transitive imports.

```sh
leck verify                                      # Build and check the whole project
leck verify +Diamond.Main                        # Check a module and its imports
leck verify +Diamond.Main --threads-per-module 4 # Use up to four kernel threads per module
leck verify --jobs 4 --artifact-dir ./shared     # Check up to four modules at once using this store
leck verify Diamond/Main.lean --no-build         # Use existing, up-to-date build artifacts
leck verify +Diamond.Main -o Main.leck           # Export the target's verification record
```

Leck asks Lake to build missing or stale artifacts. With `--no-build`, Lake checks whether the existing build is current. Use `--fresh` to replay the selected target with its verified dependencies. Use `--json` for per-module judgments, replay counts and timings.

<a id="check-a-theorem-against-a-goal"></a>

### `leck inspect`

`leck inspect` verifies the module and reports the checked type and transitive axioms of the named theorem. Create a small library with the pinned toolchain to try it.

```sh
lake +leanprover/lean4:v4.36.0 new submission lib
cd submission
```

Save this as `Submission.lean`.

```lean
theorem Submission.answer : 1 + 1 = 2 := rfl
```

```sh
leck inspect +Submission --theorem Submission.answer
```

### `leck match`

Use `--expect` to give the kernel a UTF-8 file containing one Lean proposition. Try two goals against the same theorem.

```sh
printf 'Nat.succ 1 = 2\n' > target.txt
leck match +Submission --theorem Submission.answer --expect target.txt --json
printf 'False\n' > target.txt
leck match +Submission --theorem Submission.answer --expect target.txt
```

The first match returns `matched`, `matches_goal: true` and `axioms: []`. The second returns `goal_mismatch` and exits with status 1. Each platform can apply its own allowlist to the reported axioms. [Theorems and goals](docs/theorems-and-goals.md)

### Batch judging with the experimental Rust example

The `judge` Cargo example checks several submissions against one goal in a single session. From the root of an `experiment/resident-imports` checkout, give it a prepared manifest for the shared dependencies (`library.json`), the artifact store, the expected proposition and a manifest/theorem pair for each submission.

```sh
lake build leck-worker
LECK_WORKER="$PWD/.lake/build/bin/leck-worker" cargo run --release --example judge -- \
  --pin-imports library.json ./store expected.txt \
  first.json First.answer second.json Second.answer
```

`--pin-imports` snapshots the verified dependencies once. Use `--warm-imports` to also load them into the first worker during setup. `--max-requests N` sets how many submissions a worker handles before replacement. [Prepared manifests and session API](docs/pinned-imports.md)

## How verification works

![Algebra and Bounds reuse Shared and run in parallel. Once their checks finish, four threads can replay independent declaration groups inside Main.](docs/architecture.svg)

**Incremental replay.** Leck reads the `.olean` files built by Lake. In the example, `Algebra` and `Bounds` reuse the same verification record for `Shared`. If the compiled contents of `Algebra` change, Leck rechecks `Algebra` and `Main`. The records for `Shared` and `Bounds` still match.

**Parallel replay.** Once the imports of `Main` have been verified, four threads can check four independent groups of declarations inside `Main` itself. Groups with dependencies run in order. Leck writes `Main.leck` after all groups pass and their results have been combined.

| Option | What it limits |
| --- | --- |
| `--jobs N` (`-j`) | Modules being checked at the same time |
| `--threads-per-module N` (`-t`) | Kernel verification threads inside each active module |

**Shared artifacts.** Point `--artifact-dir` at a shared directory, or copy its records and referenced objects to another machine. A record can be reused when its inputs and verification environment match and its writer is trusted. Moving the checkout or changing either parallelism setting preserves reuse.

## Guides

- Inspect a theorem, freeze a proposition and interpret a mismatch. [Theorems and goals](docs/theorems-and-goals.md)
- Follow a four-module project through cold replay, a warm run and a dependency change. [Artifact cache and sharing](docs/artifact-cache.md)
- Reproduce the one- and four-thread benchmark and inspect the kernel task intervals. [Parallel replay](docs/parallel-replay.md)
- Supply prepared inputs and check a host-defined goal in the verified environment. [Embedding Leck](docs/integration.md)

Run `./scripts/test.sh` to execute the same regression suite as GitHub Actions.
