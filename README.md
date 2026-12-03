# Leck

Leck is an incremental proof checker for Lean 4. It replays proofs in the Lean kernel, checks independent work in parallel, and shares verified dependencies across runs.

Leck v0.2.0 targets Lean 4.36.0. The Rust library and CLI use a native worker built against that exact kernel. [Pinned toolchain](lean-toolchain)

## Motivation

Leck grew out of our work on the Goldbach proof platform, where the volume of proof checks was the largest source of load on our CI servers. Many submissions imported the same modules. With only a compilation cache, each job still replayed the same proofs in the kernel. One cold replay of 803 modules took about 25 minutes on a single core. [Goldbach verifier measurements](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/67349d60ea6c30fe82b0d548d275b6add5f7aaed/deploy/jenkins/verify_proof.py#L40-L43)

We wanted one job to verify a dependency and other jobs to reuse that result, even in another checkout or on another machine. When all the remaining work was inside one large module, we also wanted idle cores to help check its independent proofs.

The offline compatibility suite compares complete judgments against the original checker, including the cost of checking a fresh submission against previously verified imports. [GRH and mixed-import measurements](https://github.com/Goldbach-Proofs/leck/blob/v0.2.0/tests/compat/goldbach/README.md#v020-results)

## Quick start

The Linux x86-64 release archive targets glibc 2.39 or later (Ubuntu 24.04). Install `bin/leck` and `bin/leck-worker` next to each other on your path and select Lean 4.36.0 in the project. [Downloads and SHA-256 checksum](https://github.com/Goldbach-Proofs/leck/releases/tag/v0.2.0)

To build from source on Linux, install Rust 1.89 or later and Elan. The installer takes an optional installation prefix.

```sh
git clone --branch v0.2.0 https://github.com/Goldbach-Proofs/leck.git
cd leck
./scripts/install.sh "$HOME/.local"
export PATH="$HOME/.local/bin:$PATH"
cd tests/fixtures/diamond
leck +Diamond.Main
leck +Diamond.Main --no-build --json
```

The example verifies four modules. An empty store yields four replays on the first run and four cache hits on the second.

## Usage

Run Leck from a Lake project. With no target, it checks all modules declared by the root package. A module name or source path selects that module and its transitive imports.

```sh
leck                                    # Build and check the whole project
leck +Foo.Bar                           # Check a module and its imports
leck +Main --threads-per-module 4       # Use up to four threads inside Main
leck --jobs 4 --artifact-dir /mnt/leck  # Check up to four modules using a shared store
leck Foo/Bar.lean --no-build            # Use existing build artifacts
leck +Main -o Main.leck                 # Write a verification record for Main
```

Leck asks Lake to build missing or stale artifacts. With `--no-build`, Lake checks whether the existing build is current. Use `--fresh` to replay the selected target with its verified dependencies. Use `--json` for per-module judgments, replay counts and timings.

### Check a theorem against a goal

Create a small library with the pinned toolchain.

```sh
lake +leanprover/lean4:v4.36.0 new submission lib
cd submission
```

Save this as `Submission.lean`.

```lean
theorem Submission.answer : 1 + 1 = 2 := rfl
```

```sh
printf 'Nat.succ 1 = 2\n' > target.txt
leck verify +Submission
leck inspect +Submission --theorem Submission.answer
leck match +Submission --theorem Submission.answer --expect target.txt --json
printf 'False\n' > target.txt
leck match +Submission --theorem Submission.answer --expect target.txt
```

The first match returns `matched`, `matches_goal: true` and `axioms: []`. The second returns `goal_mismatch` and exits with status 1. Lean's kernel decides whether the theorem has the expected type. Each platform can apply its own allowlist to the reported axioms. The original `leck +Submission` spelling remains available. [Theorems and goals](docs/theorems-and-goals.md)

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
