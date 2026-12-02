# Leck

Leck is an incremental proof checker for Lean 4. It replays proofs in the Lean kernel, checks independent work in parallel, and shares verified dependencies across runs.

Leck is in the design stage and targets [Lean 4.36.0](lean-toolchain). The examples below describe the proposed CLI.

## Motivation

Leck grew out of our work on the Goldbach proof platform, where the volume of proof checks was the largest source of load on our CI servers. Many submissions imported the same modules. With only a compilation cache, each job still replayed the same proofs in the kernel. One cold replay of 803 modules took about 25 minutes on a single core. [Goldbach verifier measurements](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/67349d60ea6c30fe82b0d548d275b6add5f7aaed/deploy/jenkins/verify_proof.py#L40-L43)

We wanted one job to verify a dependency and other jobs to reuse that result, even in another checkout or on another machine. When all the remaining work was inside one large module, we also wanted idle cores to help check its independent proofs.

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

Leck asks Lake to build missing or stale artifacts. With `--no-build`, it resolves the existing artifacts and reports any that are missing or out of date.

## How verification works

![Algebra and Bounds reuse Shared and run in parallel. Once their checks finish, four threads can replay independent declaration groups inside Main.](docs/architecture.svg)

**Incremental replay.** Leck reads the `.olean` files built by Lake. In the example, `Algebra` and `Bounds` reuse the same verification record for `Shared`. If the compiled contents of `Algebra` change, Leck rechecks `Algebra` and `Main`. The records for `Shared` and `Bounds` still match.

**Parallel replay.** Once the imports of `Main` have been verified, four threads can check four independent groups of declarations inside `Main` itself. Groups with dependencies run in order. Leck writes `Main.leck` after all groups pass and their results have been combined.

| Option | What it limits |
| --- | --- |
| `--jobs N` (`-j`) | Modules being checked at the same time |
| `--threads-per-module N` (`-t`) | Kernel verification threads inside each active module |

**Shared artifacts.** Point `--artifact-dir` at a shared directory, or copy its records and referenced objects to another machine. A record can be reused when its inputs and verification environment match and its writer is trusted. Moving the checkout or changing either parallelism setting preserves reuse.
