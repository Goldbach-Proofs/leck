# Replay benchmarks

These measurements answer two different questions. How much work does the
Rust kernel do when it receives an entire library? How long does a judge
wait when it receives a new proof, or a second submission with the same
imports?

The local runs used [Leck `5b8368c`](https://github.com/Goldbach-Proofs/leck/commit/5b8368c5b2a080d1c7d49ffabe046979bef579f2),
Lean 4.36.0 and Rust 1.100.1 on an Intel Xeon 6982P-C Linux host
with 16 logical CPUs and 61 GiB of available RAM. Each row is one observation.
The machine also ran compilation jobs. Elapsed time depends on CPU contention.

## Lean Kernel Arena

The [GitHub Actions Mathlib run](https://github.com/Goldbach-Proofs/leck/actions/runs/49367293258)
used the same kernel on an Ubuntu 24.04 runner. It measured 316,188,539,616
instructions, **52.70 Arena seconds**, **32.48 seconds elapsed** and
**1.58 GiB peak RSS**. The same export was used in the full run below.

The [pinned suite](../scripts/arena/tests.tsv) refers to
[Arena `70b7ebef`](https://github.com/leanprover/lean-kernel-arena/tree/70b7ebefec28caa8aa742a028c67b3c5a0c69a74).
The figures below are from a local run of the public tests. No official ranking is claimed.

| Required outcome | Accepted | Rejected | Incomplete or crashed |
| --- | ---: | ---: | ---: |
| Accept | 150 | 0 | 0 |
| Reject | 0 | 98 | 0 |
| Either | 13 | 17 | 0 |

Each export ran in a fresh `leck-kernel -j 4` process, on four logical CPUs
sharing two physical cores. The checker was built in release mode for x86-64-v3
with Malachite and profile-guided optimization trained on Init. It had no
verified imports or persistent result cache. All 278 input digests matched.

| Export | Billion instructions | Arena seconds | Wall seconds | Peak RSS (MiB) |
| --- | ---: | ---: | ---: | ---: |
| Mathlib | 309.83 | 51.64 | 35.60 | 1,608.89 |
| Cslib | 112.92 | 18.82 | 13.22 | 880.75 |
| Navier–Stokes and Euler | 65.56 | 10.93 | 6.79 | 777.20 |
| Cedar | 45.14 | 7.52 | 4.84 | 553.85 |
| Con Leche | 43.79 | 7.30 | 4.58 | 891.13 |
| Std | 28.35 | 4.72 | 3.08 | 496.01 |
| Init | 16.92 | 2.82 | 1.87 | 451.70 |
| Reachability | 11.68 | 1.95 | 0.72 | 329.72 |

`perf stat` counted 309,833,510,886 retired instructions for Mathlib.
[Arena's conversion](https://github.com/leanprover/lean-kernel-arena/blob/70b7ebefec28caa8aa742a028c67b3c5a0c69a74/lka.py#L2703)
divides that count by 6,000,000,000. This includes process startup, parsing,
checking and shutdown. GNU time measured the native process's peak resident
memory. CI labels software counts separately on hosts without hardware counters.

[Reproduce the run](independent-kernel.md#lean-kernel-arena) · [CI workflow](../.github/workflows/arena.yml)

## Project replay

These are public proofs from the [Goldbach project](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08a7e8b7bc5d0811435cce8e354dd29675d79e71/lean).
Both backends received the same precompiled files and the same trusted
[Mathlib foundation](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
We used `leck verify` with one module at a time, four threads per module
and a new, empty store for each run. All eight runs verified every module.

| Target | Modules | Lean wall (s) | Rust wall (s) | Lean peak PSS (GiB) | Rust peak PSS (GiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Cell 0](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08a7e8b7bc5d0811435cce8e354dd29675d79e71/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCertificateCell0.lean) | 3 | 175.66 | 6.85 | 28.92 | 2.29 |
| [Cells 308–309](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08a7e8b7bc5d0811435cce8e354dd29675d79e71/lean/Conjectures/EmberEdisonNumberTheory/LandauRecursiveCertificateCells304Through319/Cells308To309.lean) | 4 | 252.87 | 7.82 | 11.90 | 1.91 |
| [Rows 2](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08a7e8b7bc5d0811435cce8e354dd29675d79e71/lean/Conjectures/Cuts/Taska524b481c147274b52d61807/Rows2.lean) | 3 | 56.28 | 19.41 | 21.59 | 3.15 |
| [2,791-declaration module](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08a7e8b7bc5d0811435cce8e354dd29675d79e71/lean/Conjectures/Cuts/Task1a84cf0e5a18f577266c9f75.lean) | 1 | 318.35 | 49.14 | 22.09 | 3.17 |

We selected cases with expensive kernel computations. Each run checks the
selected module and its non-foundation imports. A module may itself be a
dependency of a much larger submission.

### A 128-module submission

For [Erdős 811](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08a7e8b7bc5d0811435cce8e354dd29675d79e71/lean/Conjectures/Erdos/P811V2.lean), `leck match` checked the theorem
`Conjectures.Erdos.P811V2` against an independent statement, including the
axiom audit. Every run used a new process, four parallel modules and one
thread per module with the Rust kernel.

| Initial state | Modules replayed | Reused | Wall seconds |
| --- | ---: | ---: | ---: |
| Empty store | 128 | 0 | 145.22 |
| Identical input | 0 | 128 | 3.47 |
| Same input with `--fresh` | 1 | 127 | 3.57 |

All three returned `matched` and reported `propext`, `Classical.choice` and
`Quot.sound`. The controller supplied the reference statement from
[the original submission record](https://monitor.goldbach.tech/api/public/v1/jobs/job_0047a1934ebeec857960cca6)
with SHA-256 `422604874fcebbbbc63f0290c4995aa2888cac20834644cf336abc29373cbef5`.

Several proofs use `decide +kernel`. A short
term can cause the kernel to traverse lists many times. In a separate
single-thread replay of [M03](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08a7e8b7bc5d0811435cce8e354dd29675d79e71/lean/Conjectures/Erdos/P811V2/M03.lean), the Rust checker
spent 2.65 seconds replaying local declarations. Disabling just the shortcut
for `List.length` or just the shortcut for `List.get` caused the run to exceed
a 46-second test budget. These reductions apply only when the definitions
match those checked for the standard library. Other definitions use ordinary
reduction.

### A batch of 320 submissions

We ran `leck verify` on 320 [public submissions](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/35ca72c0f150308cb04932cc900af34b5151e051/lean) from 14 December 2026.
The Rust backend checked their combined import graph in one invocation with
`--jobs 4 --threads-per-module 1`. Both runs verified all 320 targets.

| New process | Replayed | Reused | Wall seconds | Peak PSS (GiB) |
| --- | ---: | ---: | ---: | ---: |
| Empty store | 3,653 | 0 | 357.80 | 15.17 |
| Same store | 0 | 3,653 | 12.01 | 2.82 |

We separately ran `leck match` on 19 of the submissions. All 19 matched.
The [largest of these graphs](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/35ca72c0f150308cb04932cc900af34b5151e051/lean/Conjectures/Goldbach/Maynard2025UniformApAndPascadiSmooth5over8.lean)
shows why a fast replay can still leave a long wait. With 941 imports reused,
`match --fresh` took 64.95 seconds. Replaying the target took 21 milliseconds.
The axiom audit took 53.39 seconds. Repeating the query with the audit cached
took 7.01 seconds in total.

### Measurement details

The project runs used a release build with native CPU code generation,
Malachite and [native large-integer export](independent-kernel.md#large-natural-numbers).
The CLI and its Lean worker were identical across backends. Elapsed time
includes loading compiled inputs, replay and writing records. For `match` it
also includes checking the theorem against the goal. It excludes queueing,
source compilation and publication.

For each target, prepare [a manifest](integration.md#own-the-prepared-input)
with the compiled import closure, `Mathlib` as a trusted root and digests of
the compiled files. To compare the two backends, keep the manifest fixed.

```sh
for kernel in official independent; do
  LECK_KERNEL="$kernel" leck verify --prepared target.json \
    --jobs 1 --threads-per-module 4 --artifact-dir "$(mktemp -d)" --json
done
```

The project table reports the highest sampled sum of proportional set size
(PSS) across the job's processes. Shared pages are divided across their users.
Sampling can miss short spikes. These values use a different metric from the
single-process peak RSS in the Arena table.
