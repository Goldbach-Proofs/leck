# Offline compatibility fixture

This suite compares Leck with the Goldbach checker from commit `67349d60ea6c30fe82b0d548d275b6add5f7aaed`. It uses a read-only, built project and matching catalogue. The input set includes valid and invalid prove, refute and cut judgments, a parent assembled from child proofs, a full GRH import and the published mixed-import submission `Conjectures.Goldbach.CubicSharedWindowResidueMass`. [Pinned checker](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/67349d60ea6c30fe82b0d548d275b6add5f7aaed/lean/CheckLemma.lean)

The reference executable runs the original checker. The candidate supplies the **effective proposition** to strict `leck match --fresh`. The fixture records the original catalogue statement, the effective file's digest and Leck's frozen goal ID. A named host callback receives this row's task metadata after a successful kernel witness. The original manifest builder is used to compare the accepted receipts, source hashes, definitions, ordered modules and children. Negative cases compare refusal classes.

| Offline adapter input | Input to Leck | Project-specific judgment |
| --- | --- | --- |
| Prove a catalogue statement `P` | `P` | Check the owning declaration, reserved names, origin of imports and allowed axioms. |
| Refute `P` | `¬ P` | Independently reconstruct the negation from the catalogue statement and confirm it agrees with the checked theorem. |
| Cut the independently issued parent `P` | Source-only inspection, then a witness for the derived implication chain | Discover two to four ordered children from the retained theorem with the pinned shape and round-trip rules. The final policy checks the original statement and emits the child receipt. |
| GRH and mixed imports | The effective proposition plus the real import graph | The fixture selects the input bindings. The ordinary Leck kernel and cache handle all import graphs. |

Reduction requests receive the submitted module and the catalogue parent. The inspector derives the children before a witness can be checked. Cases cover quantified parents, two through four children, changed order, duplicate children and a conclusion equal only by reduction. The reference and candidate each admit the fixed definitions root. Expected receipts are read only for comparison after constructing the independent inputs.

## Run

Use Linux, Python 3.11 or later, GNU time, and the pinned Lean toolchain. Provide prebuilt Mathlib, the definitions root, the GRH project modules and the original `checklemma` executable in the project copy. The scratch filesystem must have room for compiled inputs, temporary snapshots, records and result logs.

```sh
project=/fixtures/goldbach/lean
scratch=$(mktemp -d)
./tests/compat/goldbach/build-policy.sh "$project/CheckLemma.lean" "$scratch/fixture-policy"
cargo build --locked --release --example judge
for phase in setup small grh mixed; do
  python3 tests/compat/goldbach/run.py "$phase" \
    --project "$project" --catalogue /fixtures/goldbach/research/gaps.json \
    --manifest /fixtures/goldbach/deploy/jenkins/verdict_manifest.py \
    --scratch "$scratch" --cli "$(command -v leck)" --worker "$(command -v leck-worker)" \
    --policy-worker "$scratch/fixture-policy" --judge "$PWD/target/release/examples/judge"
done
```

All results, logs, receipts and new cache entries stay in the scratch directory. The program reads compiled artifacts and a catalogue directly from disk. Run heavyweight cases sequentially with resource limits on an otherwise available Linux runner. The ordinary GitHub Actions suite uses small independent fixtures.

To retain a baseline for multiple candidate runs on the same immutable fixtures, run the `reference` phase once. Pass `--reference-log-dir "$scratch/logs/reference"` to the following phases. For upgrade testing, seed `$scratch/store/records` and `objects` using the v0.1.0 release executable. Use a separate empty scratch store for the cold comparison. The GRH and mixed phases each contain one initial judgment and three new-process repeats. Every repeat must freshly replay the target, reuse all imports and the frozen goal, and visit zero declarations during the audit.

Use `--pair-reference` for alternating wall-clock measurements. The harness runs the original checker in a fresh process before each hot candidate and compares its full output with the saved reference.

The resident-session fixture uses ten distinct short submissions importing the same full GRH closure. Build `cargo build --release --example judge` and run the following after a successful GRH phase. The harness compiles each candidate, records one JSON report per submission and measures the session's RSS.

The earlier experiment measured the first submission after worker replacement and a published mixed-import proof on the experimental revision. [Resident import measurements](resident-results.md)

```sh
python3 tests/compat/goldbach/session_bench.py --pin-imports --scratch "$scratch" --project "$project" \
  --store "$scratch/store" --judge target/release/examples/judge --worker "$scratch/policy-worker"
```

On a prepared test image, `--reference-cache` also exercises the original checker's optional `/replay-in` interface. This requires a private copy of compatible reference certificates and the original checker's expected immutable project layout. The reference's fallback status, original judgment, new judgment, elapsed time, peak RSS and dependency replay counts appear in `logs/*.results.json`.

## Mixed proof with incomplete import snapshots

To inspect the historical experiment without a Lean installation, run
`python3 tests/compat/goldbach/compare_mixed.py archive`. This checks the archived
judgment signatures and ordered module keys. Only the first receipt is comparable
because the fallback trial has one request and the fully pinned trial has five.
Both replayed one target and zero dependencies during that request.

For a new comparison, complete the steps above through the mixed phase. Keep the
seed store quiescent. Choose a new work directory on the same filesystem as
`$scratch/store`, since each trial hard-links its own copy of the seed entries.

```sh
python3 tests/compat/goldbach/compare_mixed.py run \
  --project "$project" --scratch "$scratch" --judge target/release/examples/judge \
  --work "$scratch/mixed-pins" --rounds 5 --count 5
```

Each round rotates five configurations of the same judge and policy worker.
The controller uses no pin, the 803 modules rooted at Main, those modules
plus either community import individually, or all 805 dependencies. Every request
submits the complete mixed manifest and the same goal. The runner checks the
policy decision, fresh target replay, warm dependencies and signature on every
receipt. It records how many pinned modules were actually used.

Read `summary.json` alongside each trial's raw `reports.jsonl`. Compare setup,
first receipt, subsequent receipts and whole-batch wall time separately.
`dispatch_ms` spans the start of verification to the target's start.
`target_ms` includes work beyond kernel execution. The optional `kernel_ms`
is part of that interval. Per-request replay counts exclude pin setup.
Repeating one precompiled proof isolates snapshot coverage and does not
measure compilation, CI queueing or throughput on a stream of different proofs.

## v0.3.1 results

All 16 judgments agreed with the pinned checker. Fourteen small cases ran both engines on the same compiled inputs. The four accepted reductions preserved the ordered children and published manifest. One-child, duplicate-child and definitionally equal conclusion cases retained the original refusal classes. Each submission replayed its own target once. For the two heavyweight cases, the archived reference inputs had the same foundation identity and identical compiled-part digests for every bound module. [Per-case outcomes, input identity and timings](results/v0.3.1.json)

| Precompiled submission | First run | Three fresh processes using the warm store |
| --- | --- | --- |
| Full GRH | Replayed 803 dependencies in 1,355.40 s | 7.99, 7.91 and 7.97 s |
| GRH with community imports | Reused GRH and replayed two additional dependencies in 15.76 s | 8.04, 8.11 and 8.13 s |

Each warm run restored every dependency, reused the frozen goal and visited zero new declarations in the axiom audit. The offline container used one CPU, 24 GiB and one kernel thread. Times cover complete CLI judgments on already compiled submissions. The separate 4 × 4 correctness workload used four independent modules with 32 proofs each and observed four concurrent kernel tasks in every branch.

## v0.3.0 results

The release check used the pinned checker and a read-only compiled project. All 11 judgments agreed with the reference. Nine small cases were compared with fresh original-checker runs. For full GRH and mixed imports, the stored original receipts came from fixtures with an identical foundation identity and identical compiled-part digests for all 804 and 806 bound modules, respectively. The final code repeated each judgment with a fresh target and a warm dependency store. [Per-case facts, frozen goals and measurement conditions](results/v0.3.0.json)

| Case | What the final receipt establishes |
| --- | --- |
| Proof, refutation and two-premise cut | The kernel matched the effective proposition and the named host policy accepted it. |
| Wrong proof and wrong refutation | The module verified. The witness comparison returned false and the host goal policy was skipped. |
| Invalid cut | The supplied implication matched. The host rejected the cut shape and returned the same refusal class as the reference. |
| Two child proofs and assembled parent | The theorem facts and platform receipts agreed for all three. |
| Full GRH and mixed imports | Each target was replayed once. All 803 and 805 dependency results were reused. |

A separate release-candidate session pinned the 803 GRH imports once and received ten distinct compiled targets. Setup took 9.27 seconds. The first complete request within the driver took 0.788 seconds and the median of all ten was 570.5 milliseconds. All ten targets were freshly replayed. The external timer measured 15.72 seconds from process start to exit. The operator limited the container to one CPU and 24 GiB of memory. These are warm-dependency measurements on precompiled submissions. They exclude compilation and queue wait time.

## v0.2.0 results

All 11 platform judgments matched the original checker. The eight accepted submissions produced the same receipt digests and the same transitive theorem axioms. A proof of the wrong goal, an incorrect refutation and a malformed cut each returned the original refusal class. The complete wall time includes a fresh replay of the submitted module, the theorem query and the platform policy's verdict. [Per-case results and input fingerprints](results/v0.2.0.json) · [71 individual reports, measurements and original checker outputs (gzip)](results/v0.2.0-runs.jsonl.gz)

| Full judgment, warm disk | Leck v0.2.0 | Original checker | Speedup | Median peak RSS, Leck / original |
| --- | ---: | ---: | ---: | ---: |
| Full GRH, 803 imports | 8.281 s | 39.360 s | 4.75× | 7.61 / 16.97 GiB |
| Mixed, 805 imports | 8.525 s | 38.501 s | 4.52× | 7.62 / 16.96 GiB |

Every hot candidate replayed its target once, reused every import and the frozen goal, and visited zero declarations during the audit. Generic `leck match` with the standard worker took median times of 8.15 s and 8.40 s on the same inputs (three processes per case). Ordinary module-only `verify` created no query records. On a separate two-module fixture its median over five warm processes was 167.6 ms, compared with 165.3 ms using v0.1.0.

![Wall time for the original checker and Leck on full GRH and mixed imports, followed by a breakdown of a warm GRH check in a new process and in a resident session.](results/v0.2.0-warm.svg)

### Cold starts and upgrades

| Starting store | Complete judgment | Imports replayed | Newly audited declarations |
| --- | ---: | ---: | ---: |
| Empty, full GRH | 23 min 17.00 s | 803 | 219,538 |
| v0.1.0 module records, full GRH | 61.40 s | 0 | 219,538 |
| v0.1.0 module records plus the previous GRH audit, mixed submission | 12.90 s | 0 | 22,768 |

Each row includes one fresh target replay. The v0.1.0 Linux release populated the upgrade store before these runs. On the first full GRH query, building declaration summaries took 47.09 s. Issuing the official proposition took 4.58 s. The subsequent mixed submission reused 8,671 distinct facts across a different import set. A cold GRH run added 807 query records and 806 query objects (16.52 MiB combined, excluding locks and temporary files).

### Ten distinct submissions in one session

Initial setup took 139 ms. The ten full GRH judgments had a median of **6.741 s**, a maximum of **8.185 s** and a process peak of **7.64 GiB RSS**. Each submission used one fresh target replay and zero dependency replays. The exploratory one-second target remains open. Median input preparation took 4.27 s, including scanning, copying and hashing the compiled inputs. Checking the dependency records and preparing target dispatch took another 1.78 s. The retained worker's target operation took a median of 59 ms.

A separate two-machine test copied the verified records, audited declarations and frozen goal from one Linux environment to another. The receiver matched the same goal with zero new declaration visits. It replayed zero modules under ordinary reuse and exactly one with `--fresh`.

### Measurement conditions

Both checkers ran on the same Linux host with one CPU and a 24 GiB memory limit, including swap. Each disk-hot measurement started a new process with precompiled inputs and a normally populated OS page cache. The original checker had its compatible native certificates. The three pairs for each case alternated original then candidate. Fixture compilation, admission of the immutable foundation and the Python comparison of the two manifests ran outside both timers. The JSON gives the two manifest-generation times for each paired measurement.

The original fixture checkout had rotated. The available built project at `6c980d5192e253f2927d610a7055855caa485c39` reproduced the pinned checker, foundation and ordered inputs. The complete sets of 804 GRH and 806 mixed module keys, including the targets, matched the archived v0.1.0 release runs. The comparison also verifies the mixed submission's source and official statement digests. The alternating runs used the exact CLI from the v0.2.0 Linux distribution. The cold and upgrade runs used the release candidate. Both used identical Lean worker and host-policy sources. The v0.2.0 CLI also passed a fresh module replay with the genuine v0.1.0 worker and returned an explicit capability error when asked to inspect a theorem with it.

## v0.1.0 results

All 11 judgments matched the pinned checker. Six ordinary submissions were accepted, including a two-premise cut and a parent assembled from its children. Both wrong-goal submissions received the original `statement` refusal and the invalid cut received `reduce-shape`. Accepted submissions produced identical manifests, including source digests, definitions and ordered children. [Per-case timings, peak RSS and receipt digests](results/v0.1.0.json)

The heavyweight cases used Lean 4.36.0 with one CPU, a 24 GiB memory limit and precompiled inputs. Each Leck run freshly checked the submitted target. The reference had its compatible GRH and community certificates available.

| Submission | First Leck run | Warm Leck run | Original checker, warm | Dependency replays, first → warm |
| --- | ---: | ---: | ---: | ---: |
| Full GRH | 21 min 55.5 s | 44.5 s | 39.3 s | 803 → 0 |
| GRH and two community imports | 45.4 s | 44.0 s | 37.9 s | 2 → 0 |

The store was empty for full GRH. At the start of the mixed case it already held all 803 GRH records. Only the two community imports needed replay. A separate run of the original checker with its kernel cache disabled took 22 min 11 s for the mixed submission and produced the same receipt. For both warm submissions the original checker was faster. Leck reproduced those judgments using ordinary per-module records and the same host-policy interface for every import combination.

The standalone release binaries also verified both targets against the populated store. Each run replayed its target once and reused every dependency. All compatibility runs used isolated inputs and scratch storage.
