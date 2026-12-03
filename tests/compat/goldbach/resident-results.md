# Full judgments with pinned imports

These are historical measurements of the resident-imports experiment against v0.2.0. The v0.3.0 release integrates that optimization and changes the theorem-query contract. The timings below refer to the measured revisions. [Current session API](../../../docs/pinned-imports.md)

A resident session judged ten different short proofs importing the 803-module GRH library. Pinning those imports once reduced the median complete judgment from **6.61 s to 0.60 s**. Including setup and shutdown, the ten judgments took **16.15 s** on the experimental branch and **67.95 s** on v0.2.0. In each of the three paired runs the release finished the first submission sooner and the pinned session finished the first two sooner.

## Complete request latency

Each row combines three fresh sessions of ten submissions. Setup, first receipt and ten-request totals are medians across sessions. Median, nearest-rank p95 and maximum cover all 30 complete receipts, including the first ones. Each candidate has its own alternating release control.

| Session | Setup | First receipt after setup | Median receipt | p95 | Slowest | Entire batch of 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| v0.2.0, pinning comparison | 0.14 s | 8.15 s | 6.61 s | 8.15 s | 8.18 s | 67.95 s |
| Pin imports | 9.35 s | 0.87 s | 0.60 s | 0.87 s | 0.89 s | 16.15 s |
| v0.2.0, preloading comparison | 0.14 s | 8.37 s | 6.79 s | 8.37 s | 8.44 s | 69.92 s |
| Pin and preload the first worker | 10.05 s | 0.65 s | 0.62 s | 0.66 s | 0.69 s | 16.73 s |

The release spent a median 4.17 s resolving and snapshotting compiled inputs and another 1.74 s before it could dispatch the target, measured on requests 2–10. Pinning reduced preparation to 70 ms and the reported dispatch delay to below 1 ms. Target replay, declaration audit and goal policy still ran. Their median reported times were 73, 156 and 150 ms respectively. These stages cover part of the complete receipt interval.

The package store already contained checked import records and a frozen goal when the timed processes started. The 803 pinned imports occupied about 4.41 GiB of private file contents per handle, including 2.23 GiB of compiled modules and 2.18 GiB of certificates. Seeding an **empty** store with the v0.2.0 full-GRH judgment took **23 min 17 s**. Compiling source submissions and waiting for a CI worker take additional time.

## Worker replacement

The second workload used 32 further distinct submissions with the same dependencies. We compared the library's default 16-request worker lifetime against a 64-request lifetime. Both sessions used the same candidate build, preloaded the same imports and ran each target freshly.

| Worker lifetime | Receipts under 1 s | Median | p95 | Request 17 | Max process RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| 16 submissions | 31 / 32 | 0.61 s | 0.66 s | 2.45 s | 7.60 GiB |
| 64 submissions | 32 / 32 | 0.64 s | 0.69 s | 0.63 s | 7.59 GiB |

![Complete receipt times for 32 submissions, with and without a worker replacement at submission 17.](results/resident-rotation.svg)

The harness sampled the worker PID and Linux RSS after each complete response. Request 17 started a new worker under the default limit. The longer-lived worker stayed below 7.59 GiB of observed resident memory in this sequence. This sample covers short targets with a stable dependency set. A service mixing large proofs or many unrelated imports needs its own memory budget and supervisor.

## Compatibility

The mixed fixture uses the published `Conjectures.Goldbach.CubicSharedWindowResidueMass` proof and the two community modules it imports alongside GRH. In the first pinning experiment a five-judgment run had a **0.51 s median** against **6.53 s** with the release. The same mixed submission was repeated in this test and its target was replayed five times. A session pinned only to GRH fell back to ordinary verification for the missing community imports and returned the same accepted receipt.

We also alternated pinning and preloading on the **same final binary** in two pairs. For full GRH, all 803 dependencies matched the preloaded order. Preloading brought the first receipt from 0.91–0.93 s to 0.64–0.66 s. For the published mixed proof, the sorted dependency roots produced a different first import from the target's own ordered view. Pinning alone gave 0.78–0.79 s for the first receipt and preloading gave 0.80–0.81 s. In a separate mixed run the first preloaded receipt took 1.38 s. Preloading is useful when the expected order is known. Pinning alone accommodates varied import orders and keeps the first worker's setup simpler.

One session used a single fixed GRH proposition while switching from a matching GRH submission to the mixed proof and back. Both drivers returned `matched`, `goal_mismatch`, `matched` in order. The independent small regressions also cover a changed dependency with a different axiom, a modified submitted file, loss of the original files, shared certificate damage after pinning, a conflicting declaration selected by reversed import order, and split-module visibility.

The final experimental driver also ran an ordinary full-GRH judgment using the actual v0.2.0 worker. Its receipt and replay counts matched the release. Requesting pinning with that worker returned an explicit capability error before issuing a judgment.

## Method and reproduction

We ran one isolated Linux process group at a time with one CPU and a 24 GiB memory limit. The baseline used the archived v0.2.0 Rust judge and native policy worker built from its Lean sources. The freshly compiled GRH fixtures share a statement and proof shape but have distinct module names, compiled digests and target replay keys. Their target keys were absent from each trial's seed. Every new GRH submission visited at least one declaration during its axiom audit. Each trial used an independent store with identical initial records. The timer ran in a separate process from before launch through shutdown. Per-request intervals end when the complete JSON line arrives, including serialization and pipe transfer.

The oracle comparison includes the outcome and reason code, owning module, theorem name, type, axiom set, frozen goal and references, match result, policy receipt and the ordered sequence of module names and replay keys. Each successful GRH judgment replayed exactly one target and zero dependencies. The checked-out fixture and artifact identities, timings and per-request signatures are recorded in the results. [Sample timings and resource measurements](results/resident-imports.json) · [Deduplicated receipts, ordered import views and per-request stages](results/resident-receipts.json.gz)

Use the [offline fixture setup](README.md) and save a copy of the GRH store immediately after the first successful full-GRH judgment, before running the ten synthetic submissions. The reference and candidate builds each need their matching native policy worker. Run `session_bench.py` with the reference build to materialize the ten manifests in `$scratch/resident`.

```sh
python3 tests/compat/goldbach/compare_sessions.py \
  --scratch "$scratch" --seed "$seed" --work "$scratch/pinned-trials" \
  --baseline-judge "$release_judge" --baseline-worker "$release_worker" \
  --judge "$candidate_judge" --worker "$candidate_worker" --pairs 3
```

For a preloaded comparison, repeat with `--warm` and a new work directory. The rotation harness compiles another 32 targets using the offline project's `LEAN_PATH`. It records full reports, checks worker generations and compares the semantic signatures for the two lifetimes.

```sh
python3 tests/compat/goldbach/compare_rotation.py \
  --scratch "$scratch" --seed "$seed" --imports "$scratch/pinned-trials/imports.json" \
  --work "$scratch/rotation" --judge "$candidate_judge" --worker "$candidate_worker"
```
