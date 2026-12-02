# Offline compatibility fixture

This suite compares Leck with the Goldbach checker from commit `67349d60ea6c30fe82b0d548d275b6add5f7aaed`. It uses a read-only, built project and matching catalogue. The input set includes valid and invalid prove, refute and cut judgments, a parent assembled from child proofs, a full GRH import and the published mixed-import submission `Conjectures.Goldbach.CubicSharedWindowResidueMass`. [Pinned checker](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/67349d60ea6c30fe82b0d548d275b6add5f7aaed/lean/CheckLemma.lean)

The fixture builds a policy worker that calls the original statement, axiom, witness and cut checks in Leck's verified environment. The original Python manifest builder compares the resulting ordered modules, source hashes, definitions and children. A rejected example must have the same refusal class in both paths. Each accepted target is replayed again with warm dependencies.

## Run

Use Linux, Python 3.11 or later, GNU time, and the pinned Lean toolchain. Provide prebuilt Mathlib, the definitions root, the GRH project modules and the original `checklemma` executable in the project copy. The scratch filesystem must have room for compiled inputs, temporary snapshots, records and result logs.

```sh
project=/fixtures/goldbach/lean
scratch=$(mktemp -d)
./tests/compat/goldbach/build-policy.sh "$project/CheckLemma.lean" "$scratch/fixture-policy"
for phase in setup small grh mixed; do
  python3 tests/compat/goldbach/run.py "$phase" \
    --project "$project" --catalogue /fixtures/goldbach/research/gaps.json \
    --manifest /fixtures/goldbach/deploy/jenkins/verdict_manifest.py \
    --scratch "$scratch" --cli "$(command -v leck)" --worker "$(command -v leck-worker)" \
    --policy-worker "$scratch/fixture-policy"
done
```

All results, logs, receipts and new cache entries stay in the scratch directory. The program reads compiled artifacts and a catalogue directly from disk. Run heavyweight cases sequentially with resource limits on an otherwise available Linux runner. The ordinary GitHub Actions suite uses small independent fixtures.

On a prepared test image, `--reference-cache` also exercises the original checker's optional `/replay-in` interface. This requires a private copy of compatible reference certificates and the original checker's expected immutable project layout. The reference's fallback status, original judgment, new judgment, elapsed time, peak RSS and dependency replay counts appear in `logs/*.results.json`.

## v0.1.0 results

All 11 judgments matched the pinned checker. Six ordinary submissions were accepted, including a two-premise cut and a parent assembled from its children. Both wrong-goal submissions received the original `statement` refusal and the invalid cut received `reduce-shape`. Accepted submissions produced identical manifests, including source digests, definitions and ordered children. [Per-case timings, peak RSS and receipt digests](results/v0.1.0.json)

The heavyweight cases used Lean 4.36.0 with one CPU, a 24 GiB memory limit and precompiled inputs. Each Leck run freshly checked the submitted target. The reference had its compatible GRH and community certificates available.

| Submission | First Leck run | Warm Leck run | Original checker, warm | Dependency replays, first → warm |
| --- | ---: | ---: | ---: | ---: |
| Full GRH | 21 min 55.5 s | 44.5 s | 39.3 s | 803 → 0 |
| GRH and two community imports | 45.4 s | 44.0 s | 37.9 s | 2 → 0 |

The store was empty for full GRH. At the start of the mixed case it already held all 803 GRH records. Only the two community imports needed replay. A separate run of the original checker with its kernel cache disabled took 22 min 11 s for the mixed submission and produced the same receipt. For both warm submissions the original checker was faster. Leck reproduced those judgments using ordinary per-module records and the same host-policy interface for every import combination.

The standalone release binaries also verified both targets against the populated store. Each run replayed its target once and reused every dependency. All compatibility runs used isolated inputs and scratch storage.
