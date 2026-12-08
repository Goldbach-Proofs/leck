# Verification records and shared storage

Leck saves the declarations returned by successful kernel replay. If two jobs need the same module under the same verification inputs, the second can restore those declarations from the first job's record.

```mermaid
flowchart LR
    S["Shared"] --> A["Algebra"]
    S --> B["Bounds"]
    A --> M["Main"]
    B --> M
```

| Input change | Shared | Algebra | Bounds | Main |
| --- | --- | --- | --- | --- |
| Empty store | Replay | Replay | Replay | Replay |
| Same compiled inputs | Reuse | Reuse | Reuse | Reuse |
| Only Algebra's compiled contents change | Reuse | Replay | Reuse | Replay |
| Same inputs with a fresh Main | Reuse | Reuse | Reuse | Replay |

## Try it

Use the small Lake project included with the source distribution.

```sh
store=$(mktemp -d)
cd tests/fixtures/diamond
leck verify +Diamond.Main --artifact-dir "$store" --json
leck verify Diamond/Main.lean --no-build --artifact-dir "$store" --json
leck verify +Diamond.Main --fresh --artifact-dir "$store" -o Main.leck
```

The first report has four `replayed` modules. The second has four `reused` modules and zero replays. In the third run only the target goes through the kernel. Add a theorem to `Diamond/Algebra.lean` and run the first command again to reproduce the third table row.

## Identity and publication

The record key is SHA-256 over a compact JSON tuple with these fields in order:

1. The replay compatibility identifier `leck.kernel.v1`.
2. The pinned Lean compiler commit and the target architecture.
3. The configured foundation module list and its host-validated content identity.
4. The logical module name.
5. The SHA-256 digests of the actual compiled parts in load order. A split module has exported, server and private parts.
6. Each direct import, in order, with its name, `importAll`, `isExported` and `isMeta` flags and its predecessor record key. Trusted imports are covered by the toolchain or foundation identity.

The admission of a new replay rule can be controlled by changing its compatibility identifier. Checkout paths, job identifiers and parallelism settings are excluded. If two independently built modules have different bytes, Leck treats them as different inputs.

```text
records/<input-key>.leck    JSON record with module, key, predecessor keys, object SHA-256 and size
objects/<object-sha256>     Standalone Lean compacted region containing checked declarations
locks/<input-key>           Advisory lock for one exact cache key
staging/                   Temporary output for the current writer
```

A reader validates the record and hashes its object without taking a lock. On a miss it locks that key and checks again. The first producer replays the dependency and publishes the object followed by its record. Other workers waiting for that exact dependency can then reuse it. A fresh target replays independently and locks only to publish. Different keys can progress concurrently. The operating system releases the lock when the producer exits, even if its lock file remains. A missing or damaged object is rebuilt.

Theorem queries read an immutable snapshot of each audit summary. A query can audit, check a witness and run its host policy while another query uses the same imports. A writer hashes and syncs the new object privately, then takes the record lock to compare the previous digest and atomically publish. If another writer advanced the record, its version stays current. Either query returns its own result. Facts absent after a concurrent update can be computed on demand. A hot query with no new facts skips publication.

Each module reports `lock_wait_ms`, the time spent acquiring its cache lock, in milliseconds. A theorem report's `query_ms.audit_lock_wait` sums its audit-publication waits. Sub-millisecond waits round down to zero. These counters exclude replay, audit computation and object hashing.

## Share between jobs and machines

### Open an existing store

Point v0.3.1 at an existing v0.3.0 store to reuse its module, goal and audit records directly. Module keys and objects are also compatible with v0.1.0 and v0.2.0. When these older stores lack declaration facts, the first `inspect` backfills them from the checked objects. The first `match` also issues a goal in the trusted foundation.

```sh
leck inspect +Diamond.Main --theorem Diamond.result --artifact-dir "$store" --json
leck inspect +Diamond.Main --theorem Diamond.result --artifact-dir "$store" --json
```

With the released diamond fixture, all four modules are reused on both calls. The first audit visits declarations. The second reports `audit.visited = 0`. The regression uses records and objects produced by the published v0.1.0 executable. [Fixture fingerprints](https://github.com/Goldbach-Proofs/leck/blob/v0.3.0/tests/fixtures/v010/manifest.json)

A contextual goal binds its source text, foundation, specification module and transitive replay key. Edits to a checked specification change that goal's identity even if another revision exports a declaration with the same name. Goal policies run per request. A stored module or audit result can support a fresh policy decision under a different allowlist. [v0.3.0 migration](migration-v0.3.md)

```mermaid
flowchart LR
    A["Submission A"] --> D["Shared checked dependency"]
    B["Submission B"] --> D
    D --> F["Declaration axiom facts"]
    G["Authoritative goal text + foundation"] --> P["Frozen proposition"]
    B --> W["New kernel witness"]
    P --> W
```

Changing the proposition affects the goal and witness. Changing a proof can change its axioms while preserving its displayed theorem type. Leck qualifies each target audit by its module record and the effective ordered import view. When flat imports agree on the full contents of every overlapping declaration, it can also reuse the contributing module's facts across different submissions. A conflicting proof binding or split-module visibility selects the exact-view cache. A matching name and type alone cannot establish axiom provenance.

The `queries/` subdirectory has its own `records/`, `objects/`, `goals/`, `locks/` and `staging/`. Records identify a frozen goal, a target audit, an exact import view or facts owned by a dependency. `queries/goals/<goal-id>.json` stores metadata enabling `leck match --goal-id <ID>`. Source text, toolchain, architecture, trusted roots, foundation identity, all resolved non-foundation `.olean` parts and their transitive dependencies, and any explicit goal elaboration limits bind goal issuance. Modifying any imported community `.olean` automatically produces a new goal key and invalidates cached `leck goal` results. Default limits preserve existing v0.3.x goal keys. Portable goal descriptions additionally bind the resulting object's digest. Query records use independent format domains so a change in audit semantics can leave kernel replay records intact. Truncated or missing objects trigger recomputation. A failed or interrupted audit cannot supply an empty axiom set.

## Three distinct cache layers

| Store path | Reused work | Trust & mount mode |
| --- | --- | --- |
| `records/` + `objects/` | Kernel replay of compiled Lean modules | Writable by trusted verifiers; or published as read-only snapshots via `leck imports publish`. |
| `queries/` (`records/`, `objects/`, `goals/`) | Identical single-goal elaborations and theorem axiom audits | Writable by verifiers issuing goals or audits; content-addressed objects verified by SHA-256. |
| `goal-env/<env-key>/` (or custom `--goal-env-dir`) | Cross-process Mathlib import & syntax extension initialization across **distinct unseen** propositions | Written only by trusted `leck goal warm` (per-key lock + atomic rename); opened strictly **read-only** by `leck goal <FILE>`. |

```text
goal-env/
  locks/<env-key>              Advisory lock used only by `leck goal warm`
  staging/                     Temporary build directory used only by `leck goal warm`
  <env-key>/
    manifest.json              Toolchain, worker SHA-256, imports, dependency identity, and file digests
    snapshot.bin               Lean v3 compacted region containing finalized Environment + init module indices
    snapshot.bin.deps          Ordered ModuleArtifacts list pointing to backing .olean/.ir regions
```

For sandboxed CI deployments where `queries/` is shared across job sandboxes (e.g. `0777`), place `goal-env` in a **separate trusted host directory** (such as `/var/lib/goldbach-ci-v4/goal-env`, `root:root 0755`) warmed by the host worker process and mounted read-only into statement sandboxes via `--goal-env-dir`. Readers verify `manifest.json`, `snapshot.bin.deps`, and every byte of `snapshot.bin` before mapping the snapshot; missing, mismatched, or damaged snapshots fall back cleanly to full import. [Standalone `leck goal` reference](goal.md)

### Shared filesystem requirements

Use the same `--artifact-dir` from both checkouts. A mounted store must implement advisory file locking **across clients**, atomic rename within a filesystem and coherent reads. Only trusted verifier processes and administrators should have write access. Hashes detect damaged or mismatched objects. The authority to issue a successful record comes from the writer.

The Linux release was exercised with two independent NFSv4.1 clients, a host and a KVM guest. The guest held the lock while the host requested the same missing module. The guest reported one replay and the host reported zero. With the tested VirtioFS configuration, a guest lock did not exclude a writer on the host's backing directory. Check the mount actually used by your workers and give them a common service UID or equivalent access to newly created files.

To check your mount, run `flock -x "$store/probe.lock" sleep 30` on one machine. While it holds the lock, run `flock -xn "$store/probe.lock" true` on the other. The second command must exit with status 1 while the lock is held and 0 after release.

For offline transfer, copy a completed store's records and objects to another compatible machine. This example takes a copy after writers have finished:

```sh
leck inspect +Diamond.Main --theorem Diamond.result --artifact-dir "$store"
tar -C "$store" -czf leck-cache.tar.gz records objects queries/records queries/objects
# On the receiving machine, with the matching Lean toolchain and compiled project:
mkdir -p "$HOME/leck-cache"
tar -C "$HOME/leck-cache" -xzf leck-cache.tar.gz
leck inspect +Diamond.Main --no-build --theorem Diamond.result --artifact-dir "$HOME/leck-cache" --json
```

The receiver recreates its lock and staging directories. An exported `.leck` file is a single record. Include its object and the record/object pairs for its full dependency closure. Compilation artifacts are supplied separately through Lake or a prepared manifest.
