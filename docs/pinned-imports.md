# Pinning verified imports in a resident session

A server that judges many submissions against the same library can verify the library once, keep an immutable copy of it, and use that copy for later submissions. In the fresh-judgment flow below, every submitted theorem gets a fresh kernel replay, a declaration-ownership check, an axiom audit, a goal comparison and the host's configured policy. The API ships in v0.3.0.

## Use a prepared dependency set

Build one prepared manifest containing the dependency roots and their transitive bindings. For example, the roots might be `Library.Main` and a shared supplement. Give each submitted module a separate manifest containing its own compiled file and the bindings it imports. The host supplies the expected proposition.

```sh
cargo build --release --example judge
target/release/examples/judge --pin-imports library.json \
  "$store" --requests requests.jsonl
```

Select the matching native worker through `LECK_WORKER`. Use the host's policy worker when the application issues its own receipts. Each JSON Lines row selects its own operation and goal. The first JSON line reports setup. Each subsequent line contains a complete theorem report and the number of pinned imports used by that submission. The example selects `TargetReplay::Fresh`.

| Rust call | Work performed |
| --- | --- |
| `session.prepare_goal(text)` | Elaborate or restore the expected proposition under the session's foundation. |
| `session.pin_imports(&library)` | Resolve the actual import graph, digest-check compiled parts, obtain successful verification records and copy their certificates into private storage. |
| `session.warm_imports(&imports, threads)` | Optionally restore the dependency prefix in the current worker before the first submission. Returns the length of the compatible prefix. The example exposes this through `--warm-imports`. |
| `session.verify_with_imports(&imports, &submission)` | Snapshot the submitted bytes, validate their ordered imports and select the reachable verified dependencies. An already verified suffix can follow the pinned prefix. Other changes use ordinary verification. |
| `module.theorem(name).check(&goal)` | Inspect the theorem declared by the target, audit its transitive axioms, ask the kernel to check the witness, then run the configured goal policy. |

```mermaid
flowchart LR
    R["Library manifest"] --> P["Verify and pin compiled parts and certificates"]
    S["Submission manifest"] --> T["Read and hash fresh target"]
    T --> I{"Do the reachable import digests match?"}
    P --> I
    I -->|Yes| V["Restore actual ordered import view"]
    I -->|No| F["Resolve and verify current dependencies"]
    F --> V
    V --> K["Replay target and check theorem against goal"]
    K --> D["Return complete judgment"]
```

## Reuse and ownership

The controller selects the worker, immutable foundation, toolchain and writable record store. Every non-foundation import still needs a binding in the submission manifest. Matching uses its logical name, ordered digests of the compiled parts and reachable import graph. Targets with split public and private parts keep their Lean visibility rules. When two imports define the same name, the target's actual import order determines the view used to audit the theorem.

For a partial hit, Leck inspects at most two reachable unpinned modules besides the target. Each extra header requires a separate process. Unused bindings in the manifest do not count toward this limit. The extra modules must follow the pinned prefix in dependency order. Leck snapshots their compiled parts, checks the manifest digests, and recomputes each replay key from its actual ordered imports. It reuses these modules only when every matching record and certificate in the writable store validates. On a missing or damaged record, Leck keeps the inspected graph, snapshots and digest-checks the caller's prefix files, then runs ordinary verification and repair with zero pinned imports. If the order interleaves new and pinned modules, a pinned binding changes, or a third unpinned module is reached, Leck resolves the graph from scratch. The reported pinned count excludes these ordinary cache hits. The submitted target still follows the selected replay policy.

The handle owns its copied files until it is dropped. An issued handle can survive a moved input file, a replaced shared certificate or a restarted worker. The ordinary store remains usable across processes and machines. To use the pinned snapshot in another session, that session must select the same worker, store path, toolchain and foundation. Each process issues its own in-memory handle. Applications can retain an old handle for work bound to that version while issuing the next one. An altered or unreadable submitted file produces an incomplete result.

Worker replacement drops its in-memory Lean environment. A subsequent request can restore the imports from the handle's private certificates. The default limit is 16 submitted modules. Hosts can select a request count and Linux RSS threshold through `SessionConfig::limits`, and enforce a hard process memory limit separately. Preloading helps when consecutive targets use the same ordered import prefix. Pinning on its own also works when their import orders vary.

Within a session, `verify_with_imports` probes the worker once per request and reuses the result if it falls back to ordinary resolution. If the same path advertises different capabilities or policy identifiers, both `verify_with_imports` and `verify_module` return `incomplete`. Open a new session after replacing a worker.

In hybrid mode every reused module retains the kernel that checked it, including modules after the pinned prefix. A record with missing or unexpected hybrid provenance stops verification with `incomplete`.

## Publish imports for multiple processes

Verify a prepared library once and save its import graph, compiled parts, and kernel certificates in a content-addressed directory. The publisher prints the SHA-256 of its manifest.

```sh
snapshot_id=$(leck imports publish --prepared library.json --artifact-dir "$STORE" --output "$SNAPSHOTS" --jobs 4)
leck imports validate "$SNAPSHOTS/$snapshot_id" --expected "$snapshot_id"
```

Record that ID in the trusted release configuration. When transferring the directory, verify it once on the receiving volume with the independently recorded ID. Keep the accepted files and directory entries immutable for the entire lifetime of every reader. For a service, publish as a separate trusted account and mount that directory read-only in workers. A second writer with access through another mount could otherwise change what a worker reads.

From outside the project directory, select the installation with `--toolchain-dir /path/to/project` and, for a custom verifier, `--worker /path/to/worker`. Publication stages verified files on the destination volume and transfers its private inodes to the archive on filesystems supporting hard links. A hot publication starts no target replay worker.

```rust
let imports = session.open_readonly_imports(&path, &expected_id)?;
session.warm_imports(&imports, 1)?;
let checked = session.verify_with_imports(&imports, &submission)?;
```

Opening checks the manifest digest, authority, object sizes, record identities and dependency edges. Workers share the same compiled parts and certificates on disk. Each target is still snapshotted and digest-checked. The same prefix and suffix rules apply to read-only snapshots. The consumer can have an empty writable kernel store. For mutable library files use `session.pin_imports`, which takes private copies.

The example judge can use an admitted snapshot with `--authority library.json --readonly-imports "$SNAPSHOTS/$snapshot_id" --snapshot-id "$snapshot_id"`. Put the publisher, workers and validating CLI on the same Lean toolchain and architecture.

## Measuring a deployment

Measure from submission dispatch through the complete judgment, including goal policy and serialization. Report setup, the first submission, steady requests, a worker replacement and end-to-end batch time separately. Include at least one changed binding and one wrong goal. CPU time spent compiling source files and time waiting in a service queue have their own budgets. [Measured full-GRH and mixed-import results](https://github.com/Goldbach-Proofs/leck/blob/v0.3.0/tests/compat/goldbach/resident-results.md)
