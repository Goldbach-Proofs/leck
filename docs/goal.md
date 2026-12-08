# Checking and freezing standalone propositions (`leck goal`)

`leck goal` elaborates a standalone Lean 4 proposition in its declared import environment, checks in the Lean kernel that the resulting expression has type `Prop`, and persists a content-addressed frozen goal (`goal_id`) that can later be passed directly to `leck match --goal-id`.

`leck goal warm` pre-builds a cross-process Mathlib environment snapshot under `goal-env/<env-key>/` so fresh processes checking unseen pure-Mathlib propositions avoid paying the full `import Mathlib` cost on every invocation while guaranteeing byte-identical frozen goal objects.

## Quick start

Write a UTF-8 file containing an optional Lean `import` header and a single proposition (no `theorem` keyword or proof body):

```lean
-- statement.lean
import Mathlib

∀ n : ℕ, n + 0 = n
```

Check and freeze it:

```sh
# 1. Standalone proposition using only Lean's implicit Init (works anywhere, no Lake project needed)
leck goal prop.lean --json

# 2. Pre-warm the cross-process Mathlib snapshot once per host/toolchain
leck goal warm --artifact-dir "$STORE" --json

# 3. Check and freeze a Mathlib statement in a fresh process (reuses the warmed snapshot)
leck goal statement.lean --artifact-dir "$STORE" --json

# 4. Later, verify a proof against that exact frozen goal without re-elaborating the statement
leck match +Submission.Proof --theorem Submission.answer \
  --goal-id "$GOAL_ID" --artifact-dir "$STORE" --json
```

> [!NOTE]
> `leck goal warm` is the subcommand for pre-warming the Mathlib snapshot. If you actually have a statement file literally named `warm`, pass a path with a separator such as `leck goal ./warm`.

## Input file format

A `leck goal` input file must be valid UTF-8 and consists of:

1. **Optional Lean `import` header**: parsed with Lean's own module header grammar. Single-line comments (`-- ...`), nested block comments (`/- /- ... -/ -/`), multi-line headers, and multiple ordered `import` statements are all supported. Import order is preserved verbatim.
   - If no `import` lines are present, Lean's implicit `Init` is used.
   - `module` and `prelude` header keywords are not permitted in standalone goal files.
2. **Exactly one standalone Lean term**: the proposition to check.
   - Propositions may span multiple lines and may use `False`, polymorphic `let` bindings (such as `let f := @id; True`), pattern `match`, local recursive `let rec` (single or mutual), and tactic terms inside proof arguments (`by decide`, `by omega`, etc.).
   - No proof is required (a statement such as `False` is a valid `Prop` and is accepted).
   - Non-`Prop` terms (such as `1 + 1` or `Nat`), syntax/type errors, empty bodies, or trailing Lean commands (`True\ntheorem extra : True := trivial`) are rejected with file, line, and column diagnostics pointing to the original input file.

## Command-line reference

### `leck goal <FILE>`

| Flag | Description |
| --- | --- |
| `<FILE>` | UTF-8 statement file (use `./warm` if the file is literally named `warm`). |
| `--artifact-dir <DIR>` | Trusted store holding `queries/` records, frozen goal objects, and default `goal-env/`. Defaults to Leck's standard cache directory. |
| `--goal-env-dir <DIR>` | Directory holding cross-process Mathlib snapshots. Defaults to `<artifact-dir>/goal-env`. Opened strictly **read-only** during `leck goal <FILE>`. |
| `--toolchain-dir <DIR>` | Lean sysroot prefix (`<DIR>/bin/lean`) or project directory selecting the pinned Lean 4.36.0 toolchain. |
| `--search-path <DIR>` | Explicit `.olean` search path for dynamic, project, or community modules (repeatable or OS-path-separated). When supplied, Leck never invokes `lake`. |
| `--base-search-path <DIR>` | Explicit `.olean` search path for an immutable foundation covered by `--baseline-identity` (repeatable). Takes precedence after `sysroot` and `--search-path`. |
| `--baseline-module <MODULE>` | Trusted foundation root module covered by `--baseline-identity` (repeatable, e.g. `Mathlib`). |
| `--baseline-identity <SHA256>` | Precomputed 64-hex SHA-256 identity of the immutable foundation, avoiding repeated scanning of Mathlib on every goal. |
| `--worker <FILE>` | Explicit matching `leck-worker` executable (overrides `LECK_WORKER` and sibling lookup). |
| `--goal-max-heartbeats <N>` | Lean heartbeat limit for elaboration (`0` disables the limit). |
| `--goal-max-rec-depth <N>` | Lean recursion depth limit for elaboration (`0` disables the limit). |
| `--fresh` | Bypass the single-goal `queries/` cache and re-elaborate the proposition. |
| `--no-goal-env` | Disable `goal-env` snapshot restoration and run a full Lean import. |
| `--json` | Emit a machine-readable JSON `GoalReport` on stdout. |

### `leck goal warm`

Pre-builds the cross-process Mathlib snapshot (`imports = ["Mathlib"]`) into `<goal-env-dir>/<env-key>/`. Accepts `--artifact-dir`, `--goal-env-dir`, `--toolchain-dir`, `--search-path`, `--base-search-path`, `--baseline-module`, `--baseline-identity`, `--worker`, `--fresh`, and `--json`.

- **Per-key locking & atomic publication**: concurrent `leck goal warm` calls for the same `<env-key>` serialize on `<goal-env-dir>/locks/<env-key>`. The first producer builds in `<goal-env-dir>/staging/`, writes `manifest.json`, sets world-readable permissions (`0755`/`0644` on Unix), and atomically renames the directory into place. Subsequent callers reuse the valid snapshot immediately (`"reused": true`).
- **Search-path resolution without Lake**: pass `--toolchain-dir`, `--base-search-path` (or `--search-path`), `--baseline-module Mathlib`, and `--baseline-identity <SHA256>` to warm without invoking `lake`. Inside a Lake project, omit those flags and Leck resolves `LEAN_PATH` from Lake automatically.

## Exit codes and JSON schema

`leck goal` uses Leck's standard three-way exit contract so CI pipelines can strictly separate author proposition errors from infrastructure/resource failures:

| Exit | `outcome` | `code` | Meaning |
| ---: | --- | --- | --- |
| `0` | `verified` | `issued` | Proposition elaborated, kernel-checked as `Prop`, and frozen into `queries/`. `goal_id` and `object` are populated. |
| `1` | `rejected` | `goal_error` | Definite header/proposition syntax error, type error, or non-`Prop` term. `reason` carries the Lean diagnostic with original file/line/column. |
| `2` | `incomplete` | `import_error` | Missing `.olean`, shadowed import, or cyclic import while loading the environment. |
| `2` | `incomplete` | `resource_exhausted` | Heartbeat limit, recursion depth limit, stack overflow, OOM, or interruption during elaboration. |
| `2` | `incomplete` | `setup_error` / `worker_error` | Invalid flags, unreadable/non-UTF-8 input, incompatible toolchain/worker, or worker crash. |

Key fields in `leck goal <FILE> --json`:

```json
{
  "schema_version": 1,
  "outcome": "verified",
  "code": "issued",
  "goal_id": "<64-hex frozen goal ID>",
  "object": "<64-hex SHA-256 of frozen Goal compacted region>",
  "statement_sha256": "<64-hex SHA-256 of proposition UTF-8 text>",
  "imports": ["Mathlib"],
  "explicit_imports": ["Mathlib"],
  "goal_cache_hit": false,
  "env_snapshot_hit": true,
  "env_snapshot_key": "<64-hex env-key>",
  "goal_references": [["Nat.add", "Init.Prelude"]],
  "goal_axioms": [],
  "goal_levels": [],
  "timings_ms": {
    "parse": 14,
    "resolve": 4,
    "load_env": 620,
    "elaborate": 48,
    "total": 890
  }
}
```

- `goal_cache_hit`: whether the single-goal `queries/` cache served the frozen goal without invoking Lean elaboration.
- `env_snapshot_hit`: whether a cold single-goal miss restored its Lean environment from `goal-env/<env-key>/`.
- `env_snapshot_fallback_reason`: present whenever `goal_cache_hit` is `false` and `env_snapshot_hit` is `false`:
  - `unsupported_imports` — effective direct imports are not exactly `["Mathlib"]` (e.g., `Init`, mixed imports like `["Mathlib", "ResearchSupport.Defs"]`, or community modules).
  - `disabled` — `--no-goal-env` was passed.
  - `snapshot_missing` — no warmed snapshot exists for `<env-key>`.
  - `corrupt_snapshot: ...` — manifest mismatch, missing referenced `.olean`, or byte-level digest mismatch detected before `CompactedRegion.read`; Leck automatically falls back to full import.

## Cross-process Mathlib snapshot guarantees

1. **Exact scope**: v0.4.0 accelerates only files whose effective direct import list is exactly `["Mathlib"]`. Files importing only `Init`, multiple base modules (e.g. `Mathlib` + `ResearchSupport.Defs`), or community modules always run a full import against their exact ordered imports.
2. **Environment key (`<env-key>`)**: SHA-256 over serialization format (`leck.goal-env.v1`), pinned Lean commit, OS, architecture, `leck-worker` executable SHA-256, canonical sysroot path, ordered imports, transitive dependency content identity, canonical search paths, and elaboration/extension options.
3. **Full integrity verification before load**: every reader verifies `manifest.json`, `snapshot.bin.deps` SHA-256, existence of referenced `.olean`/`.ir` files, and a parallel full-file cryptographic SHA-256 over `snapshot.bin` before mapping the snapshot into memory. Any corruption falls back cleanly to full import.
4. **Byte-identical frozen-object parity**: restoring from `goal-env/<env-key>/` produces the **exact same frozen `Goal` object bytes and SHA-256**, universe parameters, kernel `Expr`, references, axioms, and `leck match` verdicts as a full `import Mathlib`.
5. **Read-only sandbox sharing**: multiple fresh processes can read the same `<goal-env-dir>` mounted read-only (for example `/var/lib/goldbach-ci-v4/goal-env` owned by a trusted host builder with `0755`/`0644` permissions).

## Passing frozen goals to `leck match --goal-id`

`leck match` accepts either `--expect <FILE>` or `--goal-id <ID>` (mutually exclusive):

```sh
GOAL_ID=$(leck goal statement.lean --artifact-dir "$STORE" --json | jq -r '.goal_id')
leck match +Lab.Proof --theorem Lab.answer --goal-id "$GOAL_ID" --artifact-dir "$STORE" --json
```

When `--goal-id` is used:

- Leck loads the frozen goal metadata from `<artifact-dir>/queries/goals/<ID>.json` and validates `<artifact-dir>/queries/objects/<object>` against its SHA-256 digest.
- For goals issued with project or community imports (such as `import Lab.Spec`), Leck checks that the target module imports the **exact same `.olean` SHA-256 digests** recorded at goal issuance and runs Lean's `checkGoalContext` declaration-equality check against the target's view. If an imported specification was modified or shadowed, `leck match` refuses with `context_mismatch` (exit `2`).
- Single-goal `queries/` cache keys bind all resolved non-foundation `.olean` parts and transitive dependencies, so modifying any imported community `.olean` automatically invalidates cached `leck goal` results.

## Cold-start Mathlib benchmark (Lean 4.36.0)

Measured on Linux x86-64 with warm OS page cache across 10 distinct unseen pure-Mathlib propositions (each invoked in a fresh `leck goal` process against separate `queries/` stores, plus 1 invalid type-error control):

| Mode | P50 wall time | P95 wall time | Frozen-object SHA-256 parity |
| --- | ---: | ---: | --- |
| Full `import Mathlib` (`--no-goal-env`) | 5.10 s | 12.29 s | Baseline |
| `goal-env` snapshot restore (read-only mount) | **2.69 s** (**−2.41 s**) | **10.84 s** | **10 / 10 byte-identical** |
| Single-goal `queries/` repeat hit | **0.17 s** | **0.18 s** | **10 / 10 byte-identical** |

One-time `leck goal warm` built a 228.8 MiB snapshot (+ 7.0 MiB `.deps` index covering 11,125 modules / 55,625 regions) in 13.50 s (`import`: 3.44 s, `save`: 8.95 s). Typical medium statements dropped from 4.3–4.7 s to 1.5–1.9 s per fresh process.

