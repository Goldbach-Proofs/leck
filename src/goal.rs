//! Standalone `leck goal <FILE>` and `leck goal warm` execution, import-content binding,
//! and persisted goal-ID metadata for `leck match --goal-id <ID>`.

use crate::goal_env::{self, SnapshotLookup, WarmGoalEnvReport};
use crate::model::{Baseline, Outcome};
use crate::prepare::{Import, elapsed};
use crate::process::{self, LEAN_COMMIT};
use crate::query::{GoalLimits, GoalSource, foundation_id};
use crate::store::{Claim, Store, copy_digest, hash, valid_digest};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[derive(Debug, Clone)]
pub struct GoalCommandRequest {
    pub file: PathBuf,
    pub artifact_dir: PathBuf,
    pub goal_env_dir: Option<PathBuf>,
    pub toolchain_dir: Option<PathBuf>,
    /// Dynamic / project / community search paths (highest precedence after sysroot).
    pub search_paths: Vec<PathBuf>,
    /// Trusted immutable base search paths covered by `baseline_identity`.
    pub base_search_paths: Vec<PathBuf>,
    pub baseline_modules: Vec<String>,
    pub baseline_identity: Option<String>,
    pub worker: Option<PathBuf>,
    pub limits: GoalLimits,
    pub fresh: bool,
    pub use_goal_env: bool,
}

#[derive(Debug, Clone)]
pub struct GoalWarmRequest {
    pub artifact_dir: PathBuf,
    pub goal_env_dir: Option<PathBuf>,
    pub toolchain_dir: Option<PathBuf>,
    pub search_paths: Vec<PathBuf>,
    pub base_search_paths: Vec<PathBuf>,
    pub baseline_modules: Vec<String>,
    pub baseline_identity: Option<String>,
    pub worker: Option<PathBuf>,
    pub fresh: bool,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct GoalTimings {
    pub parse: u64,
    pub resolve: u64,
    pub load_env: u64,
    pub elaborate: u64,
    pub total: u64,
}

#[derive(Debug, Clone, Serialize)]
pub struct GoalReport {
    pub schema_version: u32,
    pub outcome: Outcome,
    pub code: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub goal_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub object: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub statement_sha256: Option<String>,
    pub imports: Vec<String>,
    pub explicit_imports: Vec<String>,
    pub goal_cache_hit: bool,
    pub env_snapshot_hit: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub env_snapshot_key: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub env_snapshot_fallback_reason: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub goal_references: Option<Vec<(String, String)>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub goal_axioms: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub goal_levels: Option<Vec<String>>,
    pub timings_ms: GoalTimings,
}

impl GoalReport {
    pub fn exit_code(&self) -> u8 {
        self.outcome.exit_code()
    }

    pub fn incomplete(code: impl Into<String>, reason: impl Into<String>) -> Self {
        Self {
            schema_version: 1,
            outcome: Outcome::Incomplete,
            code: code.into(),
            reason: Some(reason.into()),
            goal_id: None,
            object: None,
            statement_sha256: None,
            imports: Vec::new(),
            explicit_imports: Vec::new(),
            goal_cache_hit: false,
            env_snapshot_hit: false,
            env_snapshot_key: None,
            env_snapshot_fallback_reason: None,
            goal_references: None,
            goal_axioms: None,
            goal_levels: None,
            timings_ms: GoalTimings::default(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct StoredGoalDep {
    pub name: String,
    pub sha256: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct StoredGoalMetadata {
    pub format: u32,
    pub goal_id: String,
    pub object: String,
    pub source: GoalSource,
    pub imports: Vec<String>,
    pub lean_commit: String,
    pub arch: String,
    #[serde(default)]
    pub baseline_modules: Vec<String>,
    #[serde(default)]
    pub baseline_identity: Option<String>,
    #[serde(default)]
    pub resolved_deps: Vec<StoredGoalDep>,
    #[serde(default)]
    pub references: Vec<(String, String)>,
    #[serde(default)]
    pub axioms: Vec<String>,
    #[serde(default)]
    pub levels: Vec<String>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ParseHeaderReply {
    state: String,
    #[serde(default)]
    reason: Option<String>,
    #[serde(default)]
    imports: Vec<String>,
    #[serde(default)]
    body: String,
    #[serde(default = "default_one")]
    start_line: u32,
    #[serde(default)]
    start_col: u32,
}

fn default_one() -> u32 {
    1
}

#[derive(Deserialize)]
struct ScannedGoalMod {
    name: String,
    parts: Vec<PathBuf>,
    imports: Vec<Import>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct IssueReply {
    state: String,
    #[serde(default)]
    code: Option<String>,
    #[serde(default)]
    reason: Option<String>,
    #[serde(default)]
    env_snapshot_hit: bool,
    #[serde(default)]
    env_snapshot_fallback: Option<String>,
    #[serde(default)]
    load_ms: u64,
    #[serde(default)]
    elab_ms: u64,
    #[serde(default)]
    levels: Vec<String>,
    #[serde(default)]
    references: Vec<(String, String)>,
    #[serde(default)]
    axioms: Vec<String>,
}

#[derive(Serialize, Deserialize, Default)]
struct StatFingerprintCache {
    format: u32,
    entries: BTreeMap<String, StatEntry>,
}

#[derive(Serialize, Deserialize)]
struct StatEntry {
    len: u64,
    mtime_secs: u64,
    mtime_nanos: u32,
    sha256: String,
}

pub(crate) fn save_goal_metadata(aux: &Store, meta: &StoredGoalMetadata) -> Result<()> {
    let dir = aux.root.join("goals");
    fs::create_dir_all(&dir)?;
    let path = dir.join(format!("{}.json", meta.goal_id));
    let mut f = tempfile::NamedTempFile::new_in(&dir)?;
    serde_json::to_writer(&mut f, meta)?;
    writeln!(f)?;
    f.as_file().sync_all()?;
    f.persist(path)?;
    Ok(())
}

pub(crate) fn load_goal_metadata(aux: &Store, goal_id: &str) -> Result<StoredGoalMetadata> {
    ensure!(valid_digest(goal_id), "invalid goal id {goal_id}");
    let path = aux.root.join("goals").join(format!("{goal_id}.json"));
    let meta: StoredGoalMetadata = serde_json::from_reader(
        File::open(&path).with_context(|| format!("unknown goal id {goal_id}"))?,
    )
    .with_context(|| format!("corrupt goal metadata for {goal_id}"))?;
    ensure!(
        meta.format == 1
            && meta.goal_id == goal_id
            && valid_digest(&meta.object)
            && meta.lean_commit == LEAN_COMMIT
            && meta.arch == std::env::consts::ARCH,
        "goal metadata identity or toolchain mismatch for {goal_id}"
    );
    let obj = aux.object(&meta.object);
    ensure!(
        copy_digest(&obj, io::sink())? == meta.object,
        "damaged frozen goal object for {goal_id}"
    );
    Ok(meta)
}

fn lake_search_paths(dir: &Path) -> Result<Vec<PathBuf>> {
    // Bare `lake env` emits NAME=VALUE lines without requiring POSIX printenv.
    let output = Command::new("lake").current_dir(dir).arg("env").output()?;
    parse_lake_env(&output)
}

fn parse_lake_env(output: &std::process::Output) -> Result<Vec<PathBuf>> {
    // stdout includes other Lake settings, so keep it out of diagnostics.
    ensure!(
        output.status.success(),
        "lake env failed ({}): {}",
        output.status,
        String::from_utf8_lossy(&output.stderr).trim()
    );
    let value = std::str::from_utf8(&output.stdout)?
        .lines()
        .find_map(|line| line.strip_prefix("LEAN_PATH="))
        .context("lake env did not return LEAN_PATH")?;
    Ok(std::env::split_paths(value)
        .filter(|p| !p.as_os_str().is_empty())
        .collect())
}

#[cfg(any(unix, windows))]
#[test]
fn lake_env_selects_only_the_search_path_and_keeps_stdout_out_of_errors() {
    #[cfg(unix)]
    use std::os::unix::process::ExitStatusExt;
    #[cfg(windows)]
    use std::os::windows::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};

    let mut output = Output {
        status: ExitStatus::default(),
        stdout: b"OTHER_LEAN_PATH=unrelated-setting\r\n".to_vec(),
        stderr: b"test diagnostic".to_vec(),
    };
    let missing = parse_lake_env(&output).unwrap_err().to_string();
    assert!(missing.contains("LEAN_PATH") && !missing.contains("unrelated-setting"));
    output
        .stdout
        .extend_from_slice(b"LEAN_PATH=dir with space=1\r\n");
    assert_eq!(
        parse_lake_env(&output).unwrap(),
        [PathBuf::from("dir with space=1")]
    );
    output.status = ExitStatus::from_raw(1);
    let failed = parse_lake_env(&output).unwrap_err().to_string();
    assert!(failed.contains("test diagnostic") && !failed.contains("unrelated-setting"));
}

fn split_search_paths(
    search_paths: &[PathBuf],
    base_search_paths: &[PathBuf],
    baseline_identity: Option<&str>,
    toolchain_dir: Option<&Path>,
    needs_external_paths: bool,
) -> Result<(Vec<PathBuf>, Vec<PathBuf>)> {
    let expand = |raw: &[PathBuf]| -> Vec<PathBuf> {
        let mut out = Vec::new();
        for p in raw {
            for part in std::env::split_paths(p) {
                if !part.as_os_str().is_empty() {
                    out.push(part);
                }
            }
        }
        out
    };
    let mut dyn_paths = expand(search_paths);
    let mut base_paths = expand(base_search_paths);
    if !dyn_paths.is_empty() || !base_paths.is_empty() {
        if baseline_identity.is_some() && base_paths.is_empty() {
            std::mem::swap(&mut dyn_paths, &mut base_paths);
        }
        return Ok((dyn_paths, base_paths));
    }
    if !needs_external_paths {
        return Ok((Vec::new(), Vec::new()));
    }
    // Discover search paths from Lake project if present, otherwise LEAN_PATH.
    let project_dir = match toolchain_dir {
        Some(d) if d.join("lakefile.toml").is_file() || d.join("lakefile.lean").is_file() => {
            Some(d.to_path_buf())
        }
        _ => {
            let cwd = std::env::current_dir()?;
            if cwd.join("lakefile.toml").is_file() || cwd.join("lakefile.lean").is_file() {
                Some(cwd)
            } else {
                None
            }
        }
    };
    if let Some(dir) = project_dir {
        let paths = lake_search_paths(&dir)
            .with_context(|| format!("resolving Lake LEAN_PATH in {}", dir.display()))?;
        if baseline_identity.is_some() {
            return Ok((Vec::new(), paths));
        }
        return Ok((paths, Vec::new()));
    }
    if let Some(lp) = std::env::var_os("LEAN_PATH") {
        let paths: Vec<PathBuf> = std::env::split_paths(&lp)
            .filter(|p| !p.as_os_str().is_empty())
            .collect();
        if baseline_identity.is_some() {
            return Ok((Vec::new(), paths));
        }
        return Ok((paths, Vec::new()));
    }
    Ok((Vec::new(), Vec::new()))
}

type DepDigestTuple = (String, Vec<String>, Vec<Import>);

struct HashWorkItem {
    idx: usize,
    path: PathBuf,
    stat: Option<(u64, u64, u32)>,
}

struct HashedPart {
    idx: usize,
    digest: String,
    cache_entry: Option<(String, StatEntry)>,
}

fn scan_and_hash_deps(
    worker: &Path,
    sysroot: &Path,
    dyn_paths: &[PathBuf],
    base_paths: &[PathBuf],
    has_baseline_identity: bool,
    imports: &[String],
    fingerprint_cache_path: Option<&Path>,
) -> Result<(Vec<StoredGoalDep>, Vec<DepDigestTuple>)> {
    if imports.is_empty() || imports == ["Init"] {
        return Ok((Vec::new(), Vec::new()));
    }
    let scan_req = json!({
        "sysroot": sysroot,
        "searchPath": dyn_paths,
        "basePath": base_paths,
        "hasBaselineIdentity": has_baseline_identity,
        "imports": imports,
    });
    let raw = process::output_with_sysroot(
        Command::new(worker)
            .arg("scan-goal-imports")
            .env_remove("LEAN_PATH"),
        Some(sysroot),
        Some(&serde_json::to_vec(&scan_req)?),
    )?;
    let scanned: Vec<ScannedGoalMod> =
        serde_json::from_slice(&raw).context("invalid scanned goal import graph")?;
    if scanned.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    // Always hash directly for small/community graphs (<= 256 modules).
    // Only use stat-validated SHA-256 acceleration for large libraries (e.g. standalone Mathlib
    // without an explicit --baseline-identity).
    let use_stat_cache =
        scanned.len() > 256 && !has_baseline_identity && fingerprint_cache_path.is_some();
    let mut fp_cache = if use_stat_cache {
        fingerprint_cache_path
            .and_then(|p| File::open(p).ok())
            .and_then(|f| {
                serde_json::from_reader::<_, StatFingerprintCache>(io::BufReader::new(f)).ok()
            })
            .filter(|c| c.format == 1)
            .unwrap_or(StatFingerprintCache {
                format: 1,
                entries: BTreeMap::new(),
            })
    } else {
        StatFingerprintCache::default()
    };

    let all_parts: Vec<PathBuf> = scanned
        .iter()
        .flat_map(|m| m.parts.iter().cloned())
        .collect();
    let mut to_hash: Vec<HashWorkItem> = Vec::new();
    let mut digests = vec![String::new(); all_parts.len()];
    let mut cache_dirty = false;

    for (idx, path) in all_parts.iter().enumerate() {
        if use_stat_cache {
            let meta = fs::metadata(path)?;
            let mtime = meta
                .modified()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map(|d| (d.as_secs(), d.subsec_nanos()));
            let key = path.to_string_lossy();
            if let (Some((secs, nanos)), Some(entry)) = (mtime, fp_cache.entries.get(key.as_ref()))
                && entry.len == meta.len()
                && entry.mtime_secs == secs
                && entry.mtime_nanos == nanos
            {
                digests[idx] = entry.sha256.clone();
                continue;
            }
            to_hash.push(HashWorkItem {
                idx,
                path: path.clone(),
                stat: mtime.map(|(s, n)| (meta.len(), s, n)),
            });
        } else {
            to_hash.push(HashWorkItem {
                idx,
                path: path.clone(),
                stat: None,
            });
        }
    }

    if !to_hash.is_empty() {
        let threads = if to_hash.len() >= 16 {
            std::thread::available_parallelism()
                .map_or(1, |n| n.get())
                .clamp(1, 4)
        } else {
            1
        };
        let computed: Vec<HashedPart> = std::thread::scope(|scope| -> Result<_> {
            let mut handles = Vec::with_capacity(threads);
            let items = &to_hash;
            for tid in 0..threads {
                handles.push(scope.spawn(move || -> Result<Vec<HashedPart>> {
                    let mut out = Vec::new();
                    let mut i = tid;
                    while i < items.len() {
                        let item = &items[i];
                        let d = copy_digest(&item.path, io::sink())?;
                        let cache_entry = item.stat.map(|(len, mtime_secs, mtime_nanos)| {
                            (
                                item.path.to_string_lossy().into_owned(),
                                StatEntry {
                                    len,
                                    mtime_secs,
                                    mtime_nanos,
                                    sha256: d.clone(),
                                },
                            )
                        });
                        out.push(HashedPart {
                            idx: item.idx,
                            digest: d,
                            cache_entry,
                        });
                        i += threads;
                    }
                    Ok(out)
                }));
            }
            let mut all = Vec::with_capacity(items.len());
            for h in handles {
                all.extend(
                    h.join()
                        .map_err(|_| anyhow::anyhow!("dependency hash worker panicked"))??,
                );
            }
            Ok(all)
        })?;
        for part in computed {
            digests[part.idx] = part.digest;
            if let Some((k, e)) = part.cache_entry {
                fp_cache.entries.insert(k, e);
                cache_dirty = true;
            }
        }
    }

    if use_stat_cache
        && cache_dirty
        && let Some(cache_path) = fingerprint_cache_path
        && let Some(parent) = cache_path.parent()
    {
        let _ = fs::create_dir_all(parent);
        if let Ok(mut tmp) = tempfile::NamedTempFile::new_in(parent) {
            let mut out = io::BufWriter::new(&mut tmp);
            if serde_json::to_writer(&mut out, &fp_cache).is_ok() && out.flush().is_ok() {
                drop(out);
                let _ = tmp.persist(cache_path);
            }
        }
    }

    let mut stored = Vec::with_capacity(scanned.len());
    let mut tuples = Vec::with_capacity(scanned.len());
    let mut cursor = 0usize;
    for m in scanned {
        let count = m.parts.len();
        let part_hashes = digests[cursor..cursor + count].to_vec();
        cursor += count;
        stored.push(StoredGoalDep {
            name: m.name.clone(),
            sha256: part_hashes.clone(),
        });
        tuples.push((m.name, part_hashes, m.imports));
    }
    Ok((stored, tuples))
}

fn check_baseline_args(baseline_identity: Option<&str>, baseline_modules: &[String]) -> Result<()> {
    if let Some(id) = baseline_identity {
        ensure!(
            valid_digest(id),
            "--baseline-identity expects a 64-character lowercase SHA-256 hex digest"
        );
    }
    ensure!(
        baseline_modules.is_empty() || baseline_identity.is_some(),
        "--baseline-module requires --baseline-identity"
    );
    Ok(())
}

pub fn warm_goal_env(req: &GoalWarmRequest) -> Result<WarmGoalEnvReport> {
    check_baseline_args(req.baseline_identity.as_deref(), &req.baseline_modules)?;
    let sysroot = process::resolve_sysroot(req.toolchain_dir.as_deref())?;
    let (worker, caps) = process::worker_path_with_sysroot(req.worker.as_deref(), Some(&sysroot))?;
    ensure!(
        caps.goal_env_snapshot == 1,
        "selected worker does not support goal environment snapshots"
    );
    let imports = vec!["Mathlib".to_owned()];
    let (dyn_paths, base_paths) = split_search_paths(
        &req.search_paths,
        &req.base_search_paths,
        req.baseline_identity.as_deref(),
        req.toolchain_dir.as_deref(),
        true,
    )?;
    let mut combined_paths = Vec::with_capacity(dyn_paths.len() + base_paths.len());
    combined_paths.extend(dyn_paths.iter().cloned());
    combined_paths.extend(base_paths.iter().cloned());
    ensure!(
        !combined_paths.is_empty(),
        "could not locate Mathlib search paths; pass --search-path or run inside a Lake project"
    );

    let store = Store::open(&req.artifact_dir)?;
    let goal_env_dir = req
        .goal_env_dir
        .clone()
        .unwrap_or_else(|| store.root.join("goal-env"));
    let fp_cache = store.root.join("queries").join("dep-fingerprints.json");

    let import_identity = if let Some(id) = &req.baseline_identity {
        ensure!(
            req.baseline_modules.is_empty() || req.baseline_modules.iter().any(|m| m == "Mathlib"),
            "--baseline-module must include Mathlib when warming a Mathlib snapshot"
        );
        // Verify Mathlib.olean is actually resolvable before warming.
        let found = combined_paths
            .iter()
            .any(|d| d.join("Mathlib.olean").is_file());
        ensure!(found, "Mathlib.olean not found in configured search paths");
        id.clone()
    } else {
        let (_stored, tuples) = scan_and_hash_deps(
            &worker,
            &sysroot,
            &dyn_paths,
            &base_paths,
            false,
            &imports,
            Some(&fp_cache),
        )?;
        ensure!(
            !tuples.is_empty(),
            "Mathlib.olean not found in search paths"
        );
        hash(&serde_json::to_vec(&("leck.goal-env-deps.v1", tuples))?)
    };

    let worker_sha256 = copy_digest(&worker, io::sink())?;
    let env_key = goal_env::compute_env_key(
        &worker_sha256,
        &sysroot,
        &imports,
        &import_identity,
        &combined_paths,
    )?;
    goal_env::warm_snapshot(
        &goal_env_dir,
        &env_key,
        &worker,
        &worker_sha256,
        &sysroot,
        &combined_paths,
        &imports,
        &import_identity,
        req.fresh,
    )
}

pub fn check_goal(req: &GoalCommandRequest) -> GoalReport {
    let start = Instant::now();
    match run_check_goal(req, start) {
        Ok(mut r) => {
            r.timings_ms.total = elapsed(start);
            r
        }
        Err(e) => {
            let mut r = GoalReport::incomplete("setup_error", format!("{e:#}"));
            r.timings_ms.total = elapsed(start);
            r
        }
    }
}

fn run_check_goal(req: &GoalCommandRequest, start: Instant) -> Result<GoalReport> {
    check_baseline_args(req.baseline_identity.as_deref(), &req.baseline_modules)?;
    let contents = fs::read_to_string(&req.file)
        .with_context(|| format!("reading goal file {}", req.file.display()))?;
    let sysroot = process::resolve_sysroot(req.toolchain_dir.as_deref())?;
    let (worker, caps) = process::worker_path_with_sysroot(req.worker.as_deref(), Some(&sysroot))?;
    ensure!(
        caps.goal_command == 1,
        "selected worker does not support `leck goal`"
    );
    ensure!(
        req.limits == GoalLimits::default() || caps.goal_limits == 1,
        "selected worker does not support goal elaboration limits"
    );

    let parse_start = Instant::now();
    let parse_req = json!({
        "fileName": req.file.to_string_lossy(),
        "text": contents,
    });
    let parse_raw = process::output_with_sysroot(
        Command::new(&worker)
            .arg("parse-header")
            .env_remove("LEAN_PATH"),
        Some(&sysroot),
        Some(&serde_json::to_vec(&parse_req)?),
    )
    .context("parsing goal header")?;
    let parsed: ParseHeaderReply =
        serde_json::from_slice(&parse_raw).context("invalid parse-header reply")?;
    let parse_ms = elapsed(parse_start);
    if parsed.state == "goalError" {
        return Ok(GoalReport {
            schema_version: 1,
            outcome: Outcome::Rejected,
            code: "goal_error".into(),
            reason: Some(
                parsed
                    .reason
                    .unwrap_or_else(|| "invalid goal header or empty proposition".into()),
            ),
            goal_id: None,
            object: None,
            statement_sha256: None,
            imports: Vec::new(),
            explicit_imports: Vec::new(),
            goal_cache_hit: false,
            env_snapshot_hit: false,
            env_snapshot_key: None,
            env_snapshot_fallback_reason: None,
            goal_references: None,
            goal_axioms: None,
            goal_levels: None,
            timings_ms: GoalTimings {
                parse: parse_ms,
                total: elapsed(start),
                ..Default::default()
            },
        });
    }
    ensure!(parsed.state == "parsed", "unexpected parse-header state");

    let explicit_imports = parsed.imports;
    let effective_imports = if explicit_imports.is_empty() {
        vec!["Init".to_owned()]
    } else {
        explicit_imports.clone()
    };
    let body = parsed.body;
    let statement_sha256 = hash(body.as_bytes());

    let resolve_start = Instant::now();
    let needs_external_paths = !(explicit_imports.is_empty() || explicit_imports == ["Init"]);
    let (dyn_paths, base_paths) = split_search_paths(
        &req.search_paths,
        &req.base_search_paths,
        req.baseline_identity.as_deref(),
        req.toolchain_dir.as_deref(),
        needs_external_paths,
    )?;

    let store = Store::open(&req.artifact_dir)?;
    let aux = Store::open(&store.root.join("queries"))?;
    let fp_cache = aux.root.join("dep-fingerprints.json");

    let all_in_explicit_baseline = req.baseline_identity.is_some()
        && !req.baseline_modules.is_empty()
        && !explicit_imports.is_empty()
        && dyn_paths.is_empty()
        && explicit_imports
            .iter()
            .all(|imp| req.baseline_modules.iter().any(|b| b == imp));

    let (stored_deps, dep_tuples) = if !needs_external_paths || all_in_explicit_baseline {
        (Vec::new(), Vec::new())
    } else {
        match scan_and_hash_deps(
            &worker,
            &sysroot,
            &dyn_paths,
            &base_paths,
            req.baseline_identity.is_some(),
            &explicit_imports,
            Some(&fp_cache),
        ) {
            Ok(pair) => pair,
            Err(e) => {
                return Ok(GoalReport {
                    schema_version: 1,
                    outcome: Outcome::Incomplete,
                    code: "import_error".into(),
                    reason: Some(format!("{e:#}")),
                    goal_id: None,
                    object: None,
                    statement_sha256: Some(statement_sha256),
                    imports: effective_imports,
                    explicit_imports,
                    goal_cache_hit: false,
                    env_snapshot_hit: false,
                    env_snapshot_key: None,
                    env_snapshot_fallback_reason: None,
                    goal_references: None,
                    goal_axioms: None,
                    goal_levels: None,
                    timings_ms: GoalTimings {
                        parse: parse_ms,
                        resolve: elapsed(resolve_start),
                        total: elapsed(start),
                        ..Default::default()
                    },
                });
            }
        }
    };

    // Derive the foundation identity for `GoalSource`.
    // Preserves exact v0.3.x cache keys when using Init or an explicit matching baseline.
    let foundation = if stored_deps.is_empty()
        && req.baseline_identity.is_none()
        && effective_imports == ["Init"]
    {
        foundation_id(&Baseline::default())?
    } else if stored_deps.is_empty()
        && let Some(base_id) = &req.baseline_identity
        && explicit_imports == req.baseline_modules
    {
        foundation_id(&Baseline {
            modules: req.baseline_modules.clone(),
            search_path: Vec::new(),
            identity: Some(base_id.clone()),
        })?
    } else {
        hash(&serde_json::to_vec(&(
            "leck.goal-imports.v1",
            LEAN_COMMIT,
            std::env::consts::ARCH,
            &req.baseline_modules,
            &req.baseline_identity,
            &effective_imports,
            &dep_tuples,
        ))?)
    };

    let source = GoalSource {
        format: 1,
        foundation,
        text: body.clone(),
        context: None,
        limits: req.limits,
    };
    let key = hash(&serde_json::to_vec(&("leck.goal.v2", &source))?);
    let resolve_ms = elapsed(resolve_start);

    // Check single-goal result cache (`queries/`).
    let (previous, _lock) = if req.fresh {
        (None, None)
    } else {
        match aux.claim(&key, "goal", &[])? {
            Claim::Hit(r, _) => (Some(r), None),
            Claim::Build(lock, _) => (None, Some(lock)),
        }
    };

    if let Some(record) = previous {
        let goal_id = hash(&serde_json::to_vec(&(
            "leck.frozen.v1",
            &key,
            &record.object,
        ))?);
        let meta = match load_goal_metadata(&aux, &goal_id) {
            Ok(m) => m,
            Err(_) => {
                // Backfill metadata for compatible v0.3.x goal records.
                let m = StoredGoalMetadata {
                    format: 1,
                    goal_id: goal_id.clone(),
                    object: record.object.clone(),
                    source: source.clone(),
                    imports: effective_imports.clone(),
                    lean_commit: LEAN_COMMIT.to_owned(),
                    arch: std::env::consts::ARCH.to_owned(),
                    baseline_modules: req.baseline_modules.clone(),
                    baseline_identity: req.baseline_identity.clone(),
                    resolved_deps: stored_deps,
                    references: Vec::new(),
                    axioms: Vec::new(),
                    levels: Vec::new(),
                };
                save_goal_metadata(&aux, &m)?;
                m
            }
        };
        let has_refs = !meta.references.is_empty();
        let has_axioms = !meta.axioms.is_empty();
        return Ok(GoalReport {
            schema_version: 1,
            outcome: Outcome::Verified,
            code: "issued".into(),
            reason: None,
            goal_id: Some(goal_id),
            object: Some(record.object),
            statement_sha256: Some(statement_sha256),
            imports: effective_imports,
            explicit_imports,
            goal_cache_hit: true,
            env_snapshot_hit: false,
            env_snapshot_key: None,
            env_snapshot_fallback_reason: None,
            goal_references: has_refs.then_some(meta.references),
            goal_axioms: (has_refs || has_axioms).then_some(meta.axioms),
            goal_levels: Some(meta.levels),
            timings_ms: GoalTimings {
                parse: parse_ms,
                resolve: resolve_ms,
                load_env: 0,
                elaborate: 0,
                total: elapsed(start),
            },
        });
    }

    // Cache miss: check whether pure-Mathlib `goal-env/<env-key>/` snapshot can be used.
    let goal_env_dir = req
        .goal_env_dir
        .clone()
        .unwrap_or_else(|| store.root.join("goal-env"));

    let mut snap_paths: Option<(PathBuf, PathBuf)> = None;
    let mut env_key_opt: Option<String> = None;
    let mut fallback_reason: Option<String> = None;

    if effective_imports.as_slice() != ["Mathlib"] {
        fallback_reason = Some("unsupported_imports".into());
    } else if !req.use_goal_env {
        fallback_reason = Some("disabled".into());
    } else if caps.goal_env_snapshot != 1 {
        fallback_reason = Some("worker_unsupported".into());
    } else {
        let mut combined_paths = Vec::with_capacity(dyn_paths.len() + base_paths.len());
        combined_paths.extend(dyn_paths.iter().cloned());
        combined_paths.extend(base_paths.iter().cloned());
        let import_identity = if let Some(id) = &req.baseline_identity {
            id.clone()
        } else {
            hash(&serde_json::to_vec(&(
                "leck.goal-env-deps.v1",
                &dep_tuples,
            ))?)
        };
        let worker_sha256 = copy_digest(&worker, io::sink())?;
        let env_key = goal_env::compute_env_key(
            &worker_sha256,
            &sysroot,
            &effective_imports,
            &import_identity,
            &combined_paths,
        )?;
        match goal_env::lookup_snapshot(
            &goal_env_dir,
            &env_key,
            &worker_sha256,
            &effective_imports,
            &import_identity,
        ) {
            SnapshotLookup::Hit { snapshot, deps } => {
                snap_paths = Some((snapshot, deps));
            }
            SnapshotLookup::Miss { reason } => {
                fallback_reason = Some(reason);
            }
        }
        env_key_opt = Some(env_key);
    }

    let tmp = aux.temporary()?;
    let mut issue_req = json!({
        "sysroot": sysroot,
        "searchPath": dyn_paths,
        "basePath": base_paths,
        "imports": explicit_imports,
        "text": body,
        "output": &*tmp,
        "fileName": req.file.to_string_lossy(),
        "startLine": parsed.start_line,
        "startCol": parsed.start_col,
    });
    if req.limits != GoalLimits::default() {
        issue_req["limits"] = serde_json::to_value(req.limits)?;
    }
    if let Some((ref snap, ref deps)) = snap_paths {
        issue_req["envSnapshot"] = json!(snap);
        issue_req["envSnapshotDeps"] = json!(deps);
    }

    let worker_raw = match process::output_with_sysroot(
        Command::new(&worker)
            .arg("goal-issue")
            .env_remove("LEAN_PATH"),
        Some(&sysroot),
        Some(&serde_json::to_vec(&issue_req)?),
    ) {
        Ok(bytes) => bytes,
        Err(e) => {
            return Ok(GoalReport {
                schema_version: 1,
                outcome: Outcome::Incomplete,
                code: "worker_error".into(),
                reason: Some(format!("{e:#}")),
                goal_id: None,
                object: None,
                statement_sha256: Some(statement_sha256),
                imports: effective_imports,
                explicit_imports,
                goal_cache_hit: false,
                env_snapshot_hit: false,
                env_snapshot_key: env_key_opt,
                env_snapshot_fallback_reason: fallback_reason,
                goal_references: None,
                goal_axioms: None,
                goal_levels: None,
                timings_ms: GoalTimings {
                    parse: parse_ms,
                    resolve: resolve_ms,
                    total: elapsed(start),
                    ..Default::default()
                },
            });
        }
    };
    let reply: IssueReply =
        serde_json::from_slice(&worker_raw).context("invalid goal-issue reply from worker")?;
    let final_fallback = reply.env_snapshot_fallback.or(fallback_reason);

    match reply.state.as_str() {
        "issued" => {
            let publish_key = if req.fresh {
                let digest = copy_digest(&tmp, io::sink())?;
                hash(&serde_json::to_vec(&("leck.frozen.v1", &key, digest))?)
            } else {
                key.clone()
            };
            let record = aux.publish(tmp, "goal", &publish_key, vec![])?;
            let goal_id = hash(&serde_json::to_vec(&(
                "leck.frozen.v1",
                &key,
                &record.object,
            ))?);
            let meta = StoredGoalMetadata {
                format: 1,
                goal_id: goal_id.clone(),
                object: record.object.clone(),
                source,
                imports: effective_imports.clone(),
                lean_commit: LEAN_COMMIT.to_owned(),
                arch: std::env::consts::ARCH.to_owned(),
                baseline_modules: req.baseline_modules.clone(),
                baseline_identity: req.baseline_identity.clone(),
                resolved_deps: stored_deps,
                references: reply.references.clone(),
                axioms: reply.axioms.clone(),
                levels: reply.levels.clone(),
            };
            save_goal_metadata(&aux, &meta)?;
            Ok(GoalReport {
                schema_version: 1,
                outcome: Outcome::Verified,
                code: "issued".into(),
                reason: None,
                goal_id: Some(goal_id),
                object: Some(record.object),
                statement_sha256: Some(statement_sha256),
                imports: effective_imports,
                explicit_imports,
                goal_cache_hit: false,
                env_snapshot_hit: reply.env_snapshot_hit,
                env_snapshot_key: env_key_opt,
                env_snapshot_fallback_reason: if reply.env_snapshot_hit {
                    None
                } else {
                    final_fallback
                },
                goal_references: Some(reply.references),
                goal_axioms: Some(reply.axioms),
                goal_levels: Some(reply.levels),
                timings_ms: GoalTimings {
                    parse: parse_ms,
                    resolve: resolve_ms,
                    load_env: reply.load_ms,
                    elaborate: reply.elab_ms,
                    total: elapsed(start),
                },
            })
        }
        "goalError" => Ok(GoalReport {
            schema_version: 1,
            outcome: Outcome::Rejected,
            code: reply.code.unwrap_or_else(|| "goal_error".into()),
            reason: Some(reply.reason.unwrap_or_else(|| "invalid proposition".into())),
            goal_id: None,
            object: None,
            statement_sha256: Some(statement_sha256),
            imports: effective_imports,
            explicit_imports,
            goal_cache_hit: false,
            env_snapshot_hit: reply.env_snapshot_hit,
            env_snapshot_key: env_key_opt,
            env_snapshot_fallback_reason: if reply.env_snapshot_hit {
                None
            } else {
                final_fallback
            },
            goal_references: None,
            goal_axioms: None,
            goal_levels: None,
            timings_ms: GoalTimings {
                parse: parse_ms,
                resolve: resolve_ms,
                load_env: reply.load_ms,
                elaborate: reply.elab_ms,
                total: elapsed(start),
            },
        }),
        _ => Ok(GoalReport {
            schema_version: 1,
            outcome: Outcome::Incomplete,
            code: reply.code.unwrap_or_else(|| "worker_error".into()),
            reason: Some(
                reply
                    .reason
                    .unwrap_or_else(|| "goal issuance did not complete".into()),
            ),
            goal_id: None,
            object: None,
            statement_sha256: Some(statement_sha256),
            imports: effective_imports,
            explicit_imports,
            goal_cache_hit: false,
            env_snapshot_hit: reply.env_snapshot_hit,
            env_snapshot_key: env_key_opt,
            env_snapshot_fallback_reason: if reply.env_snapshot_hit {
                None
            } else {
                final_fallback
            },
            goal_references: None,
            goal_axioms: None,
            goal_levels: None,
            timings_ms: GoalTimings {
                parse: parse_ms,
                resolve: resolve_ms,
                load_env: reply.load_ms,
                elaborate: reply.elab_ms,
                total: elapsed(start),
            },
        }),
    }
}
