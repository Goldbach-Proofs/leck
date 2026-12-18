//! Cross-process Mathlib environment snapshot cache (`goal-env/<env-key>/`).
//!
//! Snapshots are produced exclusively by `leck goal warm` under an advisory per-key lock
//! and published atomically via rename. Readers (`leck goal <FILE>`) perform strictly
//! read-only operations and verify every byte of the snapshot before passing it to
//! Lean's `CompactedRegion.read`, falling back cleanly to full import on any mismatch or damage.

use crate::prepare::elapsed;
use crate::process::{self, LEAN_COMMIT};
use crate::store::{copy_digest, hash, valid_digest};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

pub(crate) const GOAL_ENV_FORMAT: &str = "leck.goal-env.v1";
const CHUNK_SIZE: usize = 4 * 1024 * 1024;
const PARALLEL_THRESHOLD: u64 = 8 * 1024 * 1024;

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct SnapshotManifest {
    pub format: String,
    pub env_key: String,
    pub lean_commit: String,
    pub os: String,
    pub arch: String,
    pub worker_sha256: String,
    pub imports: Vec<String>,
    pub import_identity: String,
    pub snapshot_bytes: u64,
    pub snapshot_digest: String,
    pub deps_bytes: u64,
    pub deps_sha256: String,
    pub regions: u64,
    pub modules: u64,
}

#[derive(Debug, Clone)]
pub(crate) enum SnapshotLookup {
    Hit { snapshot: PathBuf, deps: PathBuf },
    Miss { reason: String },
}

#[derive(Debug, Clone, Serialize)]
pub struct WarmGoalEnvReport {
    pub schema_version: u32,
    pub outcome: crate::Outcome,
    pub code: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    pub env_key: String,
    pub snapshot_dir: PathBuf,
    pub imports: Vec<String>,
    pub reused: bool,
    pub snapshot_bytes: u64,
    pub deps_bytes: u64,
    pub regions: u64,
    pub modules: u64,
    pub import_ms: u64,
    pub save_ms: u64,
    pub lock_wait_ms: u64,
    pub total_ms: u64,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct WorkerWarmReply {
    state: String,
    import_ms: u64,
    save_ms: u64,
    regions: u64,
    modules: u64,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct DepsEntry {
    #[serde(default, rename = "olean?")]
    olean: Option<PathBuf>,
    #[serde(default, rename = "oleanServer?")]
    olean_server: Option<PathBuf>,
    #[serde(default, rename = "oleanPrivate?")]
    olean_private: Option<PathBuf>,
    #[serde(default, rename = "ir?")]
    ir: Option<PathBuf>,
    #[serde(default, rename = "irSig?")]
    ir_sig: Option<PathBuf>,
}

/// Cryptographic full-file digest. Files larger than 8 MiB are hashed in parallel 4 MiB chunks
/// (up to 4 threads) and folded into a deterministic root SHA-256.
pub(crate) fn parallel_file_digest(path: &Path) -> Result<(u64, String)> {
    let size = fs::metadata(path)
        .with_context(|| format!("stat {}", path.display()))?
        .len();
    if size <= PARALLEL_THRESHOLD {
        let digest = copy_digest(path, io::sink())?;
        return Ok((
            size,
            hash(&serde_json::to_vec(&("leck.file-sha256.v1", size, digest))?),
        ));
    }
    let chunk_count = (size as usize).div_ceil(CHUNK_SIZE);
    let threads = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .clamp(1, 4)
        .min(chunk_count);
    let chunk_digests: Vec<String> = std::thread::scope(|scope| -> Result<Vec<String>> {
        let mut handles = Vec::with_capacity(threads);
        for tid in 0..threads {
            handles.push(scope.spawn(move || -> Result<Vec<(usize, String)>> {
                let mut file =
                    File::open(path).with_context(|| format!("opening {}", path.display()))?;
                let mut buf = vec![0u8; 256 * 1024];
                let mut out = Vec::new();
                let mut idx = tid;
                while idx < chunk_count {
                    let offset = (idx as u64) * (CHUNK_SIZE as u64);
                    let to_read = ((size - offset) as usize).min(CHUNK_SIZE);
                    file.seek(SeekFrom::Start(offset))?;
                    let mut h = sha2::Sha256::new();
                    let mut rem = to_read;
                    while rem > 0 {
                        let want = rem.min(buf.len());
                        let n = file.read(&mut buf[..want])?;
                        ensure!(n > 0, "unexpected EOF while hashing {}", path.display());
                        use sha2::Digest;
                        h.update(&buf[..n]);
                        rem -= n;
                    }
                    use sha2::Digest;
                    out.push((idx, format!("{:x}", h.finalize())));
                    idx += threads;
                }
                Ok(out)
            }));
        }
        let mut ordered = vec![String::new(); chunk_count];
        for h in handles {
            for (idx, digest) in h
                .join()
                .map_err(|_| anyhow::anyhow!("snapshot hash worker panicked"))??
            {
                ordered[idx] = digest;
            }
        }
        Ok(ordered)
    })?;
    let root = hash(&serde_json::to_vec(&(
        "leck.chunked-sha256.v1",
        size,
        CHUNK_SIZE as u64,
        chunk_digests,
    ))?);
    Ok((size, root))
}

pub(crate) fn compute_env_key(
    worker_sha256: &str,
    sysroot: &Path,
    imports: &[String],
    import_identity: &str,
    search_paths: &[PathBuf],
) -> Result<String> {
    let sysroot_str = canonical_or_display(sysroot);
    let paths: Vec<String> = search_paths
        .iter()
        .map(|p| canonical_or_display(p))
        .collect();
    let elab_options = (
        "loadExts:true",
        "isModule:false",
        "autoImplicit:false",
        "elabAsync:false",
    );
    Ok(hash(&serde_json::to_vec(&(
        GOAL_ENV_FORMAT,
        LEAN_COMMIT,
        std::env::consts::OS,
        std::env::consts::ARCH,
        worker_sha256,
        sysroot_str,
        imports,
        import_identity,
        paths,
        elab_options,
    ))?))
}

fn canonical_or_display(path: &Path) -> String {
    fs::canonicalize(path)
        .unwrap_or_else(|_| path.to_path_buf())
        .to_string_lossy()
        .into_owned()
}

/// Strictly read-only lookup and cryptographic validation of `<goal_env_dir>/<env_key>/`.
pub(crate) fn lookup_snapshot(
    goal_env_dir: &Path,
    env_key: &str,
    expected_worker_sha256: &str,
    expected_imports: &[String],
    expected_import_identity: &str,
) -> SnapshotLookup {
    if !valid_digest(env_key) {
        return SnapshotLookup::Miss {
            reason: "invalid_env_key".into(),
        };
    }
    let dir = goal_env_dir.join(env_key);
    let manifest_path = dir.join("manifest.json");
    if !manifest_path.is_file() {
        return SnapshotLookup::Miss {
            reason: "snapshot_missing".into(),
        };
    }
    match validate_snapshot_dir(
        &dir,
        env_key,
        expected_worker_sha256,
        expected_imports,
        expected_import_identity,
    ) {
        Ok((snapshot, deps)) => SnapshotLookup::Hit { snapshot, deps },
        Err(e) => SnapshotLookup::Miss {
            reason: format!("corrupt_snapshot: {e:#}"),
        },
    }
}

fn validate_snapshot_dir(
    dir: &Path,
    env_key: &str,
    expected_worker_sha256: &str,
    expected_imports: &[String],
    expected_import_identity: &str,
) -> Result<(PathBuf, PathBuf)> {
    let manifest_file = File::open(dir.join("manifest.json"))
        .with_context(|| format!("opening {}", dir.join("manifest.json").display()))?;
    let m: SnapshotManifest =
        serde_json::from_reader(manifest_file).context("invalid manifest.json")?;
    ensure!(
        m.format == GOAL_ENV_FORMAT
            && m.env_key == env_key
            && m.lean_commit == LEAN_COMMIT
            && m.os == std::env::consts::OS
            && m.arch == std::env::consts::ARCH
            && m.worker_sha256 == expected_worker_sha256
            && m.imports == expected_imports
            && m.import_identity == expected_import_identity,
        "manifest metadata mismatch"
    );
    let deps_path = dir.join("snapshot.bin.deps");
    let snap_path = dir.join("snapshot.bin");
    let deps_meta = fs::metadata(&deps_path).context("missing snapshot.bin.deps")?;
    ensure!(
        deps_meta.len() == m.deps_bytes,
        "snapshot.bin.deps size mismatch"
    );
    let deps_bytes = fs::read(&deps_path).context("reading snapshot.bin.deps")?;
    ensure!(
        hash(&deps_bytes) == m.deps_sha256,
        "snapshot.bin.deps sha256 mismatch"
    );
    let entries: Vec<DepsEntry> =
        serde_json::from_slice(&deps_bytes).context("invalid snapshot.bin.deps JSON")?;
    for entry in &entries {
        for p in [
            entry.olean.as_deref(),
            entry.olean_server.as_deref(),
            entry.olean_private.as_deref(),
            entry.ir.as_deref(),
            entry.ir_sig.as_deref(),
        ]
        .into_iter()
        .flatten()
        {
            ensure!(
                p.is_file(),
                "referenced dependency artifact missing: {}",
                p.display()
            );
        }
    }
    let (snap_size, snap_digest) = parallel_file_digest(&snap_path)?;
    ensure!(
        snap_size == m.snapshot_bytes && snap_digest == m.snapshot_digest,
        "snapshot.bin digest mismatch"
    );
    Ok((snap_path, deps_path))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn warm_snapshot(
    goal_env_dir: &Path,
    env_key: &str,
    worker: &Path,
    worker_sha256: &str,
    sysroot: &Path,
    search_paths: &[PathBuf],
    imports: &[String],
    import_identity: &str,
    fresh: bool,
) -> Result<WarmGoalEnvReport> {
    let start = Instant::now();
    ensure!(valid_digest(env_key), "invalid environment snapshot key");
    for sub in ["locks", "staging"] {
        let p = goal_env_dir.join(sub);
        fs::create_dir_all(&p)
            .with_context(|| format!("creating goal-env directory {}", p.display()))?;
    }
    set_dir_public_read(goal_env_dir);
    let lock_path = goal_env_dir.join("locks").join(env_key);
    let lock_file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&lock_path)
        .with_context(|| format!("opening lock {}", lock_path.display()))?;
    let lock_start = Instant::now();
    lock_file
        .lock()
        .with_context(|| format!("locking {}", lock_path.display()))?;
    let lock_wait_ms = elapsed(lock_start);

    let target_dir = goal_env_dir.join(env_key);
    if !fresh
        && let Ok((_snap, _deps)) = validate_snapshot_dir(
            &target_dir,
            env_key,
            worker_sha256,
            imports,
            import_identity,
        )
    {
        let m: SnapshotManifest =
            serde_json::from_reader(File::open(target_dir.join("manifest.json"))?)?;
        return Ok(WarmGoalEnvReport {
            schema_version: 1,
            outcome: crate::Outcome::Verified,
            code: "warmed".into(),
            reason: None,
            env_key: env_key.to_owned(),
            snapshot_dir: target_dir,
            imports: imports.to_vec(),
            reused: true,
            snapshot_bytes: m.snapshot_bytes,
            deps_bytes: m.deps_bytes,
            regions: m.regions,
            modules: m.modules,
            import_ms: 0,
            save_ms: 0,
            lock_wait_ms,
            total_ms: elapsed(start),
        });
    }

    let staging_dir = tempfile::tempdir_in(goal_env_dir.join("staging"))
        .context("creating staging directory for goal-env snapshot")?;
    let staged_snap = staging_dir.path().join("snapshot.bin");
    let staged_deps = staging_dir.path().join("snapshot.bin.deps");
    let payload = json!({
        "sysroot": sysroot,
        "searchPath": search_paths,
        "imports": imports,
        "output": staged_snap,
        "depsOutput": staged_deps,
    });
    let raw = process::output_with_sysroot(
        Command::new(worker)
            .arg("goal-warm")
            .env_remove("LEAN_PATH"),
        Some(sysroot),
        Some(&serde_json::to_vec(&payload)?),
    )
    .context("building goal environment snapshot")?;
    let reply: WorkerWarmReply =
        serde_json::from_slice(&raw).context("invalid goal-warm reply from worker")?;
    ensure!(reply.state == "warmed", "unexpected goal-warm state");

    let (snapshot_bytes, snapshot_digest) = parallel_file_digest(&staged_snap)?;
    let deps_bytes_raw = fs::read(&staged_deps)?;
    let deps_bytes = deps_bytes_raw.len() as u64;
    let deps_sha256 = hash(&deps_bytes_raw);

    let manifest = SnapshotManifest {
        format: GOAL_ENV_FORMAT.to_owned(),
        env_key: env_key.to_owned(),
        lean_commit: LEAN_COMMIT.to_owned(),
        os: std::env::consts::OS.to_owned(),
        arch: std::env::consts::ARCH.to_owned(),
        worker_sha256: worker_sha256.to_owned(),
        imports: imports.to_vec(),
        import_identity: import_identity.to_owned(),
        snapshot_bytes,
        snapshot_digest,
        deps_bytes,
        deps_sha256,
        regions: reply.regions,
        modules: reply.modules,
    };
    let manifest_path = staging_dir.path().join("manifest.json");
    {
        let mut f = File::create(&manifest_path)?;
        serde_json::to_writer_pretty(&mut f, &manifest)?;
        writeln!(f)?;
        f.sync_all()?;
    }
    // These files were closed by the worker. Windows needs write access
    // to flush them. Do not truncate or recreate either staged file.
    for path in [&staged_snap, &staged_deps] {
        File::options()
            .read(true)
            .write(cfg!(windows))
            .open(path)?
            .sync_all()?;
    }

    set_dir_public_read(staging_dir.path());
    set_file_public_read(&staged_snap);
    set_file_public_read(&staged_deps);
    set_file_public_read(&manifest_path);

    let staged_path = staging_dir.keep();
    let mut graveyard: Option<PathBuf> = None;
    if target_dir.exists() {
        let old = goal_env_dir
            .join("staging")
            .join(format!("old-{env_key}-{}", std::process::id()));
        if old.exists() {
            let _ = fs::remove_dir_all(&old);
        }
        fs::rename(&target_dir, &old)
            .with_context(|| format!("moving previous snapshot {} aside", target_dir.display()))?;
        graveyard = Some(old);
    }
    if let Err(err) = fs::rename(&staged_path, &target_dir) {
        if let Some(old) = graveyard {
            let _ = fs::rename(old, &target_dir);
        }
        let _ = fs::remove_dir_all(&staged_path);
        return Err(err).with_context(|| format!("publishing snapshot {}", target_dir.display()));
    }
    sync_dir(goal_env_dir);
    if let Some(old) = graveyard {
        let _ = fs::remove_dir_all(old);
    }

    Ok(WarmGoalEnvReport {
        schema_version: 1,
        outcome: crate::Outcome::Verified,
        code: "warmed".into(),
        reason: None,
        env_key: env_key.to_owned(),
        snapshot_dir: target_dir,
        imports: imports.to_vec(),
        reused: false,
        snapshot_bytes,
        deps_bytes,
        regions: reply.regions,
        modules: reply.modules,
        import_ms: reply.import_ms,
        save_ms: reply.save_ms,
        lock_wait_ms,
        total_ms: elapsed(start),
    })
}

#[cfg(unix)]
fn set_dir_public_read(path: &Path) {
    use std::os::unix::fs::PermissionsExt;
    let _ = fs::set_permissions(path, fs::Permissions::from_mode(0o755));
}

#[cfg(not(unix))]
fn set_dir_public_read(_path: &Path) {}

#[cfg(unix)]
fn set_file_public_read(path: &Path) {
    use std::os::unix::fs::PermissionsExt;
    let _ = fs::set_permissions(path, fs::Permissions::from_mode(0o644));
}

#[cfg(not(unix))]
fn set_file_public_read(_path: &Path) {}

fn sync_dir(path: &Path) {
    #[cfg(unix)]
    if let Ok(f) = File::open(path) {
        let _ = f.sync_all();
    }
    #[cfg(not(unix))]
    let _ = path;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parallel_digest_handles_small_and_large_files_and_detects_corruption() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let small = dir.path().join("small.bin");
        fs::write(&small, b"hello leck goal-env")?;
        let (s1, d1) = parallel_file_digest(&small)?;
        assert_eq!(s1, 19);
        assert!(valid_digest(&d1));

        let large = dir.path().join("large.bin");
        let mut buf = vec![0x5Au8; (PARALLEL_THRESHOLD as usize) + 123_456];
        buf[5_000_000] = 0x11;
        fs::write(&large, &buf)?;
        let (l1, ld1) = parallel_file_digest(&large)?;
        let (l2, ld2) = parallel_file_digest(&large)?;
        assert_eq!((l1, &ld1), (l2, &ld2));

        buf[5_000_000] ^= 0x01;
        fs::write(&large, &buf)?;
        let (_l3, ld3) = parallel_file_digest(&large)?;
        assert_ne!(ld1, ld3);
        Ok(())
    }

    #[test]
    fn env_key_binds_worker_imports_and_identity() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let sys = dir.path();
        let w1 = hash(b"worker-v1");
        let w2 = hash(b"worker-v2");
        let id1 = hash(b"mathlib-v1");
        let id2 = hash(b"mathlib-v2");
        let imps = vec!["Mathlib".to_owned()];
        let sp = vec![dir.path().to_path_buf()];

        let k1 = compute_env_key(&w1, sys, &imps, &id1, &sp)?;
        assert_eq!(k1, compute_env_key(&w1, sys, &imps, &id1, &sp)?);
        assert_ne!(k1, compute_env_key(&w2, sys, &imps, &id1, &sp)?);
        assert_ne!(k1, compute_env_key(&w1, sys, &imps, &id2, &sp)?);
        assert_ne!(k1, compute_env_key(&w1, sys, &["Init".into()], &id1, &sp)?);
        Ok(())
    }

    #[test]
    fn lookup_reports_missing_and_corrupt_snapshots() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let w = hash(b"worker");
        let id = hash(b"deps");
        let imps = vec!["Mathlib".to_owned()];
        let key = compute_env_key(&w, dir.path(), &imps, &id, &[dir.path().to_path_buf()])?;

        assert!(matches!(
            lookup_snapshot(dir.path(), &key, &w, &imps, &id),
            SnapshotLookup::Miss { ref reason } if reason == "snapshot_missing"
        ));

        let snap_dir = dir.path().join(&key);
        fs::create_dir_all(&snap_dir)?;
        let olean = dir.path().join("Mathlib.olean");
        fs::write(&olean, b"fake olean")?;
        let deps_bytes = serde_json::to_vec(&json!([{"olean?": olean}]))?;
        fs::write(snap_dir.join("snapshot.bin.deps"), &deps_bytes)?;
        let snap_bytes = b"snapshot payload bytes";
        fs::write(snap_dir.join("snapshot.bin"), snap_bytes)?;
        let (snap_len, snap_digest) = parallel_file_digest(&snap_dir.join("snapshot.bin"))?;
        let manifest = SnapshotManifest {
            format: GOAL_ENV_FORMAT.into(),
            env_key: key.clone(),
            lean_commit: LEAN_COMMIT.into(),
            os: std::env::consts::OS.into(),
            arch: std::env::consts::ARCH.into(),
            worker_sha256: w.clone(),
            imports: imps.clone(),
            import_identity: id.clone(),
            snapshot_bytes: snap_len,
            snapshot_digest: snap_digest,
            deps_bytes: deps_bytes.len() as u64,
            deps_sha256: hash(&deps_bytes),
            regions: 1,
            modules: 1,
        };
        fs::write(
            snap_dir.join("manifest.json"),
            serde_json::to_vec(&manifest)?,
        )?;
        assert!(matches!(
            lookup_snapshot(dir.path(), &key, &w, &imps, &id),
            SnapshotLookup::Hit { .. }
        ));

        // Corrupt 1 byte of snapshot.bin -> detected deterministically.
        fs::write(snap_dir.join("snapshot.bin"), b"snapshot payload byteZ")?;
        assert!(matches!(
            lookup_snapshot(dir.path(), &key, &w, &imps, &id),
            SnapshotLookup::Miss { ref reason } if reason.starts_with("corrupt_snapshot:")
        ));
        Ok(())
    }
}
