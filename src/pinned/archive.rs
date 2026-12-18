use super::*;
use crate::model::{Baseline, Timings};
use crate::process::{LEAN_COMMIT, worker_path};
use crate::store::{hash, valid_digest};
use serde::{Deserialize, Serialize};
use std::io::{self, Write};

const FORMAT: &str = "leck.import-snapshot.v1";

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Part {
    sha256: String,
    bytes: u64,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    parts: Vec<Part>,
    imports: Vec<Import>,
    record: Record,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Archive {
    format: String,
    lean: String,
    arch: String,
    foundation_modules: Vec<String>,
    foundation_identity: Option<String>,
    module_policy: Option<String>,
    targets: Vec<String>,
    entries: Vec<Entry>,
}

fn file_in(directory: &Path, digest: &str, bytes: u64) -> Result<PathBuf> {
    ensure!(valid_digest(digest), "invalid snapshot object identifier");
    let path = directory.join(digest);
    let info = fs::symlink_metadata(&path)?;
    ensure!(
        info.is_file() && info.len() == bytes,
        "incomplete snapshot object {digest}"
    );
    Ok(path)
}

fn place_verified(source: &Path, directory: &Path, digest: &str, private: bool) -> Result<Part> {
    ensure!(valid_digest(digest), "invalid snapshot source identifier");
    let destination = directory.join(digest);
    if !destination.exists() {
        // Only the verifier owns a private pin. Dropping it leaves the published inode intact.
        // Inputs owned by another installed archive always get independent storage.
        let file = if private && fs::hard_link(source, &destination).is_ok() {
            // Windows requires a writable handle for sync_all, even for a hard link.
            File::options()
                .read(true)
                .write(cfg!(windows))
                .open(&destination)?
        } else {
            let file = File::create_new(&destination)?;
            ensure!(
                copy_digest(source, &file)? == digest,
                "input changed while publishing the snapshot"
            );
            file
        };
        file.sync_all()?;
    }
    Ok(Part {
        sha256: digest.to_owned(),
        bytes: destination.metadata()?.len(),
    })
}

#[test]
fn publication_preserves_bytes_and_shares_only_owned_inputs() -> Result<()> {
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt;
    let d = tempfile::tempdir()?;
    let src = d.path().join("verified");
    fs::write(&src, b"verified")?;
    let key = hash(b"verified");
    for (name, owned) in [("consumed", true), ("retained", false)] {
        let out = d.path().join(name);
        fs::create_dir(&out)?;
        place_verified(&src, &out, &key, owned)?;
        assert_eq!(fs::read(out.join(&key))?, b"verified");
        #[cfg(unix)]
        assert_eq!(
            src.metadata()?.ino() == out.join(&key).metadata()?.ino(),
            owned
        );
    }
    Ok(())
}

impl Archive {
    fn read(directory: &Path, expected: &str) -> Result<Self> {
        ensure!(
            valid_digest(expected),
            "invalid expected import snapshot identifier"
        );
        for child in ["parts", "objects"] {
            ensure!(
                fs::symlink_metadata(directory.join(child))?.is_dir(),
                "invalid snapshot directory {child}"
            );
        }
        let path = directory.join("manifest.json");
        ensure!(
            fs::symlink_metadata(&path)?.is_file(),
            "invalid import snapshot manifest"
        );
        let bytes = fs::read(path)?;
        ensure!(
            hash(&bytes) == expected,
            "import snapshot identity mismatch"
        );
        let manifest: Self = serde_json::from_slice(&bytes)?;
        ensure!(
            manifest.format == FORMAT
                && manifest.lean == LEAN_COMMIT
                && manifest.arch == std::env::consts::ARCH,
            "incompatible import snapshot"
        );
        Ok(manifest)
    }
}

impl PinnedImports {
    /// Publish verifier-owned inputs and certificates atomically below `parent/<returned digest>`.
    /// Store the returned identity with the trusted release, independently of the archive.
    pub fn publish_snapshot(&self, parent: &Path) -> Result<String> {
        self.publish_to(parent, false)
    }

    pub(crate) fn publish_owned(self, parent: &Path) -> Result<String> {
        self.publish_to(parent, self.plan._snapshots.is_some())
    }

    fn publish_to(&self, parent: &Path, private: bool) -> Result<String> {
        fs::create_dir_all(parent)?;
        let stage = tempfile::tempdir_in(parent)?;
        let parts = stage.path().join("parts");
        let objects = stage.path().join("objects");
        fs::create_dir(&parts)?;
        fs::create_dir(&objects)?;
        let mut entries = Vec::with_capacity(self.plan.nodes.len());
        for ((node, hashes), record) in self.plan.nodes.iter().zip(&self.digests).zip(&self.records)
        {
            let compiled = node
                .parts
                .iter()
                .zip(hashes)
                .map(|(src, digest)| place_verified(src, &parts, digest, private))
                .collect::<Result<_>>()?;
            let cert = place_verified(
                &self.objects().join(&record.object),
                &objects,
                &record.object,
                private,
            )?;
            ensure!(cert.bytes == record.bytes, "certificate length changed");
            entries.push(Entry {
                parts: compiled,
                imports: node.imports.clone(),
                record: record.clone(),
            });
        }
        let manifest = Archive {
            format: FORMAT.into(),
            lean: LEAN_COMMIT.into(),
            arch: std::env::consts::ARCH.into(),
            foundation_modules: self.plan.baseline.modules.clone(),
            foundation_identity: self.plan.baseline.identity.clone(),
            module_policy: self.plan.module_policy_id.clone(),
            targets: self.plan.targets.clone(),
            entries,
        };
        let bytes = serde_json::to_vec(&manifest)?;
        let key = hash(&bytes);
        let path = stage.path().join("manifest.json");
        {
            let mut file = File::create_new(&path)?;
            file.write_all(&bytes)?;
            file.sync_all()?;
        }
        let dest = parent.join(&key);
        if let Err(e) = fs::rename(stage.path(), &dest) {
            if !dest.is_dir() {
                return Err(e.into());
            }
            // A concurrent publisher won. Accept only a complete, identical publication.
            Self::validate_snapshot(&dest, &key)?;
        }
        Ok(key)
    }

    /// Hash all payloads after copying a snapshot onto a new trusted volume. Keep the
    /// directory immutable from this check until its last consumer has exited.
    pub fn validate_snapshot(directory: &Path, expected: &str) -> Result<()> {
        let manifest = Archive::read(directory, expected)?;
        let mut checked = BTreeSet::new();
        for entry in &manifest.entries {
            for (dir, key, bytes) in entry
                .parts
                .iter()
                .map(|p| ("parts", p.sha256.as_str(), p.bytes))
                .chain(std::iter::once((
                    "objects",
                    entry.record.object.as_str(),
                    entry.record.bytes,
                )))
            {
                let file = file_in(&directory.join(dir), key, bytes)?;
                if checked.insert(file.clone()) {
                    ensure!(
                        copy_digest(&file, io::sink())? == key,
                        "import snapshot payload digest mismatch"
                    );
                }
            }
        }
        Ok(())
    }

    pub(crate) fn open_archive(
        directory: &Path,
        expected: &str,
        store: &Store,
        sysroot: &Path,
        program: &Path,
        baseline: &Baseline,
        kernel: crate::Kernel,
    ) -> Result<Self> {
        let start = Instant::now();
        let directory = directory.canonicalize()?;
        let archive = Archive::read(&directory, expected)?;
        let (worker, caps) = worker_path(Some(program))?;
        kernel.require(caps.independent_kernel)?;
        ensure!(
            caps.queries == 2
                && caps.pinned == 1
                && caps.module_policy_id == archive.module_policy
                && baseline.modules == archive.foundation_modules
                && baseline.identity == archive.foundation_identity,
            "snapshot and session authorities differ"
        );
        let objects = directory.join("objects");
        let parts = directory.join("parts");
        let mut nodes = Vec::new();
        let mut by_name = BTreeMap::new();
        let mut digests = Vec::new();
        let mut records = Vec::new();
        let mut modules = Vec::new();
        for entry in archive.entries {
            let r = entry.record;
            ensure!(
                r.format == 1
                    && !by_name.contains_key(&r.module)
                    && matches!(entry.parts.len(), 1 | 3),
                "invalid snapshot record"
            );
            file_in(&objects, &r.object, r.bytes)?;
            let bindings = entry
                .parts
                .iter()
                .map(|p| file_in(&parts, &p.sha256, p.bytes))
                .collect::<Result<_>>()?;
            let hashes: Vec<_> = entry.parts.into_iter().map(|p| p.sha256).collect();
            let node = compose_node(
                r.module.clone(),
                bindings,
                &hashes,
                entry.imports,
                (kernel, baseline),
                &nodes,
                &by_name,
            )?;
            ensure!(
                node.key == r.key
                    && node
                        .direct
                        .iter()
                        .map(|&i| &nodes[i].key)
                        .eq(&r.dependencies),
                "snapshot module identity mismatch for {}",
                r.module
            );
            let mut report = module_report(&r.module, State::Reused, None);
            ensure!(
                r.hybrid.is_some() == (kernel == crate::Kernel::Hybrid),
                "snapshot replay policy mismatch"
            );
            report.hybrid = r.hybrid.clone();
            report.key = Some(r.key.clone());
            by_name.insert(r.module.clone(), nodes.len());
            modules.push(report);
            nodes.push(node);
            digests.push(hashes);
            records.push(r);
        }
        ensure!(
            !archive.targets.is_empty() && archive.targets.iter().all(|n| by_name.contains_key(n)),
            "snapshot contains no matching roots"
        );
        let report = Report {
            kernel: (kernel == crate::Kernel::Hybrid).then_some(kernel),
            outcome: Outcome::Verified,
            targets: archive.targets.clone(),
            modules,
            timings_ms: Timings {
                total: elapsed(start),
                ..Timings::default()
            },
            reason: None,
        };
        let plan = Plan {
            kernel,
            targets: archive.targets,
            nodes,
            sysroot: sysroot.to_owned(),
            baseline: baseline.clone(),
            worker,
            policy: caps.policy,
            module_policy_id: caps.module_policy_id,
            queries: true,
            pinned: true,
            build_ms: 0,
            _snapshots: None,
        };
        Ok(Self {
            plan,
            store_root: store.root.clone(),
            by_name,
            digests,
            records,
            certificates: objects,
            report,
        })
    }
}
