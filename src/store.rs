use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;
use tempfile::{NamedTempFile, TempPath};

pub(crate) fn valid_digest(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}

pub(crate) fn hash(data: &[u8]) -> String {
    format!("{:x}", Sha256::digest(data))
}

pub(crate) fn copy_digest(from: &Path, mut out: impl Write) -> Result<String> {
    let mut src =
        BufReader::new(File::open(from).with_context(|| format!("opening {}", from.display()))?);
    let mut h = Sha256::new();
    let mut buf = [0; 65536];
    loop {
        let n = src.read(&mut buf)?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
        out.write_all(&buf[..n])?;
    }
    Ok(format!("{:x}", h.finalize()))
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub(crate) struct Record {
    pub format: u32,
    pub module: String,
    pub key: String,
    pub object: String,
    pub bytes: u64,
    pub dependencies: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hybrid: Option<crate::HybridReplay>,
}

pub(crate) struct Store {
    pub root: PathBuf,
}

pub(crate) struct KeyLock {
    _file: File,
    pub wait_ms: u64,
}

pub(crate) enum Claim {
    Hit(Record, u64),
    Build(KeyLock, Option<String>),
}

pub(crate) struct PreparedObject {
    file: TempPath,
    digest: String,
    size: u64,
}

/// Metadata observed before a query. A damaged object is a miss, but its index
/// identity is retained so another writer's repair cannot be overwritten.
pub(crate) struct AuditSnapshot {
    previous: Option<String>,
    pub input: Option<PathBuf>,
}
impl Store {
    pub fn open(path: &Path) -> Result<Self> {
        for dir in ["objects", "records", "locks", "staging"] {
            fs::create_dir_all(path.join(dir))
                .with_context(|| format!("creating cache in {}", path.display()))?;
        }
        Ok(Self {
            root: fs::canonicalize(path)?,
        })
    }

    pub fn object(&self, digest: &str) -> PathBuf {
        self.root.join("objects").join(digest)
    }
    pub fn path(&self, key: &str) -> PathBuf {
        self.root.join("records").join(format!("{key}.leck"))
    }

    pub fn lock(&self, key: &str) -> Result<KeyLock> {
        let f = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(self.root.join("locks").join(key))?;
        let start = Instant::now();
        f.lock().context("locking the verification record")?;
        Ok(KeyLock {
            _file: f,
            wait_ms: crate::prepare::elapsed(start),
        })
    }

    pub fn lookup(&self, key: &str, name: &str, dependencies: &[String]) -> Result<Option<Record>> {
        let record = self.read_record(key, name, dependencies)?;
        if let Some(r) = &record {
            self.validate_object(r)?;
        }
        Ok(record)
    }

    fn read_record(
        &self,
        key: &str,
        name: &str,
        dependencies: &[String],
    ) -> Result<Option<Record>> {
        let f = match File::open(self.path(key)) {
            Ok(f) => f,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.into()),
        };
        let r: Record =
            serde_json::from_reader(BufReader::new(f)).context("invalid verification record")?;
        ensure!(
            r.format == 1
                && r.key == key
                && r.module == name
                && r.dependencies == dependencies
                && valid_digest(&r.object),
            "record identity mismatch"
        );
        Ok(Some(r))
    }

    fn validate_object(&self, r: &Record) -> Result<()> {
        let path = self.object(&r.object);
        ensure!(
            fs::metadata(&path)?.len() == r.bytes && copy_digest(&path, io::sink())? == r.object,
            "certificate digest mismatch"
        );
        Ok(())
    }

    /// Hot readers need no lock. A cold writer owns only this exact input key.
    pub fn claim(&self, key: &str, name: &str, deps: &[String]) -> Result<Claim> {
        if let Ok(Some(record)) = self.lookup(key, name, deps) {
            return Ok(Claim::Hit(record, 0));
        }
        let lock = self.lock(key)?;
        Ok(match self.lookup(key, name, deps) {
            Ok(Some(record)) => Claim::Hit(record, lock.wait_ms),
            Ok(None) => Claim::Build(lock, None),
            Err(e) => Claim::Build(lock, Some(format!("rebuilding unusable record: {e:#}"))),
        })
    }

    pub fn audit_snapshot(&self, key: &str, name: &str) -> AuditSnapshot {
        let record = self.read_record(key, name, &[]).ok().flatten();
        let input = record
            .as_ref()
            .filter(|r| self.validate_object(r).is_ok())
            .map(|r| self.object(&r.object));
        AuditSnapshot {
            previous: record.map(|r| r.object),
            input,
        }
    }

    /// Never replace a newer cumulative summary with facts derived from an older snapshot.
    pub fn commit_audit(
        &self,
        source: TempPath,
        name: &str,
        key: &str,
        snapshot: AuditSnapshot,
    ) -> Result<u64> {
        let object = self.prepare_object(source)?;
        let lock = self.lock(key)?;
        let current = self
            .read_record(key, name, &[])
            .ok()
            .flatten()
            .map(|r| r.object);
        if current == snapshot.previous {
            self.publish_prepared(object, name, key, vec![], None)?;
        }
        Ok(lock.wait_ms)
    }

    pub fn temporary(&self) -> Result<TempPath> {
        Ok(NamedTempFile::new_in(self.root.join("staging"))?.into_temp_path())
    }

    pub fn publish(
        &self,
        source: TempPath,
        name: &str,
        key: &str,
        dependencies: Vec<String>,
    ) -> Result<Record> {
        self.publish_prepared(self.prepare_object(source)?, name, key, dependencies, None)
    }

    pub fn prepare_object(&self, source: TempPath) -> Result<PreparedObject> {
        let size = fs::metadata(&source)?.len();
        ensure!(size > 0, "worker did not produce a certificate");
        let digest = copy_digest(&source, io::sink())?;
        OpenOptions::new().write(true).open(&source)?.sync_all()?;
        Ok(PreparedObject {
            file: source,
            digest,
            size,
        })
    }

    pub fn publish_prepared(
        &self,
        object: PreparedObject,
        name: &str,
        key: &str,
        dependencies: Vec<String>,
        hybrid: Option<crate::HybridReplay>,
    ) -> Result<Record> {
        let PreparedObject { file, digest, size } = object;
        let dest = self.object(&digest);
        // Identical object names denote identical bytes. Atomic replacement also repairs a damaged object.
        file.persist(&dest)?;
        sync_directory(&self.root.join("objects"))?;
        let record = Record {
            format: 1,
            module: name.to_owned(),
            key: key.to_owned(),
            object: digest,
            bytes: size,
            dependencies,
            hybrid,
        };
        write_record(&self.path(key), &record)?;
        Ok(record)
    }
}

pub(crate) fn write_record(path: &Path, record: &Record) -> Result<()> {
    let dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if !dir.is_dir() {
        bail!("output directory {} does not exist", dir.display());
    }
    let mut f = NamedTempFile::new_in(dir)?;
    {
        let mut out = io::BufWriter::new(&mut f);
        serde_json::to_writer(&mut out, record)?;
        writeln!(out)?;
        out.flush()?;
    }
    f.as_file().sync_all()?;
    f.persist(path)?;
    sync_directory(dir)?;
    Ok(())
}

fn sync_directory(dir: &Path) -> Result<()> {
    #[cfg(unix)]
    File::open(dir)?.sync_all()?;
    #[cfg(not(unix))]
    let _ = dir;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn records_bind_the_module_dependencies_and_object_bytes() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let store = Store::open(temp.path())?;
        let key = hash(b"input");
        let deps = vec![hash(b"predecessor")];
        let file = store.temporary()?;
        fs::write(&file, b"checked declarations")?;
        let record = store.publish(file, "Example", &key, deps.clone())?;
        assert_eq!(record.object, hash(b"checked declarations"));
        assert!(store.lookup(&key, "Example", &deps)?.is_some());
        assert!(store.lookup(&key, "Different", &deps).is_err());
        assert!(store.lookup(&key, "Example", &[]).is_err());
        fs::write(store.object(&record.object), b"different but same!!")?;
        assert!(store.lookup(&key, "Example", &deps).is_err());
        Ok(())
    }

    #[test]
    fn buffered_records_preserve_all_dependencies_and_reject_trailing_data() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let store = Store::open(temp.path())?;
        let key = hash(b"large manifest");
        let deps: Vec<_> = (0u32..512).map(|i| hash(&i.to_le_bytes())).collect();
        let file = store.temporary()?;
        fs::write(&file, b"checked declarations")?;
        let record = store.publish(file, "Example", &key, deps.clone())?;
        let path = store.path(&key);
        let mut expected = serde_json::to_vec(&record)?;
        expected.push(b'\n');
        assert_eq!(fs::read(&path)?, expected);
        assert_eq!(
            store.lookup(&key, "Example", &deps)?.unwrap().dependencies,
            deps
        );

        OpenOptions::new()
            .append(true)
            .open(path)?
            .write_all(b"{}")?;
        assert!(store.lookup(&key, "Example", &deps).is_err());
        Ok(())
    }

    #[test]
    fn stale_audit_writers_preserve_newer_facts_and_damaged_objects_can_be_repaired() -> Result<()>
    {
        let temp = tempfile::tempdir()?;
        let store = Store::open(temp.path())?;
        let key = hash(b"same import view");
        let commit = |snapshot, contents: &[u8]| -> Result<()> {
            let object = store.temporary()?;
            fs::write(&object, contents)?;
            store.commit_audit(object, "audit", &key, snapshot)?;
            Ok(())
        };
        let stale = store.audit_snapshot(&key, "audit");
        commit(store.audit_snapshot(&key, "audit"), b"winning facts")?;
        commit(stale, b"competing facts")?;
        let path = store.audit_snapshot(&key, "audit").input.unwrap();
        assert_eq!(fs::read(&path)?, b"winning facts");
        fs::write(&path, b"damaged")?;
        let damaged = store.audit_snapshot(&key, "audit");
        assert!(damaged.input.is_none());
        commit(damaged, b"repaired")?;
        assert_eq!(
            fs::read(store.audit_snapshot(&key, "audit").input.unwrap())?,
            b"repaired"
        );
        Ok(())
    }

    #[test]
    fn malformed_objects_cannot_escape_the_store() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let store = Store::open(temp.path())?;
        let key = hash(b"input");
        let record = Record {
            format: 1,
            module: "M".into(),
            key: key.clone(),
            object: "../outside".into(),
            bytes: 0,
            dependencies: vec![],
            hybrid: None,
        };
        write_record(&store.path(&key), &record)?;
        assert!(store.lookup(&key, "M", &[]).is_err());
        Ok(())
    }
}
