use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use tempfile::NamedTempFile;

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
}

pub(crate) struct Store {
    pub root: PathBuf,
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

    pub fn lock(&self, key: &str) -> Result<File> {
        let f = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(self.root.join("locks").join(key))?;
        f.lock().context("locking the verification record")?;
        Ok(f)
    }

    pub fn lookup(&self, key: &str, name: &str, dependencies: &[String]) -> Result<Option<Record>> {
        let f = match File::open(self.path(key)) {
            Ok(f) => f,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.into()),
        };
        let r: Record = serde_json::from_reader(f).context("invalid verification record")?;
        ensure!(
            r.format == 1
                && r.key == key
                && r.module == name
                && r.dependencies == dependencies
                && valid_digest(&r.object),
            "record identity mismatch"
        );
        let path = self.object(&r.object);
        ensure!(
            fs::metadata(&path)?.len() == r.bytes && copy_digest(&path, io::sink())? == r.object,
            "certificate digest mismatch"
        );
        Ok(Some(r))
    }

    pub fn temporary(&self) -> Result<NamedTempFile> {
        Ok(NamedTempFile::new_in(self.root.join("staging"))?)
    }

    pub fn publish(
        &self,
        source: NamedTempFile,
        name: &str,
        key: &str,
        dependencies: Vec<String>,
    ) -> Result<Record> {
        let produced = File::open(source.path())?;
        let size = produced.metadata()?.len();
        ensure!(size > 0, "worker did not produce a certificate");
        let digest = copy_digest(source.path(), io::sink())?;
        let dest = self.object(&digest);
        produced.sync_all()?;
        // Identical object names denote identical bytes. Atomic replacement also repairs a damaged object.
        source.persist(&dest)?;
        let record = Record {
            format: 1,
            module: name.to_owned(),
            key: key.to_owned(),
            object: digest,
            bytes: size,
            dependencies,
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
    serde_json::to_writer(&mut f, record)?;
    writeln!(f)?;
    f.as_file().sync_all()?;
    f.persist(path)?;
    Ok(())
}
