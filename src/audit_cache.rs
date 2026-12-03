//! Optional declaration summaries shared by two flat, uniformly bound import views.
//! Exact-view records remain authoritative when proof selection or visibility differs.
use crate::store::{AuditSnapshot, Store, hash};
use anyhow::Result;
use serde_json::{Value, json};
use std::fs;
use std::path::PathBuf;
use tempfile::TempDir;

struct Pack {
    owner: String,
    key: String,
    snapshot: AuditSnapshot,
    output: PathBuf,
}

pub(crate) struct SharedAudits<'s> {
    store: &'s Store,
    _staging: TempDir,
    packs: Vec<Pack>,
}

impl<'s> SharedAudits<'s> {
    pub fn open<'a>(
        store: &'s Store,
        foundation: &str,
        external: &[String],
        owners: impl Iterator<Item = (&'a str, &'a str)>,
    ) -> Result<Self> {
        let staging = tempfile::tempdir_in(store.root.join("staging"))?;
        let mut packs = Vec::new();
        for (owner, source) in std::iter::once(("", "")).chain(owners) {
            let key = hash(&serde_json::to_vec(&(
                "leck.audit.owner.v1",
                foundation,
                external,
                owner,
                source,
            ))?);
            let snapshot = store.audit_snapshot(&key, "owner-audit");
            let output = staging.path().join(&key);
            packs.push(Pack {
                owner: owner.to_owned(),
                key,
                snapshot,
                output,
            });
        }
        Ok(Self {
            store,
            _staging: staging,
            packs,
        })
    }

    pub fn paths(&self) -> Vec<Value> {
        self.packs
            .iter()
            .map(|p| {
                json!([p.owner, {
                    "input": p.snapshot.input, "output": p.output
                }])
            })
            .collect()
    }

    pub fn commit(self) -> Result<u64> {
        let mut waited = 0;
        for pack in self.packs {
            if !pack.output.is_file() {
                continue;
            }
            let stage = self.store.temporary()?;
            fs::copy(&pack.output, stage.path())?;
            waited += self
                .store
                .commit_audit(stage, "owner-audit", &pack.key, pack.snapshot)?;
        }
        Ok(waited)
    }
}
