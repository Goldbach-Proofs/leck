//! Optional declaration summaries shared by two flat, uniformly bound import views.
//! Exact-view records remain authoritative when proof selection or visibility differs.
use crate::store::{Store, hash};
use anyhow::Result;
use serde_json::{Value, json};
use std::fs;
use std::path::PathBuf;
use tempfile::TempDir;

struct Pack {
    owner: String,
    key: String,
    previous: Option<String>,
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
            let previous = store
                .lookup(&key, "owner-audit", &[])
                .ok()
                .flatten()
                .map(|r| r.object);
            let output = staging.path().join(&key);
            packs.push(Pack {
                owner: owner.to_owned(),
                key,
                previous,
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
                    "input": p.previous.as_ref().map(|d| self.store.object(d)), "output": p.output
                }])
            })
            .collect()
    }

    pub fn commit(self) -> Result<()> {
        for pack in self.packs {
            if !pack.output.is_file() {
                continue;
            }
            let _lock = self.store.lock(&pack.key)?;
            let current = self
                .store
                .lookup(&pack.key, "owner-audit", &[])
                .ok()
                .flatten()
                .map(|r| r.object);
            // A competing writer has published complete facts. Keep its additions. A later
            // query can fill any missing declaration without changing a verification verdict.
            if current != pack.previous {
                continue;
            }
            let stage = self.store.temporary()?;
            fs::copy(&pack.output, stage.path())?;
            self.store
                .publish(stage, "owner-audit", &pack.key, vec![])?;
        }
        Ok(())
    }
}
