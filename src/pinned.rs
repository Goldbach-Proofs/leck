//! A controller can bind a resident session to verifier-owned copies of a prepared import DAG.
mod archive;
use crate::model::{Binding, Outcome, PreparedModules, Report, State, VerifyRequest};
use crate::prepare::{Import, Plan, compose_node, declared_bindings, elapsed};
use crate::process::{Dependency, Worker};
use crate::store::{Record, Store, copy_digest};
use crate::{Completed, dispatch, finish_report, module_report};
use anyhow::{Context, Result, ensure};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

pub(crate) fn incomplete(error: anyhow::Error) -> Box<Report> {
    Box::new(Report::incomplete(format!("{error:#}")))
}

/// An immutable set of verified imports. It owns the compiled inputs and independent
/// copies of their verified certificates until the handle is dropped.
pub struct PinnedImports {
    pub(crate) plan: Plan,
    pub(crate) store_root: PathBuf,
    by_name: BTreeMap<String, usize>,
    digests: Vec<Vec<String>>,
    records: Vec<Record>,
    certificates: PathBuf,
    report: Report,
}

impl PinnedImports {
    pub fn report(&self) -> &Report {
        &self.report
    }

    pub(crate) fn objects(&self) -> &Path {
        &self.certificates
    }

    pub(crate) fn warm(&self, worker: &mut Worker) -> Result<usize> {
        let mut external = BTreeSet::new();
        let deps: Vec<_> = self
            .plan
            .nodes
            .iter()
            .zip(&self.records)
            .map(|(node, record)| {
                external.extend(node.external.iter());
                Dependency {
                    name: node.name.clone(),
                    key: node.key.clone(),
                    parts: node.parts.clone(),
                    object: self.objects().join(&record.object),
                }
            })
            .collect();
        let reply = worker.request(&json!({"warmImports":{"deps":deps,"external":external}}))?;
        ensure!(
            reply.state == "warmed",
            "failed to warm verified imports: {}",
            reply.reason.as_deref().unwrap_or("invalid worker reply")
        );
        let prefix = reply
            .fields
            .get("prefix")
            .and_then(serde_json::Value::as_u64)
            .context("missing warmed prefix length")?;
        usize::try_from(prefix).context("invalid warmed prefix length")
    }

    pub(crate) fn issue(
        req: &VerifyRequest,
        inputs: &PreparedModules,
        mut plan: Plan,
        store: &Store,
        start: Instant,
    ) -> Result<Self, Box<Report>> {
        let prepared = elapsed(start);
        let verify = Instant::now();
        // These roots are dependencies of future targets. A submission policy must never
        // see an import as a submitted theorem, even when that import is the pinned root.
        let roots = std::mem::take(&mut plan.targets);
        let done = dispatch(req, &plan, store, None).map_err(incomplete)?;
        plan.targets = roots;
        let report =
            finish_report(req, &plan, done.clone(), start, prepared, verify).map_err(incomplete)?;
        if report.outcome != Outcome::Verified {
            return Err(Box::new(report));
        }
        Self::snapshot(inputs, plan, store, done, report, start).map_err(incomplete)
    }

    fn snapshot(
        inputs: &PreparedModules,
        plan: Plan,
        store: &Store,
        done: Vec<Completed>,
        mut report: Report,
        start: Instant,
    ) -> Result<Self> {
        let declarations = declared_bindings(&inputs.modules)?;
        let certificates = plan
            ._snapshots
            .as_ref()
            .context("missing private inputs")?
            .path()
            .join("certificates");
        fs::create_dir(&certificates)?;
        let mut by_name = BTreeMap::new();
        let mut digests = Vec::new();
        let mut records = Vec::new();
        for (index, (node, (_, record))) in plan.nodes.iter().zip(done).enumerate() {
            let record = record.context("missing import verification record")?;
            let dest = certificates.join(&record.object);
            if !dest.exists() {
                let digest = copy_digest(&store.object(&record.object), File::create(&dest)?)?;
                ensure!(
                    digest == record.object,
                    "certificate changed while pinning {}",
                    node.name
                );
            }
            by_name.insert(node.name.clone(), index);
            digests.push(
                declarations
                    .get(node.name.as_str())
                    .context("missing prepared import")?
                    .sha256
                    .clone(),
            );
            records.push(record);
        }
        report.timings_ms.total = elapsed(start);
        Ok(Self {
            plan,
            store_root: store.root.clone(),
            by_name,
            digests,
            records,
            certificates,
            report,
        })
    }

    /// A changed binding or an import outside this set must go through ordinary resolution.
    pub(crate) fn target(
        &self,
        inputs: &PreparedModules,
        worker: &mut Worker,
    ) -> Result<Option<(Plan, Vec<Completed>)>> {
        let name = inputs.targets.first().context("missing target")?;
        let declared = declared_bindings(&inputs.modules)?;
        let binding = declared
            .get(name.as_str())
            .context("missing prepared target binding")?;
        if self.by_name.contains_key(name) {
            return Ok(None);
        }
        let scratch = tempfile::tempdir()?;
        let parts = snapshot_target(binding, scratch.path())?;
        let imports: Vec<Import> = serde_json::from_slice(&crate::process::output(
            Command::new(&self.plan.worker).arg("target-header"),
            Some(&serde_json::to_vec(&parts)?),
        )?)?;
        let header = worker.request(&json!({"classifyImports":{"name":name,"imports":imports}}))?;
        ensure!(
            header.state == "classified",
            "target inspection failed: {}",
            header.reason.as_deref().unwrap_or("invalid worker reply")
        );
        let trusted: BTreeSet<String> = serde_json::from_value(
            header
                .fields
                .get("trusted")
                .context("missing trusted import classifications")?
                .clone(),
        )?;
        let mut order = Vec::new();
        let mut remap = vec![None; self.plan.nodes.len()];
        for import in &imports {
            if trusted.contains(&import.module) {
                continue;
            }
            let Some(&index) = self.by_name.get(&import.module) else {
                return Ok(None);
            };
            for &i in self.plan.nodes[index]
                .closure
                .iter()
                .chain(std::iter::once(&index))
            {
                if remap[i].is_some() {
                    continue;
                }
                let node = &self.plan.nodes[i];
                if declared
                    .get(node.name.as_str())
                    .is_none_or(|b| b.sha256 != self.digests[i])
                {
                    return Ok(None);
                }
                remap[i] = Some(order.len());
                order.push(i);
            }
        }
        let mut indices = BTreeMap::new();
        let mut nodes = Vec::with_capacity(order.len() + 1);
        let mut done = Vec::with_capacity(order.len() + 1);
        for i in order {
            let mut node = self.plan.nodes[i].clone();
            for d in node.direct.iter_mut().chain(&mut node.closure) {
                *d = remap[*d].context("non-closed pinned import set")?;
            }
            indices.insert(node.name.clone(), nodes.len());
            let mut report = module_report(&node.name, State::Reused, None);
            report.key = Some(node.key.clone());
            report.hybrid = self.records[i].hybrid.clone();
            done.push((report, Some(self.records[i].clone())));
            nodes.push(node);
        }
        let target = compose_node(
            name.clone(),
            parts,
            &binding.sha256,
            imports,
            (self.plan.kernel, &self.plan.baseline),
            &nodes,
            &indices,
        )?;
        for external in &target.external {
            ensure!(
                !declared.contains_key(external.as_str()),
                "binding shadows trusted module {external}"
            );
        }
        nodes.push(target);
        Ok(Some((
            Plan {
                kernel: self.plan.kernel,
                targets: vec![name.clone()],
                nodes,
                sysroot: self.plan.sysroot.clone(),
                baseline: self.plan.baseline.clone(),
                worker: self.plan.worker.clone(),
                policy: self.plan.policy,
                module_policy_id: self.plan.module_policy_id.clone(),
                queries: self.plan.queries,
                pinned: self.plan.pinned,
                build_ms: 0,
                _snapshots: Some(scratch),
            },
            done,
        )))
    }
}

fn snapshot_target(binding: &Binding, directory: &Path) -> Result<Vec<PathBuf>> {
    let suffixes: &[&str] = match binding.sha256.len() {
        1 => &[""],
        3 => &["", ".server", ".private"],
        _ => anyhow::bail!("expected one or three compiled target parts"),
    };
    let base = fs::canonicalize(&binding.path)?;
    let mut parts = Vec::new();
    for (i, (suffix, expected)) in suffixes.iter().zip(&binding.sha256).enumerate() {
        let mut path = base.as_os_str().to_owned();
        path.push(suffix);
        let dest = directory.join(format!("part-{i}"));
        let actual = copy_digest(Path::new(&path), File::create(&dest)?)?;
        ensure!(
            actual == *expected,
            "compiled input digest mismatch for {}",
            binding.name
        );
        parts.push(dest);
    }
    Ok(parts)
}
