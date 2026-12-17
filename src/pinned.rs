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

    /// Keep the original dependency order. A small suffix may come from the
    /// writable store, but only after the exact same checks as an ordinary hit.
    pub(crate) fn target(
        &self,
        inputs: &PreparedModules,
        worker: &mut Worker,
    ) -> Result<Option<PinnedTarget>> {
        let name = inputs.targets.first().context("missing target")?;
        let declared = declared_bindings(&inputs.modules)?;
        let binding = declared
            .get(name.as_str())
            .context("missing prepared target binding")?;
        if self.by_name.contains_key(name) {
            return Ok(None);
        }
        let scratch = tempfile::tempdir()?;
        let target = self.header(binding, scratch.path(), worker)?;
        let mut stack = vec![target];
        let mut suffix: Vec<Header<'_>> = Vec::new();
        let mut order = Vec::new();
        let mut remap = vec![None; self.plan.nodes.len()];
        // Depth-first traversal mirrors inspect. Do not reorder a new module
        // past a pinned one: the order can determine which proof Lean selects.
        while let Some(current) = stack.last_mut() {
            let Some(position) = current.remaining.next() else {
                if stack.len() == 1 {
                    break;
                }
                // The first completed dependency must belong to the pin.
                if order.is_empty() {
                    return Ok(None);
                }
                suffix.push(stack.pop().unwrap());
                continue;
            };
            let import = &current.imports[position].module;
            if current.trusted.contains(import) {
                continue;
            }
            let Some(&index) = self.by_name.get(import) else {
                let Some(&extra) = declared.get(import.as_str()) else {
                    return Ok(None);
                };
                if suffix.iter().any(|m| m.binding.name == extra.name) {
                    continue;
                }
                if stack.iter().any(|m| m.binding.name == extra.name) {
                    return Ok(None);
                }
                let next = stack.len() + suffix.len();
                if next == 1 {
                    // Each extra header needs a process. For larger or disjoint
                    // manifests, use the ordinary resolver before starting any.
                    let mut matched = false;
                    let mut extras = 0;
                    for b in &inputs.modules {
                        if b.name == *name {
                            continue;
                        }
                        if let Some(&i) = self.by_name.get(&b.name) {
                            matched |= b.sha256 == self.digests[i];
                        } else {
                            extras += 1;
                            if extras > 2 {
                                return Ok(None);
                            }
                        }
                    }
                    if !matched {
                        return Ok(None);
                    }
                }
                let dir = scratch.path().join(next.to_string());
                fs::create_dir(&dir)?;
                stack.push(self.header(extra, &dir, worker)?);
                continue;
            };
            if !suffix.is_empty() && remap[index].is_none() {
                return Ok(None);
            }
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
        let pinned = order.len();
        let mut indices = BTreeMap::new();
        let mut nodes = Vec::with_capacity(pinned + suffix.len() + 1);
        let mut done = Vec::with_capacity(pinned + suffix.len());
        for i in order {
            let mut node = self.plan.nodes[i].clone();
            for d in node.direct.iter_mut().chain(&mut node.closure) {
                *d = remap[*d].context("non-closed pinned import set")?;
            }
            indices.insert(node.name.clone(), nodes.len());
            let mut report = module_report(&node.name, State::Reused, None);
            report.key = Some(node.key.clone());
            done.push((report, Some(self.records[i].clone())));
            nodes.push(node);
        }
        let store = Store {
            root: self.store_root.clone(),
        };
        for header in suffix {
            let node = compose_node(
                header.binding.name.clone(),
                header.parts,
                &header.binding.sha256,
                header.imports,
                (self.plan.kernel, &self.plan.baseline),
                &nodes,
                &indices,
            )?;
            indices.insert(node.name.clone(), nodes.len());
            nodes.push(node);
        }
        for node in &nodes[pinned..] {
            let direct = node
                .direct
                .iter()
                .map(|&i| nodes[i].key.clone())
                .collect::<Vec<_>>();
            let Ok(Some(record)) = store.lookup(&node.key, &node.name, &direct) else {
                break;
            };
            let mut report = module_report(&node.name, State::Reused, None);
            report.key = Some(node.key.clone());
            done.push((report, Some(record)));
        }
        let header = stack.pop().context("missing target header")?;
        let target = compose_node(
            name.clone(),
            header.parts,
            &binding.sha256,
            header.imports,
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
        let (done, pinned) = if done.len() == nodes.len() {
            (Some(done), pinned)
        } else {
            // We already know the ordered graph. For ordinary dispatch, take
            // fresh copies of the prefix too: the caller's files must still
            // match the digests from which we derived these edges and keys.
            for (i, node) in nodes[..pinned].iter_mut().enumerate() {
                let dir = scratch.path().join(format!("prefix-{i}"));
                fs::create_dir(&dir)?;
                node.parts = snapshot_target(declared[node.name.as_str()], &dir)?;
            }
            (None, 0)
        };
        nodes.push(target);
        Ok(Some(PinnedTarget {
            plan: Plan {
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
            pinned,
        }))
    }

    fn header<'a>(
        &self,
        binding: &'a Binding,
        directory: &Path,
        worker: &mut Worker,
    ) -> Result<Header<'a>> {
        let name = &binding.name;
        let parts = snapshot_target(binding, directory)?;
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
        Ok(Header {
            binding,
            parts,
            remaining: 0..imports.len(),
            imports,
            trusted,
        })
    }
}

struct Header<'a> {
    binding: &'a Binding,
    parts: Vec<PathBuf>,
    imports: Vec<Import>,
    trusted: BTreeSet<String>,
    remaining: std::ops::Range<usize>,
}

pub(crate) struct PinnedTarget {
    pub plan: Plan,
    pub done: Option<Vec<Completed>>,
    pub pinned: usize,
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
