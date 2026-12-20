use crate::model::{Baseline, Binding, Inputs, VerifyRequest};
use crate::process::{self, LEAN_COMMIT};
use crate::store::{copy_digest, hash, valid_digest};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;
use tempfile::TempDir;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Import {
    pub module: String,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

#[derive(Debug, Deserialize)]
struct Scanned {
    name: String,
    parts: Vec<PathBuf>,
    imports: Vec<Import>,
}

#[derive(Clone)]
pub(crate) struct Node {
    pub name: String,
    pub parts: Vec<PathBuf>,
    pub hashes: Vec<String>,
    pub imports: Vec<Import>,
    pub key: String,
    pub direct: Vec<usize>,
    pub closure: Vec<usize>,
    pub external: Vec<String>,
}

pub(crate) struct Plan {
    pub kernel: crate::Kernel,
    pub targets: Vec<String>,
    pub nodes: Vec<Node>,
    pub sysroot: PathBuf,
    pub baseline: Baseline,
    pub worker: PathBuf,
    pub policy: bool,
    pub module_policy_id: Option<String>,
    pub queries: bool,
    pub pinned: bool,
    pub build_ms: u64,
    pub(crate) _snapshots: Option<TempDir>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Workspace {
    targets: Vec<String>,
    search_path: Vec<PathBuf>,
    sysroot: PathBuf,
    githash: String,
}

pub(crate) fn elapsed(start: Instant) -> u64 {
    start.elapsed().as_millis() as u64
}

fn lake(dir: &Path, args: &[String]) -> Result<Vec<u8>> {
    process::output(Command::new("lake").current_dir(dir).args(args), None)
        .with_context(|| format!("lake {}", args.join(" ")))
}

impl Plan {
    pub(crate) fn resolve_in(
        req: &VerifyRequest,
        selected: Option<&Path>,
        staging: Option<&Path>,
        kernel: crate::Kernel,
    ) -> Result<Self> {
        ensure!(
            req.jobs > 0 && req.threads_per_module > 0,
            "parallelism limits must be positive"
        );
        let probe = process::worker_path(req.worker.as_deref())?;
        Self::resolve_with_worker(req, selected, staging, kernel, probe)
    }

    pub(crate) fn resolve_with_worker(
        req: &VerifyRequest,
        selected: Option<&Path>,
        staging: Option<&Path>,
        kernel: crate::Kernel,
        (worker, capabilities): (PathBuf, process::Capabilities),
    ) -> Result<Self> {
        kernel.require(capabilities.independent_kernel)?;
        let mut build_ms = 0;
        let (mut ws, baseline, bindings, strict) = match &req.inputs {
            Inputs::LakeProject {
                directory,
                target,
                no_build,
            } => {
                let selected = process::output(
                    Command::new("lean").current_dir(directory).arg("--githash"),
                    None,
                )?;
                ensure!(
                    std::str::from_utf8(&selected)?.trim() == LEAN_COMMIT,
                    "project uses an incompatible Lean toolchain in {}",
                    directory.display()
                );
                let mut args = vec![
                    "env".to_owned(),
                    worker.to_str().context("non-UTF-8 worker path")?.to_owned(),
                    "workspace".into(),
                ];
                if let Some(t) = target {
                    args.push(t.clone());
                }
                let ws: Workspace = serde_json::from_slice(&lake(directory, &args)?)
                    .context("invalid Lake workspace result")?;
                ensure!(
                    target.is_some() || req.output.is_none(),
                    "-o requires an explicit module or source file"
                );
                let started = Instant::now();
                if !ws.targets.is_empty() {
                    let mut args = Vec::new();
                    if *no_build {
                        args.push("--no-build".into());
                    }
                    args.push("build".into());
                    args.extend(ws.targets.iter().map(|m| format!("+{m}:olean")));
                    lake(directory, &args)?;
                }
                build_ms = elapsed(started);
                (ws, Baseline::default(), Vec::new(), false)
            }
            Inputs::PreparedModules(input) => {
                let sysroot = match selected {
                    Some(root) => root.to_path_buf(),
                    None => {
                        let prefix =
                            process::output(Command::new("lean").arg("--print-prefix"), None)?;
                        PathBuf::from(std::str::from_utf8(&prefix)?.trim())
                    }
                };
                let compiler = sysroot.join("bin/lean");
                let ws = Workspace {
                    targets: input.targets.clone(),
                    search_path: Vec::new(),
                    sysroot,
                    githash: String::from_utf8(process::output(
                        Command::new(compiler).arg("--githash"),
                        None,
                    )?)?
                    .trim()
                    .to_owned(),
                };
                (ws, input.baseline.clone(), input.modules.clone(), true)
            }
        };
        ensure!(
            ws.githash == LEAN_COMMIT,
            "project uses incompatible Lean toolchain {}",
            ws.githash
        );
        // A Lake workspace reports the worker's hash, so also check the selected
        // compiler. Prepared inputs already obtained ws.githash from that binary.
        if matches!(req.inputs, Inputs::LakeProject { .. }) {
            let actual = process::output(
                Command::new(ws.sysroot.join("bin/lean")).arg("--githash"),
                None,
            )?;
            ensure!(
                std::str::from_utf8(&actual)?.trim() == LEAN_COMMIT,
                "selected Lake toolchain is incompatible"
            );
        }
        ensure!(
            baseline.search_path.is_empty() || !baseline.modules.is_empty(),
            "a baseline search path requires explicit trusted foundation modules"
        );
        ensure!(
            baseline.modules.is_empty() || baseline.identity.as_deref().is_some_and(valid_digest),
            "an explicit trusted foundation requires its host-validated SHA-256 identity"
        );
        ws.targets.sort();
        ws.targets.dedup();
        ensure!(
            !ws.targets.is_empty(),
            "no checkable modules in the selected package"
        );
        ensure!(
            req.output.is_none() || ws.targets.len() == 1,
            "-o requires one target"
        );
        let declared = declared_bindings(&bindings)?;
        let scan = json!({"targets":ws.targets,"searchPath":ws.search_path,"basePath":baseline.search_path,
            "foundation":baseline.modules,"sysroot":ws.sysroot,"bindings":bindings,"strict":strict});
        let raw = process::output(
            Command::new(&worker).arg("inspect"),
            Some(&serde_json::to_vec(&scan)?),
        )?;
        let scanned: Vec<Scanned> =
            serde_json::from_slice(&raw).context("invalid compiled module graph")?;
        let snapshots = match staging {
            Some(directory) => tempfile::tempdir_in(directory)?,
            None => tempfile::tempdir()?,
        };
        let nodes = make_nodes(scanned, (kernel, &baseline), &declared, &snapshots)?;
        ensure!(
            ws.targets
                .iter()
                .all(|m| nodes.iter().any(|n| &n.name == m)),
            "inspection omitted a target"
        );
        Ok(Self {
            kernel,
            targets: ws.targets,
            nodes,
            sysroot: ws.sysroot,
            baseline,
            worker,
            policy: capabilities.policy,
            module_policy_id: capabilities.module_policy_id,
            queries: capabilities.queries == 2,
            pinned: capabilities.pinned == 1,
            build_ms,
            _snapshots: Some(snapshots),
        })
    }
}

fn make_nodes(
    graph: Vec<Scanned>,
    authority: (crate::Kernel, &Baseline),
    declared: &BTreeMap<&str, &Binding>,
    scratch: &TempDir,
) -> Result<Vec<Node>> {
    let all: BTreeSet<_> = graph.iter().map(|n| n.name.clone()).collect();
    ensure!(all.len() == graph.len(), "duplicate module in import graph");
    let mut indices = BTreeMap::new();
    let mut nodes: Vec<Node> = Vec::new();
    for (i, src) in graph.into_iter().enumerate() {
        let dir = scratch.path().join(i.to_string());
        fs::create_dir(&dir)?;
        let mut parts = Vec::new();
        let mut hashes = Vec::new();
        for (j, path) in src.parts.iter().enumerate() {
            let dest = dir.join(format!("part-{j}"));
            hashes.push(copy_digest(path, File::create(&dest)?)?);
            parts.push(dest);
        }
        if let Some(b) = declared.get(src.name.as_str()) {
            ensure!(
                hashes == b.sha256,
                "compiled input digest mismatch for {}",
                src.name
            );
        }
        for imp in &src.imports {
            if all.contains(&imp.module) && !indices.contains_key(&imp.module) {
                bail!("cycle or out-of-order dependency {}", imp.module);
            }
        }
        let node = compose_node(
            src.name,
            parts,
            &hashes,
            src.imports,
            authority,
            &nodes,
            &indices,
        )?;
        indices.insert(node.name.clone(), i);
        nodes.push(node);
    }
    Ok(nodes)
}

pub(crate) fn declared_bindings(bindings: &[Binding]) -> Result<BTreeMap<&str, &Binding>> {
    let mut result = BTreeMap::new();
    for b in bindings {
        ensure!(
            result.insert(b.name.as_str(), b).is_none(),
            "duplicate prepared binding {}",
            b.name
        );
        ensure!(
            !b.sha256.is_empty() && b.sha256.iter().all(|d| valid_digest(d)),
            "invalid part digests for {}",
            b.name
        );
    }
    Ok(result)
}

/// Derive the same ordered closure and replay identity for ordinary and pinned inputs.
pub(crate) fn compose_node(
    name: String,
    parts: Vec<PathBuf>,
    hashes: &[String],
    imports: Vec<Import>,
    authority: (crate::Kernel, &Baseline),
    nodes: &[Node],
    indices: &BTreeMap<String, usize>,
) -> Result<Node> {
    let mut direct = Vec::new();
    let mut seen = BTreeSet::new();
    let mut closure = Vec::new();
    let mut external = BTreeSet::new();
    let mut edges = Vec::new();
    for imp in &imports {
        if let Some(&d) = indices.get(&imp.module) {
            direct.push(d);
            for &ancestor in nodes[d].closure.iter().chain(std::iter::once(&d)) {
                if seen.insert(ancestor) {
                    closure.push(ancestor);
                }
            }
            external.extend(nodes[d].external.iter().cloned());
            edges.push((imp, Some(&nodes[d].key)));
        } else {
            external.insert(imp.module.clone());
            edges.push((imp, None));
        }
    }
    let (kernel, base) = authority;
    let key = hash(&serde_json::to_vec(&(
        kernel.schema(),
        LEAN_COMMIT,
        std::env::consts::ARCH,
        &base.modules,
        &base.identity,
        &name,
        hashes,
        &edges,
    ))?);
    Ok(Node {
        name,
        parts,
        hashes: hashes.to_vec(),
        imports,
        key,
        direct,
        closure,
        external: external.into_iter().collect(),
    })
}
