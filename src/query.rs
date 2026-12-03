//! Theorem inspection and goal matching in a retained, checked kernel environment.
use crate::prepare::{Plan, elapsed};
use crate::process::{self, Dependency, LEAN_COMMIT, Worker};
use crate::store::{Record, Store, hash};
use crate::{Baseline, Completed, Inputs, Job, Outcome, Report, State, VerifyRequest};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct GoalSource {
    format: u32,
    foundation: String,
    text: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct FrozenGoal {
    source: GoalSource,
    object: String,
}

/// Portable authoritative source, bound to the exact foundation in which it was elaborated.
#[derive(Debug, Clone)]
pub struct Goal {
    source: GoalSource,
    pub key: String,
    object: String,
    pub cache_hit: bool,
}
impl Goal {
    pub fn save(&self, path: &Path) -> Result<()> {
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut file = tempfile::NamedTempFile::new_in(dir)?;
        serde_json::to_writer(
            &mut file,
            &FrozenGoal {
                source: self.source.clone(),
                object: self.object.clone(),
            },
        )?;
        writeln!(file)?;
        file.as_file().sync_all()?;
        file.persist(path)?;
        Ok(())
    }
}

#[derive(Debug, Default, Serialize)]
pub struct AuditStats {
    pub visited: u64,
    pub hits: u64,
    pub cached: u64,
    pub shared: u64,
}
#[derive(Debug, Serialize)]
pub struct TheoremReport {
    #[serde(flatten)]
    pub verification: Report,
    pub module: String,
    pub theorem: String,
    pub stage: String,
    pub code: String,
    #[serde(rename = "type", skip_serializing_if = "Option::is_none")]
    pub ty: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub axioms: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub goal: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub matches_goal: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub goal_cache_hit: Option<bool>,
    pub audit: AuditStats,
    /// Worker intervals in milliseconds, with goal preparation measured by the caller.
    pub query_ms: std::collections::BTreeMap<String, u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub goal_references: Option<Vec<(String, String)>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub goal_axioms: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Value::is_null")]
    pub policy: Value,
}

impl TheoremReport {
    fn initial(report: Report, name: &str) -> Self {
        Self {
            module: report.targets.first().cloned().unwrap_or_default(),
            verification: report,
            theorem: name.to_owned(),
            stage: "verify".into(),
            code: "verification_failed".into(),
            ty: None,
            axioms: None,
            goal: None,
            matches_goal: None,
            goal_cache_hit: None,
            audit: AuditStats::default(),
            query_ms: Default::default(),
            goal_references: None,
            goal_axioms: None,
            policy: Value::Null,
        }
    }
    pub fn incomplete(name: &str, stage: &str, error: String) -> Self {
        let mut result = Self::initial(Report::incomplete(error), name);
        result.stage = stage.into();
        result.code = format!("{stage}_error");
        result
    }
}

/// One authority and one resident target worker. Independent submissions receive separate
/// declaration maps. Other verification lanes are scoped to their request.
pub struct Session {
    store: Store,
    aux: Store,
    baseline: Baseline,
    foundation: String,
    sysroot: PathBuf,
    program: PathBuf,
    lane: Option<Worker>,
    lane_threads: usize,
    uses: usize,
    limits: SessionLimits,
}

/// Rotate the target worker between requests. A supervisor can enforce hard process limits.
#[derive(Clone, Copy, Debug)]
pub struct SessionLimits {
    pub max_requests: usize,
    /// On Linux, replace the worker once its observed RSS reaches this many bytes.
    pub max_resident_bytes: Option<u64>,
}
impl Default for SessionLimits {
    fn default() -> Self {
        Self {
            max_requests: 16,
            max_resident_bytes: None,
        }
    }
}

fn foundation_id(b: &Baseline) -> Result<String> {
    ensure!(
        b.search_path.is_empty() || !b.modules.is_empty(),
        "foundation directories need explicit roots"
    );
    ensure!(
        b.modules.is_empty()
            || b.identity
                .as_deref()
                .is_some_and(crate::store::valid_digest),
        "explicit foundation requires its content identity"
    );
    Ok(hash(&serde_json::to_vec(&(
        "leck.foundation.v1",
        LEAN_COMMIT,
        std::env::consts::ARCH,
        &b.modules,
        &b.identity,
    ))?))
}

fn single_target(req: &VerifyRequest) -> Result<()> {
    let selected = match &req.inputs {
        Inputs::LakeProject { target, .. } => target.is_some(),
        Inputs::PreparedModules(input) => input.targets.len() == 1,
    };
    ensure!(
        selected,
        "theorem query requires one explicit target module"
    );
    ensure!(
        req.output.is_none(),
        "use verify -o to export a module record"
    );
    Ok(())
}
impl Session {
    /// Select the same worker, toolchain and authority as a verification request.
    pub fn open(req: &VerifyRequest) -> Result<Self> {
        Self::with_limits(req, SessionLimits::default())
    }
    pub fn with_limits(req: &VerifyRequest, limits: SessionLimits) -> Result<Self> {
        ensure!(
            limits.max_requests > 0 && limits.max_resident_bytes != Some(0),
            "session limits must be positive"
        );
        let (program, capabilities) = process::worker_path(req.worker.as_deref())?;
        ensure!(
            capabilities.queries == 1,
            "worker lacks theorem query capability"
        );
        let mut prefix = Command::new("lean");
        let baseline = match &req.inputs {
            Inputs::LakeProject { directory, .. } => {
                prefix.current_dir(directory);
                Baseline::default()
            }
            Inputs::PreparedModules(inputs) => inputs.baseline.clone(),
        };
        let sysroot = PathBuf::from(
            std::str::from_utf8(&process::output(prefix.arg("--print-prefix"), None)?)?.trim(),
        );
        let git = process::output(
            Command::new(sysroot.join("bin/lean")).arg("--githash"),
            None,
        )?;
        ensure!(
            std::str::from_utf8(&git)?.trim() == LEAN_COMMIT,
            "incompatible goal toolchain"
        );
        let store = Store::open(&req.artifact_dir)?;
        let aux = Store::open(&store.root.join("queries"))?;
        Ok(Self {
            foundation: foundation_id(&baseline)?,
            baseline,
            sysroot,
            program,
            store,
            aux,
            lane: None,
            lane_threads: 0,
            uses: 0,
            limits,
        })
    }

    pub fn prepare_goal(&self, text: &str) -> Result<Goal> {
        self.elaborate(text, false)
    }
    /// Re-elaborate when trusted syntax extensions have external inputs not covered by the baseline.
    pub fn prepare_goal_fresh(&self, text: &str) -> Result<Goal> {
        self.elaborate(text, true)
    }
    fn elaborate(&self, text: &str, fresh: bool) -> Result<Goal> {
        let source = GoalSource {
            format: 1,
            foundation: self.foundation.clone(),
            text: text.to_owned(),
        };
        let key = hash(&serde_json::to_vec(&("leck.goal.v1", &source))?);
        let _lock = self.aux.lock(&key)?;
        let previous = if fresh {
            None
        } else {
            self.aux.lookup(&key, "goal", &[]).ok().flatten()
        };
        let hit = previous.is_some();
        let record = if let Some(r) = previous {
            r
        } else {
            let tmp = self.aux.temporary()?;
            let req = json!({"sysroot":self.sysroot,"basePath":self.baseline.search_path,"foundation":self.baseline.modules,
                "text":text,"output":tmp.path()});
            process::output(
                Command::new(&self.program)
                    .arg("goal")
                    .env_remove("LEAN_PATH"),
                Some(&serde_json::to_vec(&req)?),
            )?;
            // An extension with external inputs can produce different expressions for
            // identical text. Its result may be frozen but must not replace the text index.
            let frozen_key = if fresh {
                let digest = crate::store::copy_digest(tmp.path(), std::io::sink())?;
                hash(&serde_json::to_vec(&("leck.frozen.v1", &key, digest))?)
            } else {
                key.clone()
            };
            self.aux.publish(tmp, "goal", &frozen_key, vec![])?
        };
        Ok(Goal {
            source,
            key: hash(&serde_json::to_vec(&(
                "leck.frozen.v1",
                key,
                &record.object,
            ))?),
            object: record.object,
            cache_hit: hit,
        })
    }
    pub fn load_goal(&self, path: &Path) -> Result<Goal> {
        let FrozenGoal {
            source: src,
            object,
        } = serde_json::from_reader(File::open(path)?)?;
        ensure!(
            src.format == 1 && src.foundation == self.foundation,
            "prepared goal foundation or format mismatch"
        );
        ensure!(
            crate::store::valid_digest(&object),
            "invalid frozen goal digest"
        );
        let index = hash(&serde_json::to_vec(&("leck.goal.v1", &src))?);
        let frozen = hash(&serde_json::to_vec(&("leck.frozen.v1", &index, &object))?);
        for key in [&frozen, &index] {
            if let Some(r) = self.aux.lookup(key, "goal", &[]).ok().flatten()
                && r.object == object
            {
                return Ok(Goal {
                    source: src,
                    key: frozen.clone(),
                    object,
                    cache_hit: true,
                });
            }
        }
        let rebuilt = self.prepare_goal_fresh(&src.text)?;
        ensure!(
            rebuilt.object == object,
            "re-elaboration differs from the frozen goal"
        );
        Ok(rebuilt)
    }

    pub fn verify_module<'s>(
        &'s mut self,
        req: &VerifyRequest,
    ) -> Result<VerifiedModule<'s>, Box<Report>> {
        self.verify_using(req, None)
    }

    /// Verify and privately snapshot a prepared set of dependency roots once.
    pub fn pin_imports(
        &mut self,
        req: &VerifyRequest,
    ) -> Result<crate::PinnedImports, Box<Report>> {
        let start = Instant::now();
        let prepare = || -> Result<_> {
            let Inputs::PreparedModules(inputs) = &req.inputs else {
                anyhow::bail!("pinning imports requires a prepared manifest");
            };
            ensure!(
                req.output.is_none(),
                "pinning imports does not export a single module record"
            );
            let plan = Plan::resolve(req)?;
            self.check_context(req, &plan)?;
            ensure!(plan.pinned, "worker lacks pinned imports support");
            Ok((inputs, plan))
        };
        let (inputs, plan) = prepare().map_err(crate::pinned::incomplete)?;
        // Cold dependency replay can finish and release its workers before starting the target lane.
        let pin = crate::PinnedImports::issue(req, inputs, plan, &self.store, start)?;
        self.ready_lane(req.threads_per_module)
            .map_err(crate::pinned::incomplete)?;
        Ok(pin)
    }

    /// Use an issued import snapshot when the manifest requests those exact digests.
    /// A new or changed dependency uses ordinary resolution. The submitted file is
    /// always read, digest-checked and subjected to the request's target replay policy.
    pub fn verify_with_imports<'s>(
        &'s mut self,
        imports: &'s crate::PinnedImports,
        req: &VerifyRequest,
    ) -> Result<VerifiedModule<'s>, Box<Report>> {
        self.verify_using(req, Some(imports))
    }

    /// Restore the pinned dependency prefix before accepting submissions. The next target
    /// still selects its actual import view and runs the normal kernel and policy checks.
    /// Returns the number of contiguous imports the worker could restore.
    pub fn warm_imports(
        &mut self,
        imports: &crate::PinnedImports,
        threads_per_module: usize,
    ) -> Result<usize> {
        ensure!(
            threads_per_module > 0,
            "parallelism limits must be positive"
        );
        self.check_scope(&imports.plan, &imports.store_root)?;
        let result = imports.warm(self.ready_lane(threads_per_module)?);
        if result.is_err() {
            self.lane.take();
        }
        result
    }

    fn verify_using<'s>(
        &'s mut self,
        req: &VerifyRequest,
        imports: Option<&'s crate::PinnedImports>,
    ) -> Result<VerifiedModule<'s>, Box<Report>> {
        let result = self.retain(req, imports);
        let (plan, report, view, pinned_imports) =
            result.map_err(|e| Box::new(Report::incomplete(format!("{e:#}"))))?;
        if report.outcome != Outcome::Verified {
            return Err(Box::new(report));
        }
        Ok(VerifiedModule {
            session: self,
            plan,
            report,
            view,
            pinned_imports,
        })
    }
    fn check_context(&self, req: &VerifyRequest, plan: &Plan) -> Result<()> {
        self.check_scope(plan, &req.artifact_dir.canonicalize()?)
    }

    fn check_scope(&self, plan: &Plan, store: &Path) -> Result<()> {
        ensure!(
            plan.queries
                && plan.worker == self.program
                && plan.sysroot == self.sysroot
                && foundation_id(&plan.baseline)? == self.foundation
                && plan.baseline.search_path == self.baseline.search_path
                && store == self.store.root,
            "request does not match session foundation, store or worker"
        );
        Ok(())
    }

    fn rotate_lane(&mut self, threads: usize) {
        let over_memory = self.limits.max_resident_bytes.is_some_and(|limit| {
            self.lane
                .as_ref()
                .and_then(Worker::resident_bytes)
                .is_some_and(|bytes| bytes >= limit)
        });
        if self.uses >= self.limits.max_requests || over_memory || self.lane_threads != threads {
            self.lane.take();
            self.uses = 0;
        }
        self.lane_threads = threads;
    }

    fn ready_lane(&mut self, threads: usize) -> Result<&mut Worker> {
        self.rotate_lane(threads);
        if self.lane.is_none() {
            self.lane = Some(Worker::start(
                &self.program,
                &self.sysroot,
                &self.baseline,
                threads,
            )?);
        }
        self.lane.as_mut().context("missing resident worker")
    }

    fn retain(
        &mut self,
        req: &VerifyRequest,
        pin: Option<&crate::PinnedImports>,
    ) -> Result<(Plan, Report, String, usize)> {
        let start = Instant::now();
        single_target(req)?;
        ensure!(
            req.jobs > 0 && req.threads_per_module > 0,
            "parallelism limits must be positive"
        );
        let fast = if let (Some(pin), Inputs::PreparedModules(input)) = (pin, &req.inputs) {
            self.check_context(req, &pin.plan)?;
            ensure!(
                pin.store_root == self.store.root
                    && foundation_id(&input.baseline)? == self.foundation
                    && input.baseline.search_path == self.baseline.search_path
                    && process::worker_path(req.worker.as_deref())?.0 == self.program,
                "pinned request has a different foundation, store or worker"
            );
            let worker = self.ready_lane(req.threads_per_module)?;
            ensure!(worker.pinned_imports, "worker lacks pinned imports support");
            match pin.target(input, worker) {
                Ok(result) => result.map(|(plan, done)| (plan, done, pin.objects().to_owned())),
                Err(e) => {
                    self.lane.take();
                    return Err(e);
                }
            }
        } else {
            None
        };
        let (plan, prior, objects) = if let Some((plan, done, objects)) = fast {
            (plan, Some(done), objects)
        } else {
            let plan = Plan::resolve(req)?;
            self.check_context(req, &plan)?;
            (plan, None, self.store.root.join("objects"))
        };
        let index = plan.nodes.len().checked_sub(1).context("missing module")?;
        let node = &plan.nodes[index];
        ensure!(
            plan.targets.len() == 1 && plan.targets[0] == node.name,
            "theorem query requires one explicit target module"
        );
        let prepared = elapsed(start);
        let verify = Instant::now();
        let pinned_imports = prior.as_ref().map_or(0, Vec::len);
        let mut done = match prior {
            Some(done) => done,
            None => crate::dispatch(req, &plan, &self.store, index)?,
        };
        let mut view = String::new();
        if done.iter().all(|r| r.1.is_some()) {
            let deps = dependencies(&plan, &node.closure, &done, &objects)?;
            let bindings = deps
                .iter()
                .map(|d| {
                    (
                        &d.name,
                        &d.key,
                        d.object.file_name().and_then(|n| n.to_str()),
                    )
                })
                .collect::<Vec<_>>();
            view = hash(&serde_json::to_vec(&(
                "leck.audit.imports.v1",
                &self.foundation,
                &node.external,
                &node.imports,
                node.parts.len() > 1,
                bindings,
            ))?);
            if pinned_imports == 0 {
                self.rotate_lane(req.threads_per_module);
            }
            let started = elapsed(verify) * 1000;
            let job = Job {
                index,
                deps,
                retain: true,
            };
            let result = crate::check_one(req, &plan, &self.store, &mut self.lane, job);
            let mut result = match result {
                Ok(v) => v,
                Err(e) => {
                    self.lane.take();
                    return Err(e);
                }
            };
            result.0.started_us = started;
            result.0.finished_us = verify.elapsed().as_micros() as u64;
            done.push(result);
            self.uses += 1;
        } else {
            done.push((
                crate::module_report(
                    &node.name,
                    State::Blocked,
                    Some("a required dependency failed".into()),
                ),
                None,
            ));
        }
        let report = crate::finish_report(req, &plan, done, start, prepared, verify)?;
        Ok((plan, report, view, pinned_imports))
    }
}

fn dependencies(
    plan: &Plan,
    closure: &[usize],
    done: &[Completed],
    objects: &Path,
) -> Result<Vec<Dependency>> {
    closure
        .iter()
        .map(|&i| {
            let n = &plan.nodes[i];
            let rec = done[i].1.as_ref().context("missing verified dependency")?;
            Ok(Dependency {
                name: n.name.clone(),
                key: n.key.clone(),
                object: objects.join(&rec.object),
                parts: n.parts.clone(),
            })
        })
        .collect()
}

/// Keeps digest-checked inputs alive for the duration of the query. Its borrow prevents a
/// later submission from replacing the worker environment behind an existing theorem handle.
pub struct VerifiedModule<'s> {
    session: &'s mut Session,
    plan: Plan,
    report: Report,
    view: String,
    pinned_imports: usize,
}
impl<'s> VerifiedModule<'s> {
    /// Number of dependencies supplied by the explicitly pinned snapshot.
    pub fn pinned_imports(&self) -> usize {
        self.pinned_imports
    }
    pub fn report(&self) -> &Report {
        &self.report
    }
    pub fn theorem<'a>(&'a mut self, name: &str) -> VerifiedTheorem<'a, 's> {
        VerifiedTheorem {
            module: self,
            name: name.to_owned(),
        }
    }
}
pub struct VerifiedTheorem<'a, 's> {
    module: &'a mut VerifiedModule<'s>,
    name: String,
}

struct AuditSlot<'a> {
    store: &'a Store,
    key: String,
    name: &'static str,
    input: Option<Record>,
    output: tempfile::NamedTempFile,
    _lock: File,
}
impl<'a> AuditSlot<'a> {
    fn open(store: &'a Store, key: String, name: &'static str) -> Result<Self> {
        let lock = store.lock(&key)?;
        let input = store.lookup(&key, name, &[]).ok().flatten();
        Ok(Self {
            store,
            key,
            name,
            input,
            output: store.temporary()?,
            _lock: lock,
        })
    }
    fn paths(&self) -> Value {
        json!({"input":self.input.as_ref().map(|r|self.store.object(&r.object)), "output":self.output.path()})
    }
    fn commit(self, changed: bool) -> Result<()> {
        if changed {
            self.store
                .publish(self.output, self.name, &self.key, vec![])?;
        }
        Ok(())
    }
}

impl VerifiedTheorem<'_, '_> {
    pub fn inspect(&mut self) -> TheoremReport {
        self.evaluate(None)
    }
    pub fn check(&mut self, goal: &Goal) -> TheoremReport {
        self.evaluate(Some(goal))
    }
    pub fn ty(&mut self) -> Result<String> {
        let r = self.inspect();
        ensure!(
            r.verification.outcome == Outcome::Verified,
            "{}",
            r.verification.reason.unwrap_or(r.code)
        );
        r.ty.context("missing checked type")
    }

    fn evaluate(&mut self, goal: Option<&Goal>) -> TheoremReport {
        let start = Instant::now();
        let mut report = TheoremReport::initial(self.module.report.clone(), &self.name);
        report.stage = if goal.is_some() { "match" } else { "inspect" }.into();
        if let Err(e) = self.query(goal, &mut report) {
            self.module.session.lane.take();
            report.verification.outcome = Outcome::Incomplete;
            report.code = "query_error".into();
            report.verification.reason = Some(format!("{e:#}"));
        }
        let ms = elapsed(start);
        report.verification.timings_ms.verify += ms;
        report.verification.timings_ms.total += ms;
        report
    }
    fn query(&mut self, goal: Option<&Goal>, out: &mut TheoremReport) -> Result<()> {
        let module = &mut self.module;
        let s = &mut module.session;
        let goal_path = if let Some(g) = goal {
            ensure!(
                g.source.foundation == s.foundation,
                "goal foundation mismatch"
            );
            let obj = s.aux.object(&g.object);
            ensure!(
                crate::store::copy_digest(&obj, std::io::sink())? == g.object,
                "damaged goal object"
            );
            out.goal = Some(g.key.clone());
            out.goal_cache_hit = Some(g.cache_hit);
            Some(obj)
        } else {
            None
        };
        let target = module.plan.nodes.last().context("missing target")?;
        let local = hash(&serde_json::to_vec(&(
            "leck.audit.local.v1",
            &target.key,
            &module.view,
            &self.name,
        ))?);
        let imports = AuditSlot::open(&s.aux, module.view.clone(), "import-audit")?;
        let owned = AuditSlot::open(&s.aux, local, "target-audit")?;
        let packs = if owned.input.is_none() {
            Some(crate::audit_cache::SharedAudits::open(
                &s.aux,
                &s.foundation,
                s.lane
                    .as_ref()
                    .and_then(|w| w.retained_external.as_deref())
                    .unwrap_or(&target.external),
                target
                    .closure
                    .iter()
                    .map(|&i| {
                        let node = &module.plan.nodes[i];
                        (node.name.as_str(), node.key.as_str())
                    })
                    .chain(std::iter::once((target.name.as_str(), target.key.as_str()))),
            )?)
        } else {
            None
        };
        let request = json!({"query":{
            "theoremName": self.name, "goal":goal_path,"importsCache":imports.paths(),
            "targetCache":owned.paths(), "shared":packs.as_ref().map(|p|p.paths()).unwrap_or_default()
        }});
        let lane = s
            .lane
            .as_mut()
            .context("verification worker is no longer available")?;
        let reply = lane.request(&request)?;
        out.verification.outcome = match reply.state.as_str() {
            "verified" => Outcome::Verified,
            "rejected" => Outcome::Rejected,
            "incomplete" => {
                s.lane.take();
                Outcome::Incomplete
            }
            other => anyhow::bail!("invalid query response {other}"),
        };
        let f = &reply.fields;
        out.code = f
            .get("code")
            .and_then(Value::as_str)
            .unwrap_or("worker_error")
            .to_owned();
        match out.code.as_str() {
            "wrong_owner" | "not_a_theorem" | "unknown_theorem" => out.stage = "theorem".into(),
            "incomplete_axiom_audit" => out.stage = "audit".into(),
            "host_policy" => out.stage = "policy".into(),
            "kernel_error" => out.stage = "witness".into(),
            "worker_error" => out.stage = "worker".into(),
            _ => (),
        }
        out.ty = f.get("type").and_then(Value::as_str).map(str::to_owned);
        out.axioms = f
            .get("axioms")
            .map(|v| serde_json::from_value(v.clone()))
            .transpose()?;
        out.matches_goal = f.get("matchesGoal").and_then(Value::as_bool);
        out.audit = AuditStats {
            visited: f.get("visited").and_then(Value::as_u64).unwrap_or(0),
            hits: f.get("hits").and_then(Value::as_u64).unwrap_or(0),
            cached: f.get("cached").and_then(Value::as_u64).unwrap_or(0),
            shared: f.get("sharedHits").and_then(Value::as_u64).unwrap_or(0),
        };
        for name in ["audit", "policy", "witness"] {
            if let Some(ms) = f.get(&format!("{name}Ms")).and_then(Value::as_u64) {
                out.query_ms.insert(name.to_owned(), ms);
            }
        }
        out.goal_references = f
            .get("goalReferences")
            .map(|v| serde_json::from_value(v.clone()))
            .transpose()?;
        out.goal_axioms = f
            .get("goalAxioms")
            .map(|v| serde_json::from_value(v.clone()))
            .transpose()?;
        if out.verification.outcome == Outcome::Verified {
            ensure!(
                out.axioms.is_some()
                    && out.ty.is_some()
                    && (goal.is_none() || out.matches_goal == Some(true)),
                "incomplete theorem result from worker"
            );
        } else {
            out.verification.reason = Some(reply.reason.unwrap_or_else(|| out.code.clone()));
        }
        out.policy = reply.policy;
        imports.commit(f.get("writeImports").and_then(Value::as_bool) == Some(true))?;
        owned.commit(f.get("writeTarget").and_then(Value::as_bool) == Some(true))?;
        if let Some(packs) = packs
            && f.get("writeTarget").is_some()
        {
            packs.commit()?
        }
        Ok(())
    }
}

pub fn query_theorem(req: &VerifyRequest, name: &str, goal_file: Option<&Path>) -> TheoremReport {
    let start = Instant::now();
    if let Err(e) = single_target(req) {
        return TheoremReport::incomplete(name, "setup", e.to_string());
    }
    let mut session = match Session::open(req) {
        Ok(s) => s,
        Err(e) => return TheoremReport::incomplete(name, "setup", format!("{e:#}")),
    };
    let goal_start = Instant::now();
    let goal = match goal_file
        .map(|p| {
            fs::read_to_string(p)
                .with_context(|| format!("reading goal {}", p.display()))
                .and_then(|text| session.prepare_goal(&text))
        })
        .transpose()
    {
        Ok(g) => g,
        Err(e) => return TheoremReport::incomplete(name, "goal", format!("{e:#}")),
    };
    let goal_ms = elapsed(goal_start);
    let mut module = match session.verify_module(req) {
        Ok(m) => m,
        Err(r) => return TheoremReport::initial(*r, name),
    };
    let mut t = module.theorem(name);
    let mut report = if let Some(g) = goal {
        t.check(&g)
    } else {
        t.inspect()
    };
    report.verification.timings_ms.total = elapsed(start);
    if goal_file.is_some() {
        report.query_ms.insert("goal".into(), goal_ms);
    }
    report
}
