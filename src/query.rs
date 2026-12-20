//! Theorem inspection and goal matching in a retained, checked kernel environment.
use crate::prepare::{Plan, elapsed};
use crate::process::{self, Dependency, LEAN_COMMIT, Worker};
use crate::store::{Store, hash};
use crate::{Baseline, Completed, Inputs, Job, Outcome, Report, State, VerifyRequest};
use crate::{PolicyResult, PolicyState};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, PoisonError};
use std::time::Instant;

/// Lean elaboration limits for reference goals. An omitted limit uses Lean's default.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct GoalLimits {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_heartbeats: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_rec_depth: Option<u32>,
}

impl GoalLimits {
    fn is_default(&self) -> bool {
        *self == Self::default()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GoalSource {
    pub format: u32,
    pub foundation: String,
    pub text: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub context: Option<ContextBinding>,
    #[serde(default, skip_serializing_if = "GoalLimits::is_default")]
    pub limits: GoalLimits,
}

impl GoalSource {
    /// Render an ordered implication for reissuance in this specification's context.
    /// Keep each term's line layout and terminate a trailing Lean line comment.
    pub fn implication_text(&self, premises: &[String]) -> String {
        if premises.is_empty() {
            return self.text.clone();
        }
        premises
            .iter()
            .chain(std::iter::once(&self.text))
            .map(|term| {
                if term.contains('\n') || term.contains("--") {
                    format!("(\n{term}\n)")
                } else {
                    format!("({term})")
                }
            })
            .collect::<Vec<_>>()
            .join(" → ")
    }
}

/// A named foundation operator applied to an issued goal. The argument identifies
/// both its source and its serialized kernel expression.
#[derive(Debug, Serialize)]
pub struct GoalApplication {
    pub operator: String,
    pub argument: String,
    pub argument_source: GoalSource,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContextBinding {
    pub module: String,
    pub key: String,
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
    key: String,
    object: String,
    cache_hit: bool,
    stored_meta: Option<crate::goal::StoredGoalMetadata>,
}
impl Goal {
    /// Content identity of this frozen proposition under its issuing context.
    pub fn key(&self) -> &str {
        &self.key
    }

    pub fn source(&self) -> &GoalSource {
        &self.source
    }

    pub fn cache_hit(&self) -> bool {
        self.cache_hit
    }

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
    pub schema_version: u32,
    pub outcome: Outcome,
    /// None when setup or goal issuance failed before a module verdict existed.
    pub module_outcome: Option<Outcome>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    pub timings_ms: crate::Timings,
    pub goal_policy: PolicyResult,
    #[serde(flatten, serialize_with = "module_fields")]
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
    pub goal_source: Option<GoalSource>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub goal_application: Option<GoalApplication>,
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

fn module_fields<S: serde::Serializer>(report: &Report, serializer: S) -> Result<S::Ok, S::Error> {
    #[derive(Serialize)]
    struct Fields<'a> {
        #[serde(skip_serializing_if = "Option::is_none")]
        kernel: Option<crate::Kernel>,
        targets: &'a [String],
        modules: &'a [crate::ModuleReport],
    }
    Fields {
        kernel: report.kernel,
        targets: &report.targets,
        modules: &report.modules,
    }
    .serialize(serializer)
}

impl TheoremReport {
    pub fn exit_code(&self) -> u8 {
        self.outcome.exit_code()
    }

    fn initial(report: Report, name: &str) -> Self {
        Self {
            schema_version: 2,
            outcome: report.outcome,
            module_outcome: (!report.modules.is_empty()).then_some(report.outcome),
            reason: report.reason.clone(),
            timings_ms: report.timings_ms.clone(),
            goal_policy: PolicyResult {
                id: None,
                state: PolicyState::NotRun,
            },
            module: report.targets.first().cloned().unwrap_or_default(),
            verification: report,
            theorem: name.to_owned(),
            stage: "verify".into(),
            code: "verification_failed".into(),
            ty: None,
            axioms: None,
            goal: None,
            goal_source: None,
            goal_application: None,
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
    kernel: crate::Kernel,
    store: Store,
    aux: Store,
    baseline: Baseline,
    foundation: String,
    goal_policy_id: Option<String>,
    theorem_inspector_id: Option<String>,
    sysroot: PathBuf,
    program: PathBuf,
    lane: ResidentLane,
    lane_threads: usize,
    supports_foundation_goals: bool,
    supports_goal_applications: bool,
    supports_goal_limits: bool,
    goal_limits: GoalLimits,
    reuse_foundation_goals: bool,
    uses: usize,
    limits: SessionLimits,
}

#[derive(Default)]
struct ResidentLane(Mutex<Option<Worker>>);

impl ResidentLane {
    // Target and theorem operations already borrow the whole session exclusively.
    fn exclusive(&mut self) -> &mut Option<Worker> {
        self.0.get_mut().unwrap_or_else(PoisonError::into_inner)
    }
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

/// Session-wide authority and resource limits. A session can issue goals before receiving any targets.
#[derive(Clone, Debug)]
pub struct SessionConfig {
    pub toolchain_dir: PathBuf,
    pub baseline: Baseline,
    pub artifact_dir: PathBuf,
    pub worker: Option<PathBuf>,
    pub limits: SessionLimits,
}

impl SessionConfig {
    pub fn new(toolchain_dir: impl Into<PathBuf>, artifact_dir: impl Into<PathBuf>) -> Self {
        Self {
            toolchain_dir: toolchain_dir.into(),
            artifact_dir: artifact_dir.into(),
            baseline: Baseline::default(),
            worker: None,
            limits: SessionLimits::default(),
        }
    }
}

pub(crate) fn foundation_id(b: &Baseline) -> Result<String> {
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
        Self::open_with_kernel(req, limits, crate::Kernel::Official)
    }
    /// Open a resident lane using an explicit replay authority.
    pub fn open_with_kernel(
        req: &VerifyRequest,
        limits: SessionLimits,
        kernel: crate::Kernel,
    ) -> Result<Self> {
        let mut config = SessionConfig::new(std::env::current_dir()?, &req.artifact_dir);
        match &req.inputs {
            Inputs::LakeProject { directory, .. } => config.toolchain_dir = directory.clone(),
            Inputs::PreparedModules(inputs) => config.baseline = inputs.baseline.clone(),
        }
        config.worker = req.worker.clone();
        config.limits = limits;
        Self::new_with_kernel(config, kernel)
    }

    pub fn new(config: SessionConfig) -> Result<Self> {
        Self::new_with_kernel(config, crate::Kernel::Official)
    }
    /// Choose the checker before opening any caches or workers.
    pub fn new_with_kernel(config: SessionConfig, kernel: crate::Kernel) -> Result<Self> {
        let SessionConfig {
            toolchain_dir,
            baseline,
            artifact_dir,
            worker,
            limits,
        } = config;
        ensure!(
            limits.max_requests > 0 && limits.max_resident_bytes != Some(0),
            "session limits must be positive"
        );
        let (program, capabilities) = process::worker_path(worker.as_deref())?;
        kernel.require(capabilities.independent_kernel)?;
        ensure!(
            capabilities.queries == 2,
            "worker lacks theorem query capability"
        );
        let mut prefix = Command::new("lean");
        prefix.current_dir(toolchain_dir);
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
        let store = Store::open(&artifact_dir)?;
        let aux = Store::open(&store.root.join("queries"))?;
        Ok(Self {
            kernel,
            foundation: foundation_id(&baseline)?,
            goal_policy_id: capabilities.goal_policy_id,
            theorem_inspector_id: capabilities.theorem_inspector_id,
            baseline,
            sysroot,
            program,
            store,
            aux,
            lane: ResidentLane::default(),
            lane_threads: 1,
            supports_foundation_goals: capabilities.foundation_goals == 1,
            supports_goal_applications: capabilities.goal_applications == 1,
            supports_goal_limits: capabilities.goal_limits == 1,
            goal_limits: GoalLimits::default(),
            reuse_foundation_goals: false,
            uses: 0,
            limits,
        })
    }

    pub fn prepare_goal(&self, text: &str) -> Result<Goal> {
        self.elaborate(text, false, None)
    }
    /// Reuse the session worker's clean elaboration environment for deterministic, issuer-owned
    /// foundation goals. Scoped goals and explicit fresh issuance continue in a one-shot process.
    pub fn reuse_goal_environment(
        &mut self,
        threads_per_module: std::num::NonZeroUsize,
    ) -> Result<()> {
        ensure!(
            self.supports_foundation_goals,
            "worker lacks resident foundation goals"
        );
        self.rotate_lane(threads_per_module.get());
        self.reuse_foundation_goals = true;
        Ok(())
    }

    /// Set limits for subsequent goal elaborations, including verified specification contexts.
    pub fn set_goal_limits(&mut self, limits: GoalLimits) -> Result<()> {
        ensure!(
            limits.is_default() || self.supports_goal_limits,
            "the selected worker does not support goal elaboration limits"
        );
        self.goal_limits = limits;
        Ok(())
    }

    /// Re-elaborate when trusted syntax extensions have external inputs not covered by the baseline.
    pub fn prepare_goal_fresh(&self, text: &str) -> Result<Goal> {
        self.elaborate(text, true, None)
    }
    fn elaborate(&self, text: &str, fresh: bool, context: Option<(&Plan, usize)>) -> Result<Goal> {
        let source = GoalSource {
            format: 1,
            foundation: self.foundation.clone(),
            text: text.to_owned(),
            limits: self.goal_limits,
            context: context.map(|(plan, i)| ContextBinding {
                module: plan.nodes[i].name.clone(),
                key: plan.nodes[i].key.clone(),
            }),
        };
        let key = hash(&serde_json::to_vec(&("leck.goal.v2", &source))?);
        let (previous, _writer) = if fresh {
            (None, None)
        } else {
            match self.aux.claim(&key, "goal", &[])? {
                crate::store::Claim::Hit(r, _) => (Some(r), None),
                crate::store::Claim::Build(lock, _) => (None, Some(lock)),
            }
        };
        let hit = previous.is_some();
        let record = if let Some(r) = previous {
            r
        } else {
            let tmp = self.aux.temporary()?;
            let mut goal = json!({"text": text, "output": &*tmp});
            if !self.goal_limits.is_default() {
                goal["limits"] = serde_json::to_value(self.goal_limits)?;
            }
            if self.reuse_foundation_goals && !fresh && context.is_none() {
                let mut slot = self
                    .lane
                    .0
                    .lock()
                    .map_err(|_| anyhow::anyhow!("goal worker lock poisoned"))?;
                if slot.is_none() {
                    *slot = Some(Worker::start(
                        &self.program,
                        &self.sysroot,
                        &self.baseline,
                        self.lane_threads,
                        self.kernel,
                        false,
                    )?);
                }
                let worker = slot.as_mut().context("missing goal worker")?;
                let result = worker.request(&json!({"foundationGoal": goal}));
                if let Ok(reply) = &result
                    && reply.state == "goalError"
                {
                    anyhow::bail!(
                        "goal issuance failed: {}",
                        reply.reason.as_deref().unwrap_or("invalid goal")
                    );
                }
                if !matches!(&result, Ok(reply) if reply.state == "issued") {
                    slot.take();
                    let reply = result?;
                    anyhow::bail!(
                        "goal issuance failed: {}",
                        reply.reason.as_deref().unwrap_or("invalid reply")
                    );
                }
            } else {
                goal["sysroot"] = json!(self.sysroot);
                goal["basePath"] = json!(self.baseline.search_path);
                goal["foundation"] = json!(self.baseline.modules);
                goal["context"] = json!(context.map(|(p, i)| context_input(p, i)));
                process::output(
                    Command::new(&self.program)
                        .arg("goal")
                        .env_remove("LEAN_PATH"),
                    Some(&serde_json::to_vec(&goal)?),
                )?;
            }
            // An extension with external inputs can produce different expressions for
            // identical text. Its result may be frozen but must not replace the text index.
            let frozen_key = if fresh {
                let digest = crate::store::copy_digest(&tmp, std::io::sink())?;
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
            stored_meta: None,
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
        let index = hash(&serde_json::to_vec(&("leck.goal.v2", &src))?);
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
                    stored_meta: None,
                });
            }
        }
        ensure!(
            src.context.is_none(),
            "the frozen context object is missing; reissue the goal from the verified specification"
        );
        ensure!(
            src.limits == self.goal_limits,
            "rebuilding this frozen goal requires its original elaboration limits"
        );
        let rebuilt = self.prepare_goal_fresh(&src.text)?;
        ensure!(
            rebuilt.object == object,
            "re-elaboration differs from the frozen goal"
        );
        Ok(rebuilt)
    }

    /// Load a frozen goal previously issued into this store by `leck goal`.
    pub fn load_goal_by_id(&self, goal_id: &str) -> Result<Goal> {
        let meta = crate::goal::load_goal_metadata(&self.aux, goal_id)?;
        Ok(Goal {
            source: meta.source.clone(),
            key: meta.goal_id.clone(),
            object: meta.object.clone(),
            cache_hit: true,
            stored_meta: Some(meta),
        })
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
        self.pin_in(req, None)
    }

    /// Verify and publish directly on the archive volume without creating a target worker.
    pub fn publish_imports(&self, req: &VerifyRequest, directory: &Path) -> Result<String> {
        fs::create_dir_all(directory)?;
        self.pin_in(req, Some(directory))
            .map_err(|r| anyhow::anyhow!("import verification failed: {:?}", r.reason))?
            .publish_owned(directory)
    }

    fn pin_in(
        &self,
        req: &VerifyRequest,
        staging: Option<&Path>,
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
            let plan = Plan::resolve_in(req, Some(&self.sysroot), staging, self.kernel)?;
            self.check_context(req, &plan)?;
            ensure!(plan.pinned, "worker lacks pinned imports support");
            Ok((inputs, plan))
        };
        let (inputs, plan) = prepare().map_err(crate::pinned::incomplete)?;
        crate::PinnedImports::issue(req, inputs, plan, &self.store, start)
    }

    /// Use an issued import snapshot when the manifest requests those exact digests.
    /// A small, already verified suffix can follow the pinned imports. Other
    /// changes use ordinary resolution. The target keeps its requested replay policy.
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
            self.lane.exclusive().take();
        }
        result
    }

    /// Open an independently identified import snapshot from storage kept immutable by
    /// the caller. Verify transferred bytes once before admitting the read-only directory.
    pub fn open_readonly_imports(
        &self,
        directory: &Path,
        expected: &str,
    ) -> Result<crate::PinnedImports> {
        crate::PinnedImports::open_archive(
            directory,
            expected,
            &self.store,
            &self.sysroot,
            &self.program,
            &self.baseline,
            self.kernel,
        )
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
            plan.kernel == self.kernel
                && plan.queries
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
                .exclusive()
                .as_ref()
                .and_then(Worker::resident_bytes)
                .is_some_and(|bytes| bytes >= limit)
        });
        let fallback = self
            .lane
            .exclusive()
            .as_ref()
            .is_some_and(|w| w.kernel() != self.kernel.primary());
        if self.uses >= self.limits.max_requests
            || over_memory
            || self.lane_threads != threads
            || fallback
        {
            self.lane.exclusive().take();
            self.uses = 0;
        }
        self.lane_threads = threads;
    }

    fn ready_lane(&mut self, threads: usize) -> Result<&mut Worker> {
        self.rotate_lane(threads);
        let lazy = !self.reuse_foundation_goals;
        if self.lane.exclusive().is_none() {
            *self.lane.exclusive() = Some(Worker::start(
                &self.program,
                &self.sysroot,
                &self.baseline,
                threads,
                self.kernel,
                lazy,
            )?);
        }
        self.lane
            .exclusive()
            .as_mut()
            .context("missing resident worker")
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
        let pinned = if let (Some(pin), Inputs::PreparedModules(input)) = (pin, &req.inputs) {
            self.check_context(req, &pin.plan)?;
            ensure!(
                pin.store_root == self.store.root
                    && foundation_id(&input.baseline)? == self.foundation
                    && input.baseline.search_path == self.baseline.search_path,
                "pinned request has a different foundation, store or worker"
            );
            Some((pin, input))
        } else {
            None
        };
        // Keep the validated path and capabilities together for this request's fallback.
        let probe = process::worker_path(req.worker.as_deref())?;
        let fast = if let Some((pin, input)) = pinned {
            ensure!(
                probe.0 == self.program,
                "pinned request has a different foundation, store or worker"
            );
            let worker = self.ready_lane(req.threads_per_module)?;
            ensure!(worker.pinned_imports, "worker lacks pinned imports support");
            match pin.target(input, worker) {
                Ok(result) => result,
                Err(e) => {
                    self.lane.exclusive().take();
                    return Err(e);
                }
            }
        } else {
            None
        };
        let (plan, prior, pinned_imports) = if let Some(target) = fast {
            (target.plan, target.done, target.pinned)
        } else {
            let plan =
                Plan::resolve_with_worker(req, Some(&self.sysroot), None, self.kernel, probe)?;
            self.check_context(req, &plan)?;
            (plan, None, 0)
        };
        let index = plan.nodes.len().checked_sub(1).context("missing module")?;
        let node = &plan.nodes[index];
        ensure!(
            plan.targets.len() == 1 && plan.targets[0] == node.name,
            "theorem query requires one explicit target module"
        );
        let prepared = elapsed(start);
        crate::emit_plan(req, &plan, prepared);
        let verify = Instant::now();
        let mut done = match prior {
            Some(done) => {
                if crate::progress_jsonl_enabled() {
                    for (dep, (report, _)) in plan.nodes.iter().zip(&done) {
                        crate::emit_module_done(
                            0,
                            false,
                            crate::olean_parts_bytes(&dep.parts),
                            report,
                        );
                    }
                }
                done
            }
            None => crate::dispatch(req, &plan, &self.store, Some(index))?,
        };
        let mut view = String::new();
        if done.iter().all(|r| r.1.is_some()) {
            let deps = dependencies(
                &plan,
                &node.closure,
                &done,
                &self.store,
                pin,
                pinned_imports,
            )?;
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
                lane: 0,
                retain: true,
                lazy_foundation: !self.reuse_foundation_goals,
            };
            let result = crate::check_one(
                req,
                &plan,
                &self.store,
                self.lane.exclusive(),
                job,
                move || Ok(deps),
            );
            let mut result = match result {
                Ok(v) => {
                    self.uses += 1;
                    v
                }
                Err(e) => {
                    self.lane.exclusive().take();
                    self.uses = 0;
                    crate::failed_job(&plan, index, 0, e)
                }
            };
            result.0.started_us = started;
            result.0.finished_us = verify.elapsed().as_micros() as u64;
            done.push(result);
        } else {
            let report = crate::module_report(
                &node.name,
                State::Blocked,
                Some("a required dependency failed".into()),
            );
            crate::emit_module_done(0, true, 0, &report);
            done.push((report, None));
        }
        let mut report = crate::finish_report(req, &plan, done, start, prepared, verify)?;
        // Preserve the target diagnostic at the query boundary as well.
        if let Some(target) = report.modules.last()
            && target.state == State::Incomplete
        {
            report.reason = target.reason.clone();
        }
        Ok((plan, report, view, pinned_imports))
    }
}

fn context_input(plan: &Plan, index: usize) -> Value {
    let root = &plan.nodes[index];
    let modules: Vec<_> = root
        .closure
        .iter()
        .copied()
        .chain(std::iter::once(index))
        .map(|i| (&plan.nodes[i].name, &plan.nodes[i].parts))
        .collect();
    json!({"root": root.name, "modules": modules})
}

fn dependencies(
    plan: &Plan,
    closure: &[usize],
    done: &[Completed],
    store: &Store,
    pin: Option<&crate::PinnedImports>,
    pinned_imports: usize,
) -> Result<Vec<Dependency>> {
    closure
        .iter()
        .map(|&i| {
            let n = &plan.nodes[i];
            let rec = done[i].1.as_ref().context("missing verified dependency")?;
            Ok(Dependency {
                name: n.name.clone(),
                key: n.key.clone(),
                object: if i < pinned_imports {
                    pin.context("missing pinned imports")?
                        .objects()
                        .join(&rec.object)
                } else {
                    store.object(&rec.object)
                },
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
    /// Issue a proposition in the session foundation without replacing the retained target.
    pub fn prepare_goal(&self, text: &str) -> Result<Goal> {
        self.session.prepare_goal(text)
    }
    fn goal_context(&self, goal: &Goal) -> Result<Option<Value>> {
        if let Some(binding) = &goal.source.context {
            let target = self.plan.nodes.last().context("missing target")?;
            let index = target
                .closure
                .iter()
                .copied()
                .find(|&i| {
                    let node = &self.plan.nodes[i];
                    node.name == binding.module && node.key == binding.key
                })
                .with_context(|| {
                    format!(
                        "target must import the issued version of {}",
                        binding.module
                    )
                })?;
            return Ok(Some(context_input(&self.plan, index)));
        }
        let Some(meta) = &goal.stored_meta else {
            return Ok(None);
        };
        if meta.source.foundation == self.session.foundation {
            return Ok(None);
        }
        if meta.imports == ["Init"]
            && meta.resolved_deps.is_empty()
            && meta.baseline_modules.is_empty()
        {
            return Ok(None);
        }
        if !meta.baseline_modules.is_empty() {
            ensure!(
                self.session.baseline.identity == meta.baseline_identity
                    && meta.baseline_modules.iter().all(|m| self
                        .session
                        .baseline
                        .modules
                        .iter()
                        .any(|b| b == m)),
                "goal foundation mismatch"
            );
        }
        if meta.resolved_deps.is_empty() {
            ensure!(
                !meta.baseline_modules.is_empty(),
                "goal foundation mismatch"
            );
            return Ok(None);
        }
        let target = self.plan.nodes.last().context("missing target")?;
        let mut matched_indices = Vec::new();
        for dep in &meta.resolved_deps {
            let index = target
                .closure
                .iter()
                .copied()
                .find(|&i| {
                    let node = &self.plan.nodes[i];
                    node.name == dep.name && node.hashes == dep.sha256
                })
                .with_context(|| {
                    format!("target must import the issued version of {}", dep.name)
                })?;
            matched_indices.push(index);
        }
        let roots: Vec<&str> = meta
            .imports
            .iter()
            .filter(|m| meta.resolved_deps.iter().any(|d| d.name == **m))
            .map(String::as_str)
            .collect();
        ensure!(
            !roots.is_empty(),
            "goal import context has no verified root"
        );
        let mut seen = std::collections::BTreeSet::new();
        let mut modules = Vec::new();
        for &idx in &matched_indices {
            for &i in self.plan.nodes[idx]
                .closure
                .iter()
                .chain(std::iter::once(&idx))
            {
                if seen.insert(i) {
                    modules.push((&self.plan.nodes[i].name, &self.plan.nodes[i].parts));
                }
            }
        }
        Ok(Some(json!({
            "root": roots[0],
            "roots": roots,
            "modules": modules,
        })))
    }
    fn goal_object(&self, goal: &Goal) -> Result<PathBuf> {
        if goal.stored_meta.is_none() {
            ensure!(
                goal.source.foundation == self.session.foundation,
                "goal foundation mismatch"
            );
        }
        let object = self.session.aux.object(&goal.object);
        ensure!(
            crate::store::copy_digest(&object, std::io::sink())? == goal.object,
            "damaged goal object"
        );
        Ok(object)
    }
    /// Issue a goal using this independently verified module or one of its verified imports.
    pub fn prepare_goal_in(&self, context: &str, text: &str) -> Result<Goal> {
        let index = self
            .plan
            .nodes
            .iter()
            .position(|n| n.name == context)
            .with_context(|| {
                format!("specification module {context} is outside the verified graph")
            })?;
        self.session
            .elaborate(text, false, Some((&self.plan, index)))
    }
    /// Prepare a match against an independently supplied import. The target cannot issue its own specification here.
    pub fn prepare_imported_goal(&self, context: &str, text: &str) -> Result<Goal> {
        ensure!(
            self.plan.targets.iter().all(|t| t != context),
            "the specification must be an imported module distinct from the target"
        );
        self.prepare_goal_in(context, text)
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

/// Host-defined structural data about a checked theorem and a frozen reference.
/// An inspection has no proof verdict. Call `check` or `check_with_policy` for a witness.
#[derive(Debug, Clone, Serialize)]
pub struct TheoremInspection {
    pub inspector: String,
    pub module: String,
    pub theorem: String,
    pub reference: String,
    #[serde(flatten)]
    pub result: InspectionResult,
}

#[derive(Debug, Clone, Serialize)]
#[serde(tag = "state", rename_all = "snake_case")]
pub enum InspectionResult {
    Inspected { value: Value },
    Rejected { code: String, reason: String },
}

struct AuditSlot<'a> {
    store: &'a Store,
    key: String,
    name: &'static str,
    snapshot: crate::store::AuditSnapshot,
    output: tempfile::TempPath,
}
impl<'a> AuditSlot<'a> {
    fn open(store: &'a Store, key: String, name: &'static str) -> Result<Self> {
        let snapshot = store.audit_snapshot(&key, name);
        Ok(Self {
            store,
            key,
            name,
            snapshot,
            output: store.temporary()?,
        })
    }
    fn paths(&self) -> Value {
        json!({"input":self.snapshot.input, "output":&*self.output})
    }
    fn commit(self, changed: bool) -> Result<u64> {
        if changed {
            return self
                .store
                .commit_audit(self.output, self.name, &self.key, self.snapshot);
        }
        Ok(0)
    }
}

impl VerifiedTheorem<'_, '_> {
    /// Invoke the selected named inspector on this retained theorem. No replay is performed.
    pub fn inspect_with(
        &mut self,
        id: &str,
        reference: &Goal,
        input: &Value,
    ) -> Result<TheoremInspection> {
        let module = &mut self.module;
        let inspector = module
            .session
            .theorem_inspector_id
            .clone()
            .context("the selected worker has no theorem inspector")?;
        ensure!(
            inspector == id,
            "the selected worker does not provide inspector {id}"
        );
        let context = module.goal_context(reference)?;
        let object = module.goal_object(reference)?;
        let name = module
            .plan
            .nodes
            .last()
            .context("missing target")?
            .name
            .clone();
        let session = &mut module.session;
        let lane = session
            .lane
            .exclusive()
            .as_mut()
            .context("verification worker is no longer available")?;
        let response = lane
            .request(&json!({"inspectWith":{
                "theoremName":self.name, "reference":object,"context":context,"input":input
            }}))
            .and_then(|reply| {
                let code = reply
                    .fields
                    .get("code")
                    .and_then(Value::as_str)
                    .unwrap_or("worker_error");
                match reply.state.as_str() {
                    "inspected" if code == "inspected" => Ok(InspectionResult::Inspected {
                        value: reply
                            .fields
                            .get("value")
                            .context("missing inspection output")?
                            .clone(),
                    }),
                    "rejected" => Ok(InspectionResult::Rejected {
                        code: code.into(),
                        reason: reply.reason.unwrap_or_else(|| code.into()),
                    }),
                    _ => anyhow::bail!(
                        "{code}: {}",
                        reply
                            .reason
                            .as_deref()
                            .unwrap_or("invalid inspection response")
                    ),
                }
            });
        if response.is_err() {
            session.lane.exclusive().take();
        }
        Ok(TheoremInspection {
            inspector,
            module: name,
            theorem: self.name.clone(),
            reference: reference.key.clone(),
            result: response?,
        })
    }
    pub fn inspect(&mut self) -> TheoremReport {
        self.evaluate(None, None, None)
    }
    pub fn check(&mut self, goal: &Goal) -> TheoremReport {
        self.evaluate(Some(goal), None, None)
    }
    /// Pass one request's JSON to the trusted worker's named goal policy.
    pub fn check_with_policy(&mut self, goal: &Goal, input: &Value) -> TheoremReport {
        self.evaluate(Some(goal), None, Some(input))
    }
    /// Check this theorem against a foundation operator of type `Prop → Prop`
    /// applied to the frozen goal. No goal source is elaborated by this operation.
    pub fn check_application(&mut self, goal: &Goal, operator: &str) -> TheoremReport {
        self.evaluate(Some(goal), Some(operator), None)
    }

    /// Run the worker's named policy after the kernel matches the applied goal.
    pub fn check_application_with_policy(
        &mut self,
        goal: &Goal,
        operator: &str,
        input: &Value,
    ) -> TheoremReport {
        self.evaluate(Some(goal), Some(operator), Some(input))
    }
    pub fn ty(&mut self) -> Result<String> {
        let r = self.inspect();
        ensure!(
            r.outcome == Outcome::Verified,
            "{}",
            r.reason.unwrap_or(r.code)
        );
        r.ty.context("missing checked type")
    }

    fn evaluate(
        &mut self,
        goal: Option<&Goal>,
        operator: Option<&str>,
        policy_input: Option<&Value>,
    ) -> TheoremReport {
        let start = Instant::now();
        let mut report = TheoremReport::initial(self.module.report.clone(), &self.name);
        report.goal_policy = PolicyResult {
            id: self.module.session.goal_policy_id.clone(),
            state: if self.module.session.goal_policy_id.is_some() {
                PolicyState::NotRun
            } else {
                PolicyState::NotConfigured
            },
        };
        report.stage = if goal.is_some() { "match" } else { "inspect" }.into();
        if let Err(e) = self.query(goal, operator, policy_input, &mut report) {
            self.module.session.lane.exclusive().take();
            report.outcome = Outcome::Incomplete;
            report.code = "query_error".into();
            report.reason = Some(format!("{e:#}"));
        }
        let ms = elapsed(start);
        report.timings_ms.verify += ms;
        report.timings_ms.total += ms;
        report
    }
    fn query(
        &mut self,
        goal: Option<&Goal>,
        operator: Option<&str>,
        policy_input: Option<&Value>,
        out: &mut TheoremReport,
    ) -> Result<()> {
        let module = &mut self.module;
        ensure!(
            policy_input.is_none() || module.session.goal_policy_id.is_some(),
            "the selected worker has no goal policy"
        );
        let mut context = None;
        let goal_path = if let Some(g) = goal {
            if let Some(op) = operator {
                ensure!(
                    module.session.supports_goal_applications,
                    "worker does not support applied goals"
                );
                out.goal = Some(hash(&serde_json::to_vec(&(
                    "leck.goal.application.v1",
                    op,
                    &g.key,
                ))?));
                out.goal_application = Some(GoalApplication {
                    operator: op.to_owned(),
                    argument: g.key.clone(),
                    argument_source: g.source.clone(),
                });
            } else {
                out.goal = Some(g.key.clone());
                out.goal_source = Some(g.source.clone());
            }
            context = match module.goal_context(g) {
                Ok(context) => context,
                Err(reason) => {
                    out.outcome = Outcome::Incomplete;
                    out.stage = "context".into();
                    out.code = "context_mismatch".into();
                    out.reason = Some(reason.to_string());
                    return Ok(());
                }
            };
            out.goal_cache_hit = Some(g.cache_hit);
            Some(module.goal_object(g)?)
        } else {
            None
        };
        let target = module.plan.nodes.last().context("missing target")?;
        let s = &mut module.session;
        let local = hash(&serde_json::to_vec(&(
            "leck.audit.local.v1",
            &target.key,
            &module.view,
            &self.name,
        ))?);
        let imports = AuditSlot::open(&s.aux, module.view.clone(), "import-audit")?;
        let owned = AuditSlot::open(&s.aux, local, "target-audit")?;
        let packs = if owned.snapshot.input.is_none() {
            Some(crate::audit_cache::SharedAudits::open(
                &s.aux,
                &s.foundation,
                s.lane
                    .exclusive()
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
        let mut request = json!({"query":{
            "theoremName": self.name, "context": context, "policyInput": policy_input, "goal":goal_path,"importsCache":imports.paths(),
            "targetCache":owned.paths(), "shared":packs.as_ref().map(|p|p.paths()).unwrap_or_default()
        }});
        if let Some(op) = operator {
            request["query"]["goalOperator"] = json!(op);
        }
        let lane = s
            .lane
            .exclusive()
            .as_mut()
            .context("verification worker is no longer available")?;
        let reply = lane.request(&request)?;
        out.outcome = match reply.state.as_str() {
            "verified" => Outcome::Verified,
            "rejected" => Outcome::Rejected,
            "incomplete" => {
                s.lane.exclusive().take();
                Outcome::Incomplete
            }
            other => anyhow::bail!("invalid query response {other}"),
        };
        let f = &reply.fields;
        if let Some(op) = operator
            && (out.outcome == Outcome::Verified || f.get("matchesGoal").is_some())
        {
            ensure!(
                f.get("goalOperator").and_then(Value::as_str) == Some(op),
                "worker did not confirm the requested goal operator"
            );
        }
        out.code = f
            .get("code")
            .and_then(Value::as_str)
            .unwrap_or("worker_error")
            .to_owned();
        match out.code.as_str() {
            "wrong_owner" | "not_a_theorem" | "unknown_theorem" => out.stage = "theorem".into(),
            "incomplete_axiom_audit" => out.stage = "audit".into(),
            "host_policy" | "policy_error" => out.stage = "policy".into(),
            "context_mismatch" => out.stage = "context".into(),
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
        if out.goal_policy.id.is_some() && goal.is_some() {
            out.goal_policy.state = match out.code.as_str() {
                "matched" => PolicyState::Passed,
                "host_policy" => PolicyState::Rejected,
                "policy_error" => PolicyState::Incomplete,
                _ => PolicyState::NotRun,
            };
        }
        if out.outcome == Outcome::Verified {
            ensure!(
                out.axioms.is_some()
                    && out.ty.is_some()
                    && (goal.is_none() || out.matches_goal == Some(true)),
                "incomplete theorem result from worker"
            );
        } else {
            out.reason = Some(reply.reason.unwrap_or_else(|| out.code.clone()));
        }
        out.policy = reply.policy;
        let mut waited =
            imports.commit(f.get("writeImports").and_then(Value::as_bool) == Some(true))?;
        waited += owned.commit(f.get("writeTarget").and_then(Value::as_bool) == Some(true))?;
        if let Some(packs) = packs
            && f.get("writeTarget").is_some()
        {
            waited += packs.commit()?;
        }
        out.query_ms.insert("audit_lock_wait".into(), waited);
        Ok(())
    }
}

pub fn query_theorem(req: &VerifyRequest, name: &str, goal_file: Option<&Path>) -> TheoremReport {
    query_theorem_in(req, name, goal_file, None, None)
}

/// Query a single target with an optional independent specification and per-request policy input.
pub fn query_theorem_in(
    req: &VerifyRequest,
    name: &str,
    goal_file: Option<&Path>,
    context: Option<&str>,
    policy_input: Option<&Value>,
) -> TheoremReport {
    query_theorem_with_goal_limits(
        req,
        name,
        goal_file,
        context,
        policy_input,
        GoalLimits::default(),
    )
}

/// Query a theorem with explicit limits for elaborating its expected proposition.
pub fn query_theorem_with_goal_limits(
    req: &VerifyRequest,
    name: &str,
    goal_file: Option<&Path>,
    context: Option<&str>,
    policy_input: Option<&Value>,
    limits: GoalLimits,
) -> TheoremReport {
    crate::Kernel::Official.query_theorem_with_goal_limits(
        req,
        name,
        goal_file,
        context,
        policy_input,
        limits,
    )
}

impl crate::Kernel {
    /// Query a theorem with this checker and explicit elaboration limits.
    pub fn query_theorem_with_goal_limits(
        self,
        req: &VerifyRequest,
        name: &str,
        goal_file: Option<&Path>,
        context: Option<&str>,
        policy_input: Option<&Value>,
        limits: GoalLimits,
    ) -> TheoremReport {
        let start = Instant::now();
        if let Err(e) = single_target(req) {
            return TheoremReport::incomplete(name, "setup", e.to_string());
        }
        let mut session = match Session::open_with_kernel(req, SessionLimits::default(), self) {
            Ok(s) => s,
            Err(e) => return TheoremReport::incomplete(name, "setup", format!("{e:#}")),
        };
        if let Err(e) = session.set_goal_limits(limits) {
            return TheoremReport::incomplete(name, "setup", e.to_string());
        }
        if policy_input.is_some() && session.goal_policy_id.is_none() {
            return TheoremReport::incomplete(
                name,
                "setup",
                "the selected worker has no goal policy".into(),
            );
        }
        let goal_start = Instant::now();
        if goal_file.is_none() && (context.is_some() || policy_input.is_some()) {
            return TheoremReport::incomplete(
                name,
                "setup",
                "context and policy input require a goal".into(),
            );
        }
        let text = match goal_file.map(fs::read_to_string).transpose() {
            Ok(text) => text,
            Err(e) => {
                return TheoremReport::incomplete(
                    name,
                    "goal",
                    format!("reading expected proposition: {e}"),
                );
            }
        };
        let mut goal = match text
            .as_deref()
            .filter(|_| context.is_none())
            .map(|t| session.prepare_goal(t))
            .transpose()
        {
            Ok(g) => g,
            Err(e) => return TheoremReport::incomplete(name, "goal", format!("{e:#}")),
        };
        let mut goal_ms = elapsed(goal_start);
        let mut module = match session.verify_module(req) {
            Ok(m) => m,
            Err(r) => return TheoremReport::initial(*r, name),
        };
        if let (Some(ctx), Some(text)) = (context, text.as_deref()) {
            let began = Instant::now();
            match module.prepare_imported_goal(ctx, text) {
                Ok(g) => goal = Some(g),
                Err(e) => {
                    let mut r = TheoremReport::initial(module.report.clone(), name);
                    r.outcome = Outcome::Incomplete;
                    r.stage = "context".into();
                    r.code = "context_error".into();
                    r.reason = Some(format!("{e:#}"));
                    return r;
                }
            }
            goal_ms += elapsed(began);
        }
        let mut t = module.theorem(name);
        let mut report = match (goal.as_ref(), policy_input) {
            (Some(g), Some(input)) => t.check_with_policy(g, input),
            (Some(g), None) => t.check(g),
            (None, _) => t.inspect(),
        };
        report.timings_ms.total = elapsed(start);
        if goal_file.is_some() {
            report.query_ms.insert("goal".into(), goal_ms);
        }
        report
    }
}

/// Query a theorem against a frozen goal previously issued by `leck goal` into `req.artifact_dir`.
pub fn query_theorem_with_goal_id(
    req: &VerifyRequest,
    name: &str,
    goal_id: &str,
    policy_input: Option<&Value>,
) -> TheoremReport {
    crate::Kernel::Official.query_theorem_with_goal_id(req, name, goal_id, policy_input)
}

impl crate::Kernel {
    /// Query a verified theorem against a frozen goal using this checker.
    pub fn query_theorem_with_goal_id(
        self,
        req: &VerifyRequest,
        name: &str,
        goal_id: &str,
        policy_input: Option<&Value>,
    ) -> TheoremReport {
        let start = Instant::now();
        if let Err(e) = single_target(req) {
            return TheoremReport::incomplete(name, "setup", e.to_string());
        }
        let mut session = match Session::open_with_kernel(req, SessionLimits::default(), self) {
            Ok(s) => s,
            Err(e) => return TheoremReport::incomplete(name, "setup", format!("{e:#}")),
        };
        if policy_input.is_some() && session.goal_policy_id.is_none() {
            return TheoremReport::incomplete(
                name,
                "setup",
                "the selected worker has no goal policy".into(),
            );
        }
        let goal_start = Instant::now();
        let goal = match session.load_goal_by_id(goal_id) {
            Ok(g) => g,
            Err(e) => return TheoremReport::incomplete(name, "goal", format!("{e:#}")),
        };
        let goal_ms = elapsed(goal_start);
        let mut module = match session.verify_module(req) {
            Ok(m) => m,
            Err(r) => return TheoremReport::initial(*r, name),
        };
        let mut t = module.theorem(name);
        let mut report = match policy_input {
            Some(input) => t.check_with_policy(&goal, input),
            None => t.check(&goal),
        };
        report.timings_ms.total = elapsed(start);
        report.query_ms.insert("goal".into(), goal_ms);
        report
    }
}
