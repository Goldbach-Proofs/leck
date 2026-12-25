//! Incremental verification with a pinned Lean kernel worker.
//!
//! ```no_run
//! use leck::{Inputs, TargetReplay, VerifyRequest, verify};
//! use std::path::PathBuf;
//!
//! let request = VerifyRequest {
//!     inputs: Inputs::LakeProject {
//!         directory: PathBuf::from("."),
//!         target: Some("+Example.Main".into()),
//!         no_build: false,
//!     },
//!     artifact_dir: PathBuf::from("/var/cache/leck"),
//!     jobs: 2,
//!     threads_per_module: 1,
//!     target_replay: TargetReplay::Fresh,
//!     output: None,
//!     worker: None,
//! };
//! let report = verify(&request);
//! println!("{:?}", report.outcome);
//! ```
mod audit_cache;
mod goal;
mod goal_env;
mod model;
mod pinned;
mod prepare;
mod process;
mod query;
mod store;

use anyhow::{Context, Result, ensure};
pub use goal::{
    GoalCommandRequest, GoalReport, GoalTimings, GoalWarmRequest, check_goal, warm_goal_env,
};
pub use goal_env::WarmGoalEnvReport;
mod kernel;
pub use kernel::Kernel;
pub use model::*;
pub use pinned::PinnedImports;
use prepare::{Plan, elapsed};
use process::{Dependency, Worker};
pub use query::*;
use std::collections::VecDeque;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{OnceLock, mpsc};
use std::time::Instant;
use store::{Claim, Record, Store};

/// Prefix for structured per-module progress events emitted on stderr when `--progress jsonl` is enabled.
pub const PROGRESS_PREFIX: &str = "@leck-progress ";

static PROGRESS_JSONL: AtomicBool = AtomicBool::new(false);

/// Enable or disable structured JSONL progress output on stderr (`@leck-progress {...}`).
pub fn set_progress_jsonl(enabled: bool) {
    PROGRESS_JSONL.store(enabled, Ordering::Relaxed);
}

pub(crate) fn progress_jsonl_enabled() -> bool {
    if PROGRESS_JSONL.load(Ordering::Relaxed) {
        return true;
    }
    static ENV_ENABLED: OnceLock<bool> = OnceLock::new();
    *ENV_ENABLED.get_or_init(|| {
        std::env::var("LECK_PROGRESS")
            .ok()
            .is_some_and(|v| v.eq_ignore_ascii_case("jsonl"))
    })
}

pub(crate) fn emit_progress(event: serde_json::Value) {
    if !progress_jsonl_enabled() {
        return;
    }
    if let Ok(line) = serde_json::to_string(&event) {
        let stderr = std::io::stderr();
        let mut handle = stderr.lock();
        let _ = writeln!(handle, "{PROGRESS_PREFIX}{line}");
        let _ = handle.flush();
    }
}

pub(crate) fn emit_plan(req: &VerifyRequest, plan: &Plan, prepare_ms: u64) {
    if !progress_jsonl_enabled() {
        return;
    }
    let mut event = serde_json::json!({
        "event": "plan",
        "total": plan.nodes.len(),
        "targets": plan.targets,
        "lanes": req.jobs.min(plan.nodes.len().max(1)),
        "threads": req.threads_per_module,
        "prepare_ms": prepare_ms,
    });
    if std::env::var_os("LECK_PROGRESS_PLAN").is_some_and(|value| value == "1") {
        event["plan_schema"] = serde_json::json!(1);
        event["kernel"] = serde_json::json!(plan.kernel);
        event["baseline"] = serde_json::json!({
            "identity": plan.baseline.identity,
            "modules": plan.baseline.modules,
        });
        event["modules"] = serde_json::Value::Array(
            plan.nodes
                .iter()
                .map(|node| {
                    serde_json::json!({
                        "name": node.name,
                        "key": node.key,
                        "target": plan.targets.contains(&node.name),
                    })
                })
                .collect(),
        );
    }
    emit_progress(event);
}

fn olean_parts_bytes(parts: &[PathBuf]) -> u64 {
    parts
        .iter()
        .map(|p| std::fs::metadata(p).map(|m| m.len()).unwrap_or(0))
        .sum()
}

fn emit_module_done(lane: usize, target: bool, olean_bytes: u64, report: &ModuleReport) {
    if !progress_jsonl_enabled() {
        return;
    }
    let mut event = serde_json::json!({
        "event": "module_done",
        "lane": lane,
        "module": report.name,
        "target": target,
        "state": report.state,
        "duration_ms": report.duration_ms,
        "restore_ms": report.restore_ms,
        "read_ms": report.read_ms,
        "replay_ms": report.replay_ms,
        "save_ms": report.save_ms,
        "lock_wait_ms": report.lock_wait_ms,
        "declarations": report.declarations,
        "olean_bytes": olean_bytes,
        "worker_rss_bytes": report.worker_rss_bytes,
        "reason": report.reason,
    });
    if let Some(provenance) = &report.hybrid {
        event["hybrid"] = serde_json::json!(provenance);
    }
    emit_progress(event);
}

type Completed = (ModuleReport, Option<Record>);

impl Record {
    fn check_kernel(&self, kernel: Kernel) -> Result<()> {
        ensure!(
            self.hybrid.is_some() == (kernel == Kernel::Hybrid),
            "cached replay policy mismatch"
        );
        Ok(())
    }

    fn reused_report(&self, kernel: Kernel) -> Result<ModuleReport> {
        self.check_kernel(kernel)?;
        let mut report = module_report(&self.module, State::Reused, None);
        report.key = Some(self.key.clone());
        report.hybrid = self.hybrid.clone();
        Ok(report)
    }
}

struct Job {
    index: usize,
    lane: usize,
    retain: bool,
    lazy_foundation: bool,
}

fn module_report(name: &str, state: State, reason: Option<String>) -> ModuleReport {
    ModuleReport {
        name: name.into(),
        state,
        reason,
        hybrid: None,
        key: None,
        replay_count: 0,
        duration_ms: 0,
        lock_wait_ms: 0,
        started_us: 0,
        finished_us: 0,
        declarations: None,
        restore_ms: None,
        read_ms: None,
        replay_ms: None,
        save_ms: None,
        worker_rss_bytes: None,
        spans: Vec::new(),
        policy: serde_json::Value::Null,
        module_policy: None,
    }
}

// Only the failing module crosses this boundary. The caller still owns its
// original plan, pinned inputs, dependency objects and publication lock.
fn retry_official(
    plan: &Plan,
    job: &Job,
    deps: &[Dependency],
    target: bool,
    output: &Path,
    worker: &mut Option<Worker>,
) -> Result<(process::Reply, Option<u64>)> {
    // Release the original worker before waiting. A verifier process may have
    // several lanes, but only one is allowed to run an official retry at once.
    static SLOT: std::sync::Mutex<()> = std::sync::Mutex::new(());
    worker.take();
    let _permit = SLOT
        .lock()
        .map_err(|_| anyhow::anyhow!("official retry slot unavailable"))?;
    let mut official = Worker::start(
        &plan.worker,
        &plan.sysroot,
        &plan.baseline,
        1,
        Kernel::Official,
        job.lazy_foundation,
    )?;
    let reply = official.check(
        &plan.nodes[job.index],
        deps,
        1,
        target,
        &process::CheckOutput {
            path: output,
            retain: job.retain,
            cached: None,
        },
    )?;
    ensure!(
        reply.state != "reused" && (reply.state != "replayed" || reply.replay_count > 0),
        "official retry did not replay the module"
    );
    let rss = official.resident_bytes();
    // A theorem query must inspect exactly the environment that passed.
    // Session::rotate_lane retires it before the next module.
    if job.retain && reply.state == "replayed" {
        *worker = Some(official);
    }
    Ok((reply, rss))
}

fn check_one(
    req: &VerifyRequest,
    plan: &Plan,
    store: &Store,
    worker: &mut Option<Worker>,
    job: Job,
    resolve_dependencies: impl FnOnce() -> Result<Vec<Dependency>>,
) -> Result<Completed> {
    let start = Instant::now();
    let node = &plan.nodes[job.index];
    let target = plan.targets.binary_search(&node.name).is_ok();
    let olean_bytes = if progress_jsonl_enabled() {
        olean_parts_bytes(&node.parts)
    } else {
        0
    };
    let direct = node
        .direct
        .iter()
        .map(|&d| plan.nodes[d].key.clone())
        .collect::<Vec<_>>();
    let reusable = !target || (req.target_replay == TargetReplay::Reuse && !plan.policy);
    let (cached, writer, wait_ms, reason) = if reusable {
        match store.claim(&node.key, &node.name, &direct)? {
            Claim::Hit(record, waited) => (Some(record), None, waited, None),
            Claim::Build(lock, reason) => {
                let waited = lock.wait_ms;
                (None, Some(lock), waited, reason)
            }
        }
    } else {
        (None, None, 0, None)
    };
    if let Some(record) = &cached {
        if !job.retain {
            let mut report = record.reused_report(plan.kernel)?;
            report.duration_ms = elapsed(start);
            report.lock_wait_ms = wait_ms;
            emit_module_done(job.lane, target, olean_bytes, &report);
            return Ok((report, cached));
        }
        record.check_kernel(plan.kernel)?;
    }
    // Only replay and retained queries need the full transitive closure.
    let deps = resolve_dependencies()?;
    emit_progress(serde_json::json!({
        "event": "module_start",
        "lane": job.lane,
        "module": node.name,
        "target": target,
        "olean_bytes": olean_bytes,
    }));
    if worker.is_none() {
        *worker = Some(Worker::start(
            &plan.worker,
            &plan.sysroot,
            &plan.baseline,
            req.threads_per_module,
            plan.kernel,
            job.lazy_foundation,
        )?);
    }
    let mut tmp = store.temporary()?;
    let active = worker.as_mut().context("worker unavailable")?;
    ensure!(
        active.kernel() == plan.kernel.primary(),
        "unexpected replay authority"
    );
    let mut reply = active.check(
        node,
        &deps,
        req.threads_per_module,
        target,
        &process::CheckOutput {
            path: &tmp,
            retain: job.retain,
            cached: cached.as_ref().map(|rec| store.object(&rec.object)),
        },
    )?;
    let mut hybrid = cached.as_ref().and_then(|record| record.hybrid.clone());
    let mut retry_rss = None;
    if plan.kernel == Kernel::Hybrid && cached.is_none() {
        if reply.replay_limit {
            let reason = reply
                .reason
                .take()
                .context("missing Rust replay diagnostic")?;
            emit_progress(serde_json::json!({
                "event":"kernel_fallback", "module":node.name, "lane":job.lane,
                "from":"independent", "to":"official", "threads":1, "reason":reason,
            }));
            let attempts = reply.replay_count;
            // Never publish a file touched by the interrupted checker.
            tmp = store.temporary()?;
            (reply, retry_rss) = retry_official(plan, &job, &deps, target, &tmp, worker)
                .unwrap_or_else(|e| {
                    (
                        process::Reply::incomplete(format!("official retry: {e:#}"), 0),
                        None,
                    )
                });
            reply.replay_count += attempts;
            hybrid = Some(HybridReplay::Official {
                independent_reason: reason,
            });
        } else if reply.replay_count > 0 {
            hybrid = Some(HybridReplay::Independent);
        }
    }
    let state = match reply.state.as_str() {
        "replayed" => State::Replayed,
        "reused" if cached.is_some() => State::Reused,
        "rejected" => State::Rejected,
        "incomplete" => State::Incomplete,
        other => anyhow::bail!("unexpected worker state {other}"),
    };
    let worker_rss = retry_rss.or_else(|| worker.as_ref().and_then(Worker::resident_bytes));
    if state == State::Incomplete {
        worker.take();
    }
    let mut report = module_report(&node.name, state, reply.reason.or(reason));
    report.hybrid = hybrid;
    report.lock_wait_ms = wait_ms;
    report.key = Some(node.key.clone());
    report.replay_count = reply.replay_count;
    report.declarations = reply
        .fields
        .get("declarations")
        .and_then(serde_json::Value::as_u64)
        .map(|n| n as usize);
    report.restore_ms = reply
        .fields
        .get("restoreMs")
        .and_then(serde_json::Value::as_u64);
    report.read_ms = reply
        .fields
        .get("readMs")
        .and_then(serde_json::Value::as_u64);
    report.replay_ms = reply
        .fields
        .get("replayMs")
        .and_then(serde_json::Value::as_u64);
    report.save_ms = reply
        .fields
        .get("saveMs")
        .and_then(serde_json::Value::as_u64);
    report.worker_rss_bytes = worker_rss;
    report.spans = reply.spans;
    report.policy = reply.policy;
    if target && plan.policy {
        let decision = if matches!(state, State::Replayed | State::Reused) {
            PolicyState::Passed
        } else if reply
            .fields
            .get("modulePolicyRejected")
            .and_then(serde_json::Value::as_bool)
            == Some(true)
        {
            PolicyState::Rejected
        } else if plan.module_policy_id.is_some() {
            PolicyState::NotRun
        } else {
            PolicyState::Unknown
        };
        report.module_policy = Some(PolicyResult {
            id: plan.module_policy_id.clone(),
            state: decision,
        });
    }
    let record = if state == State::Replayed {
        let publish = || -> Result<Record> {
            let object = store.prepare_object(tmp)?;
            let _writer = match writer {
                Some(lock) => lock,
                None => {
                    let lock = store.lock(&node.key)?;
                    report.lock_wait_ms += lock.wait_ms;
                    lock
                }
            };
            store.publish_prepared(object, &node.name, &node.key, direct, report.hybrid.clone())
        };
        match publish() {
            Ok(record) => Some(record),
            Err(e) => {
                report.state = State::Incomplete;
                report.reason = Some(format!("publishing verification record: {e:#}"));
                None
            }
        }
    } else if state == State::Reused {
        cached
    } else {
        None
    };
    report.duration_ms = elapsed(start);
    emit_module_done(job.lane, target, olean_bytes, &report);
    Ok((report, record))
}

// A failed startup or protocol exchange must finish the module in both
// ordinary dispatch and the retained theorem lane.
fn failed_job(plan: &Plan, index: usize, lane: usize, error: anyhow::Error) -> Completed {
    let name = &plan.nodes[index].name;
    let report = module_report(name, State::Incomplete, Some(format!("{error:#}")));
    emit_module_done(lane, plan.targets.binary_search(name).is_ok(), 0, &report);
    (report, None)
}

/// A query checks the prefix before its retained target. After an incomplete
/// import, starting more workers cannot produce a verdict for that target.
/// Whole-project verification still reports every independent branch.
fn dispatch(
    req: &VerifyRequest,
    plan: &Plan,
    store: &Store,
    query_target: Option<usize>,
) -> Result<Vec<Completed>> {
    let count = query_target.unwrap_or(plan.nodes.len());
    let origin = Instant::now();
    let lanes = req.jobs.min(count);
    // The scheduler publishes each result before making its dependents ready.
    // Lanes can then read the completed closure without waiting on other jobs.
    let results: Vec<OnceLock<Completed>> = (0..count).map(|_| OnceLock::new()).collect();
    let mut remaining = vec![0usize; count];
    let mut users = vec![Vec::new(); count];
    let mut ready = VecDeque::new();
    for (i, n) in plan.nodes.iter().take(count).enumerate() {
        remaining[i] = n.direct.len();
        for &d in &n.direct {
            users[d].push(i);
        }
        if n.direct.is_empty() {
            ready.push_back(i);
        }
    }
    std::thread::scope(|scope| -> Result<()> {
        let (tx, rx) = mpsc::channel();
        let mut queues = Vec::new();
        let results = &results;
        for lane in 0..lanes {
            let (send, recv) = mpsc::channel::<Job>();
            queues.push(send);
            let reply = tx.clone();
            scope.spawn(move || {
                let mut worker = None;
                while let Ok(job) = recv.recv() {
                    let index = job.index;
                    let started = origin.elapsed().as_micros() as u64;
                    let mut result = check_one(req, plan, store, &mut worker, job, || {
                        dependencies_for(plan, store, index, results)
                    })
                    .unwrap_or_else(|e| {
                        worker.take();
                        failed_job(plan, index, lane, e)
                    });
                    result.0.started_us = started;
                    result.0.finished_us = origin.elapsed().as_micros() as u64;
                    if reply.send((index, lane, result)).is_err() {
                        break;
                    }
                }
            });
        }
        drop(tx);
        let mut idle: Vec<usize> = (0..lanes).rev().collect();
        let mut completed = 0;
        let mut stopped_by: Option<usize> = None;
        while completed < count {
            let mut finished = None;
            while !idle.is_empty() && !ready.is_empty() {
                let index = ready.pop_front().unwrap();
                let n = &plan.nodes[index];
                let blocked = if let Some(d) = stopped_by {
                    Some(format!(
                        "query stopped after incomplete import {}",
                        plan.nodes[d].name
                    ))
                } else {
                    n.direct
                        .iter()
                        .find(|&&d| results[d].get().is_none_or(|r| r.1.is_none()))
                        .map(|&d| format!("blocked by {}", plan.nodes[d].name))
                };
                if let Some(cause) = blocked {
                    let rep = module_report(&n.name, State::Blocked, Some(cause));
                    let is_target = plan.targets.binary_search(&n.name).is_ok();
                    emit_module_done(0, is_target, 0, &rep);
                    finished = Some((index, (rep, None)));
                    break;
                }
                let lane = idle.pop().unwrap();
                queues[lane]
                    .send(Job {
                        index,
                        lane,
                        retain: false,
                        lazy_foundation: true,
                    })
                    .context("worker queue closed")?;
            }
            let (index, result) = if let Some(f) = finished {
                f
            } else {
                ensure!(idle.len() < lanes, "dependency scheduler stalled");
                let (index, lane, result) = rx.recv().context("worker exited")?;
                idle.push(lane);
                (index, result)
            };
            // Let active lanes finish and preserve the first failure as
            // the reason for skipping work still in the queue.
            if query_target.is_some() && result.0.state == State::Incomplete {
                stopped_by.get_or_insert(index);
            }
            results[index]
                .set(result)
                .map_err(|_| anyhow::anyhow!("duplicate verification result"))?;
            completed += 1;
            for &u in &users[index] {
                remaining[u] -= 1;
                if remaining[u] == 0 {
                    ready.push_back(u);
                }
            }
        }
        drop(queues);
        Ok(())
    })?;
    results
        .into_iter()
        .map(|r| r.into_inner().context("missing verification result"))
        .collect()
}

fn dependencies_for(
    plan: &Plan,
    store: &Store,
    index: usize,
    results: &[OnceLock<Completed>],
) -> Result<Vec<Dependency>> {
    plan.nodes[index]
        .closure
        .iter()
        .map(|&d| {
            let rec = results[d]
                .get()
                .and_then(|r| r.1.as_ref())
                .context("missing dependency result")?;
            let dependency = &plan.nodes[d];
            Ok(Dependency {
                key: dependency.key.clone(),
                name: dependency.name.clone(),
                object: store.object(&rec.object),
                parts: dependency.parts.clone(),
            })
        })
        .collect()
}

fn run(req: &VerifyRequest, kernel: Kernel) -> Result<Report> {
    let start = Instant::now();
    let plan = Plan::resolve_in(req, None, None, kernel)?;
    let store = Store::open(&req.artifact_dir)?;
    let prepared = elapsed(start);
    emit_plan(req, &plan, prepared);
    let verify_start = Instant::now();
    let done = dispatch(req, &plan, &store, None)?;
    finish_report(req, &plan, done, start, prepared, verify_start)
}

fn finish_report(
    req: &VerifyRequest,
    plan: &Plan,
    done: Vec<Completed>,
    start: Instant,
    prepared: u64,
    verify_start: Instant,
) -> Result<Report> {
    let mut reason = None;
    let mut outcome = if done.iter().any(|r| r.0.state == State::Incomplete) {
        Outcome::Incomplete
    } else if done.iter().any(|r| r.0.state == State::Rejected) {
        Outcome::Rejected
    } else {
        Outcome::Verified
    };
    if outcome == Outcome::Verified
        && let Some(path) = &req.output
    {
        let r = done
            .iter()
            .find(|r| r.0.name == plan.targets[0])
            .and_then(|r| r.1.as_ref())
            .context("missing output record")?;
        if let Err(e) = store::write_record(path, r) {
            outcome = Outcome::Incomplete;
            reason = Some(format!("exporting record to {}: {e:#}", path.display()));
        }
    }
    Ok(Report {
        kernel: (plan.kernel == Kernel::Hybrid).then_some(plan.kernel),
        outcome,
        targets: plan.targets.clone(),
        modules: done.into_iter().map(|r| r.0).collect(),
        timings_ms: Timings {
            build: plan.build_ms,
            prepare: prepared.saturating_sub(plan.build_ms),
            verify: elapsed(verify_start),
            total: elapsed(start),
        },
        reason,
    })
}

pub fn verify(request: &VerifyRequest) -> Report {
    Kernel::Official.verify(request)
}

impl Kernel {
    /// Verify a request using this backend, including all project dependencies.
    pub fn verify(self, request: &VerifyRequest) -> Report {
        run(request, self).unwrap_or_else(|e| Report::incomplete(format!("{e:#}")))
    }
}

pub fn default_store() -> Result<PathBuf> {
    if let Some(dir) = std::env::var_os("XDG_CACHE_HOME").filter(|d| Path::new(d).is_absolute()) {
        return Ok(PathBuf::from(dir).join("leck"));
    }
    #[cfg(windows)]
    if let Some(dir) = std::env::var_os("LOCALAPPDATA") {
        return Ok(PathBuf::from(dir).join("leck"));
    }
    let home =
        std::env::var_os("HOME").context("set --artifact-dir to select a verification store")?;
    Ok(PathBuf::from(home).join(".cache/leck"))
}

#[test]
fn only_valid_non_retained_hits_skip_replay_dependencies() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let store = Store::open(dir.path())?;
    let key = store::hash(b"input");
    let mut plan = Plan {
        kernel: Kernel::Official,
        targets: vec!["Example".into()],
        nodes: vec![prepare::Node {
            name: "Example".into(),
            key: key.clone(),
            parts: vec![],
            hashes: vec![],
            imports: vec![],
            direct: vec![],
            closure: vec![],
            external: vec![],
        }],
        sysroot: dir.path().into(),
        baseline: Baseline::default(),
        worker: dir.path().join("unused"),
        policy: false,
        module_policy_id: None,
        queries: false,
        pinned: false,
        build_ms: 0,
        _snapshots: None,
    };
    let check = |plan: &Plan, target_replay, retain| {
        let req = VerifyRequest {
            inputs: Inputs::LakeProject {
                directory: dir.path().into(),
                target: None,
                no_build: true,
            },
            artifact_dir: dir.path().into(),
            jobs: 1,
            threads_per_module: 1,
            target_replay,
            output: None,
            worker: None,
        };
        let job = Job {
            index: 0,
            lane: 0,
            retain,
            lazy_foundation: true,
        };
        check_one(&req, plan, &store, &mut None, job, || {
            anyhow::bail!("requested replay dependencies")
        })
    };
    let miss = "requested replay dependencies";
    use TargetReplay::{Fresh, Reuse};
    assert_eq!(check(&plan, Reuse, false).unwrap_err().to_string(), miss);
    let tmp = store.temporary()?;
    std::fs::write(&tmp, b"certificate")?;
    let record = store.publish(tmp, "Example", &key, vec![])?;
    assert_eq!(check(&plan, Reuse, false)?.0.state, State::Reused);
    assert_eq!(check(&plan, Reuse, true).unwrap_err().to_string(), miss);
    assert_eq!(check(&plan, Fresh, false).unwrap_err().to_string(), miss);
    plan.kernel = Kernel::Hybrid;
    assert_eq!(
        check(&plan, Reuse, false).unwrap_err().to_string(),
        "cached replay policy mismatch"
    );
    plan.kernel = Kernel::Official;
    std::fs::write(store.object(&record.object), b"CERTIFICATE")?;
    assert_eq!(check(&plan, Reuse, false).unwrap_err().to_string(), miss);
    Ok(())
}
