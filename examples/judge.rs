//! A serial JSON Lines consumer with one reusable worker and an operator-selected authority.
use anyhow::{Context, Result, ensure};
use clap::Parser;
use leck::{
    Goal, Inputs, InspectionResult, Outcome, PinnedImports, PreparedModules, Session,
    SessionConfig, TargetReplay, VerifyRequest,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::fs::{self, File};
use std::io::{BufRead, BufReader};
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

#[derive(Debug)]
struct PreparingGoal;

impl std::fmt::Display for PreparingGoal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("preparing the expected proposition")
    }
}

#[derive(Parser)]
#[command(about = "Verify independent requests in one reusable Lean session")]
struct Args {
    /// Keep a clean elaboration environment for deterministic, issuer-owned foundation goals.
    #[arg(long)]
    reuse_goal_environment: bool,
    /// Lean heartbeat limit for elaborating expected propositions.
    #[arg(long, value_name = "N")]
    goal_max_heartbeats: Option<u32>,
    /// Lean recursion depth for elaborating expected propositions.
    #[arg(long, value_name = "N")]
    goal_max_rec_depth: Option<u32>,
    /// Directory selecting the Lean toolchain. Defaults to the current working directory.
    #[arg(long, value_name = "DIR", default_value = ".")]
    toolchain_dir: PathBuf,
    /// Operator-owned manifest selecting the session foundation.
    #[arg(long, conflicts_with_all = ["pin_imports", "warm_imports"])]
    authority: Option<PathBuf>,
    /// Verify and snapshot these imports before reading requests.
    #[arg(long, value_name = "MANIFEST", conflicts_with = "warm_imports")]
    pin_imports: Option<PathBuf>,
    /// Also restore this dependency prefix in the first worker.
    #[arg(long, value_name = "MANIFEST")]
    warm_imports: Option<PathBuf>,
    /// Open and warm a controller-admitted, read-only import snapshot.
    #[arg(long, value_name = "DIR", requires_all = ["snapshot_id", "authority"], conflicts_with_all = ["pin_imports", "warm_imports"])]
    readonly_imports: Option<PathBuf>,
    /// Snapshot identity supplied by its trusted publisher.
    #[arg(long, requires = "readonly_imports")]
    snapshot_id: Option<String>,
    /// Replace the worker between requests after this many verified targets.
    #[arg(long)]
    max_requests: Option<NonZeroUsize>,
    #[arg(short = 'j', long, default_value = "1")]
    jobs: NonZeroUsize,
    #[arg(short = 't', long, default_value = "1")]
    threads_per_module: NonZeroUsize,
    /// JSON Lines input. Manifest and goal paths are relative to this file.
    #[arg(long, value_name = "FILE", conflicts_with_all = ["goal", "submissions"])]
    requests: Option<PathBuf>,
    /// Trusted kernel artifact store.
    store: PathBuf,
    /// Single-goal positional form retained for published benchmark scripts.
    #[arg(required_unless_present = "requests")]
    goal: Option<PathBuf>,
    #[arg(requires = "goal", value_name = "MANIFEST THEOREM", num_args = 0..)]
    submissions: Vec<String>,
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "lowercase", deny_unknown_fields)]
enum Operation {
    Verify {
        id: String,
        manifest: PathBuf,
    },
    Inspect {
        id: String,
        manifest: PathBuf,
        theorem: String,
    },
    Match {
        id: String,
        manifest: PathBuf,
        theorem: String,
        expect: PathBuf,
        context: Option<String>,
        policy_input: Option<Value>,
        /// A named inspector returning an ordered JSON array of premise texts for this reference.
        inspect_premises_with: Option<String>,
    },
}

fn request(manifest: &Path, args: &Args) -> Result<VerifyRequest> {
    Ok(VerifyRequest {
        inputs: Inputs::PreparedModules(PreparedModules::read(manifest)?),
        artifact_dir: args.store.clone(),
        jobs: args.jobs.get(),
        threads_per_module: args.threads_per_module.get(),
        target_replay: TargetReplay::Fresh,
        output: None,
        worker: None,
    })
}

fn execute(
    session: &mut Session,
    imports: Option<&PinnedImports>,
    args: &Args,
    base: &Path,
    op: Operation,
    shared_goal: Option<&Goal>,
) -> Result<(Value, u8, usize)> {
    let (id, path) = match &op {
        Operation::Verify { id, manifest }
        | Operation::Inspect { id, manifest, .. }
        | Operation::Match { id, manifest, .. } => (id, manifest),
    };
    ensure!(!id.is_empty(), "request id must be nonempty");
    let req = request(&base.join(path), args)?;
    let text = match &op {
        Operation::Match { expect, .. } if shared_goal.is_none() => {
            Some(fs::read_to_string(base.join(expect)).context("reading expected proposition")?)
        }
        _ => None,
    };
    let issued = match (&op, text.as_deref()) {
        (Operation::Match { context: None, .. }, Some(t)) => {
            Some(session.prepare_goal(t).context(PreparingGoal)?)
        }
        _ => None,
    };
    let verified = match imports {
        Some(pin) => session.verify_with_imports(pin, &req),
        None => session.verify_module(&req),
    };
    let mut module = match verified {
        Ok(module) => module,
        Err(report) => return Ok((serde_json::to_value(&report)?, report.exit_code(), 0)),
    };
    let pinned = module.pinned_imports();
    let report = match op {
        Operation::Verify { .. } => return Ok((serde_json::to_value(module.report())?, 0, pinned)),
        Operation::Inspect { theorem, .. } => module.theorem(&theorem).inspect(),
        Operation::Match {
            theorem,
            context,
            policy_input,
            inspect_premises_with,
            ..
        } => {
            let contextual;
            let reference = if let Some(name) = &context {
                contextual = module
                    .prepare_imported_goal(name, text.as_deref().context("missing proposition")?)
                    .context(PreparingGoal)?;
                &contextual
            } else {
                shared_goal.or(issued.as_ref()).context("missing goal")?
            };
            if let Some(id) = inspect_premises_with {
                let input = policy_input
                    .as_ref()
                    .context("inspection requires a final goal policy input")?;
                let inspection = module
                    .theorem(&theorem)
                    .inspect_with(&id, reference, input)?;
                let mut report = match &inspection.result {
                    InspectionResult::Inspected { value } => {
                        let premises: Vec<String> = serde_json::from_value(value.clone())?;
                        ensure!(!premises.is_empty(), "the inspector returned no premises");
                        let effective = reference.source().implication_text(&premises);
                        let goal = match &context {
                            Some(name) => module.prepare_imported_goal(name, &effective),
                            None => module.prepare_goal(&effective),
                        }
                        .context(PreparingGoal)?;
                        let checked = module.theorem(&theorem).check_with_policy(&goal, input);
                        (serde_json::to_value(&checked)?, checked.exit_code())
                    }
                    InspectionResult::Rejected { code, reason } => (
                        json!({"module_outcome":module.report().outcome,"modules":module.report().modules,
                            "outcome":Outcome::Rejected,"stage":"inspection","code":code,"reason":reason}),
                        1,
                    ),
                };
                report.0["inspection"] = serde_json::to_value(inspection)?;
                return Ok((report.0, report.1, pinned));
            }
            let mut selected = module.theorem(&theorem);
            match policy_input {
                Some(input) => selected.check_with_policy(reference, &input),
                None => selected.check(reference),
            }
        }
    };
    Ok((serde_json::to_value(&report)?, report.exit_code(), pinned))
}

fn process_line(
    session: &mut Session,
    pin: Option<&PinnedImports>,
    args: &Args,
    base: &Path,
    raw: Result<Value>,
    line: usize,
    goal: Option<&Goal>,
) -> u8 {
    let start = Instant::now();
    let id = raw
        .as_ref()
        .ok()
        .and_then(|v| v.get("id"))
        .and_then(Value::as_str)
        .map(str::to_owned);
    let result = raw
        .and_then(|v| Ok(serde_json::from_value(v)?))
        .and_then(|op| execute(session, pin, args, base, op, goal));
    let (report, status, pinned) = result.unwrap_or_else(|e| {
        let (stage, code) = if e.is::<PreparingGoal>() {
            ("goal", "goal_error")
        } else {
            ("request", "request_error")
        };
        (
            json!({"outcome":Outcome::Incomplete,"stage":stage,"code":code,"reason":format!("{e:#}")}),
            2,
            0,
        )
    });
    println!(
        "{}",
        json!({"line":line,"id":id,"elapsed_ms":start.elapsed().as_millis(),"pinned_imports":pinned,"report":report})
    );
    status
}

fn run(args: Args) -> Result<u8> {
    let start = Instant::now();
    if args.requests.is_none() {
        ensure!(
            !args.submissions.is_empty() && args.submissions.len().is_multiple_of(2),
            "the positional form needs one manifest and theorem per submission"
        );
    }
    let imports = args.pin_imports.as_deref().or(args.warm_imports.as_deref());
    let authority = imports
        .or(args.authority.as_deref())
        .or_else(|| args.submissions.first().map(Path::new));
    let mut config = SessionConfig::new(&args.toolchain_dir, &args.store);
    if let Some(file) = authority {
        config.baseline = PreparedModules::read(file)?.baseline;
    }
    if let Some(n) = args.max_requests {
        config.limits.max_requests = n.get();
    }
    let mut session = Session::new_with_kernel(config, leck::Kernel::from_env()?)?;
    session.set_goal_limits(leck::GoalLimits {
        max_heartbeats: args.goal_max_heartbeats,
        max_rec_depth: args.goal_max_rec_depth,
    })?;
    if args.reuse_goal_environment {
        session.reuse_goal_environment(args.threads_per_module)?;
    }
    let goal = args
        .goal
        .as_ref()
        .map(|p| session.prepare_goal(&fs::read_to_string(p)?))
        .transpose()?;
    let pin = if let (Some(dir), Some(key)) = (&args.readonly_imports, &args.snapshot_id) {
        Some(session.open_readonly_imports(dir, key)?)
    } else {
        imports
            .map(|file| {
                session
                    .pin_imports(&request(file, &args)?)
                    .map_err(|r| anyhow::anyhow!("pinning imports: {:?}", r.reason))
            })
            .transpose()?
    };
    let warm_start = Instant::now();
    let warmed = match pin
        .as_ref()
        .filter(|_| args.warm_imports.is_some() || args.readonly_imports.is_some())
    {
        Some(p) => session.warm_imports(p, args.threads_per_module.get())?,
        None => 0,
    };
    println!(
        "{}",
        json!({"setup_ms":start.elapsed().as_millis(),"goal":goal.as_ref().map(Goal::key),
        "goal_cache_hit":goal.as_ref().map(Goal::cache_hit),"issued_imports":pin.as_ref().map_or(0,|p|p.report().modules.len()),
        "warmed_prefix":warmed,"warm_ms":warm_start.elapsed().as_millis()})
    );
    let mut status = 0;
    if let Some(path) = &args.requests {
        let base = path.parent().unwrap_or(Path::new("."));
        for (index, line) in BufReader::new(File::open(path)?).split(b'\n').enumerate() {
            let raw = serde_json::from_slice(&line?).map_err(Into::into);
            status = status.max(process_line(
                &mut session,
                pin.as_ref(),
                &args,
                base,
                raw,
                index + 1,
                None,
            ));
        }
    } else {
        for (index, pair) in args.submissions.as_chunks::<2>().0.iter().enumerate() {
            let row = json!({"id":(index+1).to_string(),"op":"match","manifest":pair[0],"theorem":pair[1],"expect":args.goal});
            status = status.max(process_line(
                &mut session,
                pin.as_ref(),
                &args,
                Path::new("."),
                Ok(row),
                index + 1,
                goal.as_ref(),
            ));
        }
    }
    Ok(status)
}

fn main() -> ExitCode {
    match run(Args::parse()) {
        Ok(status) => ExitCode::from(status),
        Err(e) => {
            eprintln!("{e:#}");
            ExitCode::from(2)
        }
    }
}
