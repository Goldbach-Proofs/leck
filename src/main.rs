use anyhow::{Result, ensure};
use clap::{Args as ClapArgs, Parser, Subcommand, ValueEnum};
use leck::{Inputs, PreparedModules, Report, State, TargetReplay, TheoremReport, VerifyRequest};
use std::{path::PathBuf, process::ExitCode};

// The independent kernel also runs in-process for verify and match.
// Use the same allocator as the standalone checker for its large temporaries.
#[global_allocator]
static HEAP: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
enum ProgressArg {
    #[default]
    None,
    Jsonl,
}

#[derive(Parser)]
#[command(version, about = "Incremental kernel verification for Lean 4")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Publish or validate an immutable set of verified imports.
    Imports {
        #[command(subcommand)]
        action: ImportAction,
    },
    /// Replay project declarations with Lean's kernel.
    Verify(VerifyArgs),
    /// Report a target theorem's checked type and transitive axioms.
    Inspect(TheoremArgs),
    /// Check and freeze one Lean proposition (or `warm` the Mathlib goal-env snapshot).
    Goal(GoalArgs),
    /// Check the selected theorem against a proposition file (`--expect`) or frozen goal (`--goal-id`).
    #[command(group(clap::ArgGroup::new("goal_spec").args(["expect", "goal_id"]).required(true)))]
    Match {
        #[command(flatten)]
        query: TheoremArgs,
        /// UTF-8 file containing one Lean proposition.
        #[arg(long, value_name = "FILE")]
        expect: Option<PathBuf>,
        /// Frozen goal ID previously issued by `leck goal` into the same artifact store.
        #[arg(
            long,
            value_name = "ID",
            conflicts_with_all = ["expect", "context", "goal_max_heartbeats", "goal_max_rec_depth"]
        )]
        goal_id: Option<String>,
        /// Elaborate the proposition in this verified import's public scope (e.g. +Spec).
        #[arg(long, value_name = "+MODULE")]
        context: Option<String>,
        /// JSON input for a trusted worker's named goal policy, scoped to this match.
        #[arg(long, value_name = "FILE")]
        policy_input: Option<PathBuf>,
        /// Lean heartbeat limit when elaborating the expected proposition (0 disables the limit).
        #[arg(long, value_name = "N")]
        goal_max_heartbeats: Option<u32>,
        /// Lean recursion depth when elaborating the expected proposition (0 disables the limit).
        #[arg(long, value_name = "N")]
        goal_max_rec_depth: Option<u32>,
    },
}

#[derive(Subcommand)]
enum ImportAction {
    /// Verify the prepared roots and publish a content-addressed snapshot.
    Publish {
        #[arg(long, value_name = "MANIFEST")]
        prepared: PathBuf,
        #[arg(long, value_name = "DIR")]
        output: PathBuf,
        #[arg(long, value_name = "STORE")]
        artifact_dir: Option<PathBuf>,
        /// Directory selecting the Lean toolchain.
        #[arg(long, value_name = "DIR", default_value = ".")]
        toolchain_dir: PathBuf,
        /// Explicit matching native worker executable.
        #[arg(long, value_name = "FILE")]
        worker: Option<PathBuf>,
        #[arg(short = 'j', long, default_value = "1")]
        jobs: std::num::NonZeroUsize,
        #[arg(short = 't', long, default_value = "1")]
        threads_per_module: std::num::NonZeroUsize,
    },
    /// Hash every file after transferring a snapshot to a new trusted volume.
    Validate {
        directory: PathBuf,
        #[arg(long, value_name = "SHA256")]
        expected: String,
    },
}

fn imports(action: ImportAction) -> Result<()> {
    match action {
        ImportAction::Validate {
            directory,
            expected,
        } => leck::PinnedImports::validate_snapshot(&directory, &expected),
        ImportAction::Publish {
            prepared,
            output,
            artifact_dir,
            toolchain_dir,
            worker,
            jobs,
            threads_per_module,
        } => {
            let prepared = PreparedModules::read(&prepared)?;
            let store = match artifact_dir {
                Some(store) => store,
                None => leck::default_store()?,
            };
            let mut config = leck::SessionConfig::new(toolchain_dir, &store);
            config.baseline = prepared.baseline.clone();
            config.worker = worker.clone();
            let req = VerifyRequest {
                inputs: Inputs::PreparedModules(prepared),
                artifact_dir: store,
                jobs: jobs.get(),
                threads_per_module: threads_per_module.get(),
                target_replay: TargetReplay::Reuse,
                output: None,
                worker,
            };
            println!(
                "{}",
                leck::Session::new_with_kernel(config, leck::Kernel::from_env()?)?
                    .publish_imports(&req, &output)?
            );
            Ok(())
        }
    }
}

#[derive(ClapArgs)]
#[command(group(clap::ArgGroup::new("theorem_input").args(["target", "prepared"]).required(true)))]
struct TheoremArgs {
    #[command(flatten)]
    input: Args,
    /// Fully qualified theorem declared by the selected target.
    #[arg(long, value_name = "NAME")]
    theorem: String,
}

#[derive(ClapArgs)]
struct GoalArgs {
    /// UTF-8 file containing optional Lean `import` lines and one proposition, or `warm` to
    /// pre-warm the cross-process Mathlib snapshot (use `./warm` for a file literally named `warm`).
    #[arg(value_name = "FILE|warm")]
    target: String,
    /// Trusted directory for verification records, frozen goals, and default goal-env snapshots.
    #[arg(long, value_name = "DIR")]
    artifact_dir: Option<PathBuf>,
    /// Directory for cross-process Mathlib environment snapshots (defaults to `<artifact-dir>/goal-env`;
    /// read-only during `leck goal <FILE>`, writable during `leck goal warm`).
    #[arg(long, value_name = "DIR")]
    goal_env_dir: Option<PathBuf>,
    /// Lean toolchain sysroot (`<dir>/bin/lean`) or project directory selecting the toolchain.
    #[arg(long, value_name = "DIR")]
    toolchain_dir: Option<PathBuf>,
    /// Explicit `.olean` search path directory (repeatable or OS-path-separated; avoids invoking Lake).
    #[arg(long, value_name = "DIR")]
    search_path: Vec<PathBuf>,
    /// Immutable foundation `.olean` search path covered by `--baseline-identity` (repeatable).
    #[arg(long, value_name = "DIR")]
    base_search_path: Vec<PathBuf>,
    /// Trusted foundation root module covered by `--baseline-identity` (repeatable, e.g. Mathlib).
    #[arg(long, value_name = "MODULE")]
    baseline_module: Vec<String>,
    /// Precomputed 64-hex SHA-256 identity of the immutable foundation.
    #[arg(long, value_name = "SHA256")]
    baseline_identity: Option<String>,
    /// Explicit matching native worker executable.
    #[arg(long, value_name = "FILE")]
    worker: Option<PathBuf>,
    /// Lean heartbeat limit when elaborating the proposition (0 disables the limit).
    #[arg(long, value_name = "N")]
    goal_max_heartbeats: Option<u32>,
    /// Lean recursion depth when elaborating the proposition (0 disables the limit).
    #[arg(long, value_name = "N")]
    goal_max_rec_depth: Option<u32>,
    /// Bypass the single-goal cache (or force rebuilding the snapshot during `goal warm`).
    #[arg(long)]
    fresh: bool,
    /// Disable cross-process `goal-env` snapshot restoration and always run full import.
    #[arg(long)]
    no_goal_env: bool,
    /// Emit a machine-readable JSON report.
    #[arg(long)]
    json: bool,
}

#[derive(ClapArgs)]
struct VerifyArgs {
    #[command(flatten)]
    input: Args,
    /// Write the verification record for one explicit target.
    #[arg(short = 'o', long)]
    output: Option<PathBuf>,
}

#[derive(ClapArgs)]
struct Args {
    /// Lake module (+Foo.Bar) or source path. Only verify accepts an omitted input.
    target: Option<String>,
    /// Require existing, up-to-date Lake artifacts.
    #[arg(long)]
    no_build: bool,
    /// Maximum number of modules checked concurrently.
    #[arg(long, short = 'j', default_value_t = 1)]
    jobs: usize,
    /// Maximum number of kernel threads inside one module.
    #[arg(long, short = 't', default_value_t = 1)]
    threads_per_module: usize,
    /// Trusted directory for verification records and objects.
    #[arg(long)]
    artifact_dir: Option<PathBuf>,
    /// Emit a machine-readable verification report.
    #[arg(long)]
    json: bool,
    /// Emit structured per-module progress events on stderr (`none` or `jsonl`).
    #[arg(long, value_enum, default_value_t = ProgressArg::None)]
    progress: ProgressArg,
    /// Replay each target afresh while reusing verified imports.
    #[arg(long)]
    fresh: bool,
    /// Prepared input manifest. Inspect and match require exactly one target.
    #[arg(long, value_name = "MANIFEST", conflicts_with_all=["target","no_build"])]
    prepared: Option<PathBuf>,
}

fn request(a: &Args, output: Option<PathBuf>) -> Result<VerifyRequest> {
    leck::set_progress_jsonl(a.progress == ProgressArg::Jsonl);
    ensure!(
        a.jobs > 0 && a.threads_per_module > 0,
        "parallelism limits must be positive"
    );
    let inputs = if let Some(path) = &a.prepared {
        Inputs::PreparedModules(PreparedModules::read(path)?)
    } else {
        Inputs::LakeProject {
            directory: std::env::current_dir()?,
            target: a.target.clone(),
            no_build: a.no_build,
        }
    };
    let artifact_dir = match &a.artifact_dir {
        Some(p) => p.clone(),
        None => leck::default_store()?,
    };
    Ok(VerifyRequest {
        inputs,
        artifact_dir,
        jobs: a.jobs,
        threads_per_module: a.threads_per_module,
        target_replay: if a.fresh {
            TargetReplay::Fresh
        } else {
            TargetReplay::Reuse
        },
        output,
        worker: None,
    })
}
fn print_replay_policy(report: &Report) {
    if report.kernel != Some(leck::Kernel::Hybrid) {
        return;
    }
    println!("Replay policy: hybrid");
    for module in &report.modules {
        if let Some(leck::HybridReplay::Official { independent_reason }) = &module.hybrid {
            let action = if module.state == State::Reused {
                "cached official replay"
            } else {
                "official retry"
            };
            eprintln!("{}: {action} after {independent_reason}", module.name);
        }
    }
}

fn verify(args: VerifyArgs) -> ExitCode {
    let report =
        match request(&args.input, args.output).and_then(|r| Ok((r, leck::Kernel::from_env()?))) {
            Ok((r, kernel)) => kernel.verify(&r),
            Err(e) => Report::incomplete(format!("{e:#}")),
        };
    if args.input.json {
        println!(
            "{}",
            serde_json::to_string(&report).expect("serializable verification report")
        );
    } else {
        print_replay_policy(&report);
        for m in &report.modules {
            println!("{:?}  {}  {} ms", m.state, m.name, m.duration_ms);
            if let Some(reason) = &m.reason {
                eprintln!("{}: {reason}", m.name);
            }
        }
        if let Some(reason) = &report.reason {
            eprintln!("{reason}");
        }
        let reused = report
            .modules
            .iter()
            .filter(|m| m.state == State::Reused)
            .count();
        println!(
            "{:?}: {} modules, {} reused",
            report.outcome,
            report.modules.len(),
            reused
        );
    }
    ExitCode::from(report.exit_code())
}

fn goal_cmd(args: GoalArgs) -> ExitCode {
    let artifact_dir = match args.artifact_dir {
        Some(p) => p,
        None => match leck::default_store() {
            Ok(p) => p,
            Err(e) => {
                if args.json {
                    println!(
                        "{}",
                        serde_json::to_string(&leck::GoalReport::incomplete(
                            "setup_error",
                            format!("{e:#}")
                        ))
                        .expect("serializable goal report")
                    );
                } else {
                    eprintln!("{e:#}");
                }
                return ExitCode::from(2);
            }
        },
    };
    if args.target == "warm" {
        let req = leck::GoalWarmRequest {
            artifact_dir,
            goal_env_dir: args.goal_env_dir,
            toolchain_dir: args.toolchain_dir,
            search_paths: args.search_path,
            base_search_paths: args.base_search_path,
            baseline_modules: args.baseline_module,
            baseline_identity: args.baseline_identity,
            worker: args.worker,
            fresh: args.fresh,
        };
        return match leck::warm_goal_env(&req) {
            Ok(report) => {
                if args.json {
                    println!(
                        "{}",
                        serde_json::to_string(&report).expect("serializable warm report")
                    );
                } else if report.reused {
                    println!(
                        "Reused goal-env snapshot {} ({} bytes)",
                        report.env_key, report.snapshot_bytes
                    );
                } else {
                    println!(
                        "Warmed goal-env snapshot {} ({} bytes, {} ms)",
                        report.env_key, report.snapshot_bytes, report.total_ms
                    );
                }
                ExitCode::SUCCESS
            }
            Err(e) => {
                if args.json {
                    let err = serde_json::json!({
                        "schema_version": 1,
                        "outcome": leck::Outcome::Incomplete,
                        "code": "warm_error",
                        "reason": format!("{e:#}"),
                    });
                    println!("{err}");
                } else {
                    eprintln!("{e:#}");
                }
                ExitCode::from(2)
            }
        };
    }
    let req = leck::GoalCommandRequest {
        file: PathBuf::from(args.target),
        artifact_dir,
        goal_env_dir: args.goal_env_dir,
        toolchain_dir: args.toolchain_dir,
        search_paths: args.search_path,
        base_search_paths: args.base_search_path,
        baseline_modules: args.baseline_module,
        baseline_identity: args.baseline_identity,
        worker: args.worker,
        limits: leck::GoalLimits {
            max_heartbeats: args.goal_max_heartbeats,
            max_rec_depth: args.goal_max_rec_depth,
        },
        fresh: args.fresh,
        use_goal_env: !args.no_goal_env,
    };
    let report = leck::check_goal(&req);
    if args.json {
        println!(
            "{}",
            serde_json::to_string(&report).expect("serializable goal report")
        );
    } else {
        if let Some(id) = &report.goal_id {
            println!("goal_id: {id}");
        }
        if let Some(obj) = &report.object {
            println!("object: {obj}");
        }
        println!(
            "{:?} ({})  {} ms",
            report.outcome, report.code, report.timings_ms.total
        );
        if let Some(reason) = &report.reason {
            eprintln!("{reason}");
        }
    }
    ExitCode::from(report.exit_code())
}

fn query(
    args: TheoremArgs,
    expect: Option<PathBuf>,
    goal_id: Option<String>,
    context: Option<String>,
    policy_file: Option<PathBuf>,
    limits: leck::GoalLimits,
) -> ExitCode {
    let setup = || -> Result<_> {
        let policy = policy_file
            .map(|p| -> Result<_> { Ok(serde_json::from_reader(std::fs::File::open(p)?)?) })
            .transpose()?;
        let context = context
            .as_deref()
            .map(|arg| {
                arg.strip_prefix('+')
                    .filter(|name| !name.is_empty())
                    .ok_or_else(|| anyhow::anyhow!("--context expects +MODULE, for example +Spec"))
            })
            .transpose()?;
        Ok((
            request(&args.input, None)?,
            context,
            policy,
            leck::Kernel::from_env()?,
        ))
    };
    let report = match setup() {
        Ok((req, context, policy, kernel)) => {
            if let Some(id) = goal_id.as_deref() {
                kernel.query_theorem_with_goal_id(&req, &args.theorem, id, policy.as_ref())
            } else {
                kernel.query_theorem_with_goal_limits(
                    &req,
                    &args.theorem,
                    expect.as_deref(),
                    context,
                    policy.as_ref(),
                    limits,
                )
            }
        }
        Err(e) => TheoremReport::incomplete(&args.theorem, "setup", format!("{e:#}")),
    };
    if args.input.json {
        println!(
            "{}",
            serde_json::to_string(&report).expect("serializable theorem report")
        );
    } else {
        print_replay_policy(&report.verification);
        if let Some(ty) = &report.ty {
            println!("{} : {ty}", report.theorem);
        }
        if let Some(axioms) = &report.axioms {
            println!("axioms: [{}]", axioms.join(", "));
        }
        println!("{:?} ({})", report.outcome, report.code);
        if let Some(reason) = &report.reason {
            eprintln!("{reason}");
        }
    }
    ExitCode::from(report.exit_code())
}

fn main() -> ExitCode {
    match Cli::parse().command {
        Command::Imports { action } => match imports(action) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e:#}");
                ExitCode::from(2)
            }
        },
        Command::Verify(args) => verify(args),
        Command::Goal(args) => goal_cmd(args),
        Command::Inspect(args) => query(args, None, None, None, None, leck::GoalLimits::default()),
        Command::Match {
            query: args,
            expect,
            goal_id,
            context,
            policy_input,
            goal_max_heartbeats,
            goal_max_rec_depth,
        } => {
            if expect.is_none() && goal_id.is_none() {
                eprintln!("error: `leck match` requires either --expect <FILE> or --goal-id <ID>");
                return ExitCode::from(2);
            }
            query(
                args,
                expect,
                goal_id,
                context,
                policy_input,
                leck::GoalLimits {
                    max_heartbeats: goal_max_heartbeats,
                    max_rec_depth: goal_max_rec_depth,
                },
            )
        }
    }
}
