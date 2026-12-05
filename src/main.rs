use anyhow::{Result, ensure};
use clap::{Args as ClapArgs, Parser, Subcommand};
use leck::{Inputs, PreparedModules, Report, State, TargetReplay, TheoremReport, VerifyRequest};
use std::{path::PathBuf, process::ExitCode};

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
    /// Check the selected theorem against exactly the proposition in FILE.
    Match {
        #[command(flatten)]
        query: TheoremArgs,
        /// UTF-8 file containing one Lean proposition.
        #[arg(long, value_name = "FILE")]
        expect: PathBuf,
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
                leck::Session::new(config)?.publish_imports(&req, &output)?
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
    /// Replay each target afresh while reusing verified imports.
    #[arg(long)]
    fresh: bool,
    /// Prepared input manifest. Inspect and match require exactly one target.
    #[arg(long, value_name = "MANIFEST", conflicts_with_all=["target","no_build"])]
    prepared: Option<PathBuf>,
}

fn request(a: &Args, output: Option<PathBuf>) -> Result<VerifyRequest> {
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
fn verify(args: VerifyArgs) -> ExitCode {
    let report = match request(&args.input, args.output) {
        Ok(r) => leck::verify(&r),
        Err(e) => Report::incomplete(format!("{e:#}")),
    };
    if args.input.json {
        println!(
            "{}",
            serde_json::to_string(&report).expect("serializable verification report")
        );
    } else {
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

fn query(
    args: TheoremArgs,
    expect: Option<PathBuf>,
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
        Ok((request(&args.input, None)?, context, policy))
    };
    let report = match setup() {
        Ok((req, context, policy)) => leck::query_theorem_with_goal_limits(
            &req,
            &args.theorem,
            expect.as_deref(),
            context,
            policy.as_ref(),
            limits,
        ),
        Err(e) => TheoremReport::incomplete(&args.theorem, "setup", format!("{e:#}")),
    };
    if args.input.json {
        println!(
            "{}",
            serde_json::to_string(&report).expect("serializable theorem report")
        );
    } else {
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
        Command::Inspect(args) => query(args, None, None, None, leck::GoalLimits::default()),
        Command::Match {
            query: args,
            expect,
            context,
            policy_input,
            goal_max_heartbeats,
            goal_max_rec_depth,
        } => query(
            args,
            Some(expect),
            context,
            policy_input,
            leck::GoalLimits {
                max_heartbeats: goal_max_heartbeats,
                max_rec_depth: goal_max_rec_depth,
            },
        ),
    }
}
