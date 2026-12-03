use anyhow::{Result, ensure};
use clap::{Args as ClapArgs, Parser, Subcommand};
use leck::{Inputs, PreparedModules, Report, State, TargetReplay, TheoremReport, VerifyRequest};
use std::{path::PathBuf, process::ExitCode};

#[derive(Parser)]
#[command(
    version,
    about = "Incremental kernel verification for Lean 4",
    args_conflicts_with_subcommands = true
)]
struct Cli {
    #[command(subcommand)]
    command: Option<Command>,
    #[command(flatten)]
    legacy: VerifyArgs,
}

#[derive(Subcommand)]
enum Command {
    /// Replay project declarations with Lean's kernel (also the default command).
    Verify(VerifyArgs),
    /// Report a target theorem's checked type and transitive axioms.
    Inspect(TheoremArgs),
    /// Return verified when the kernel matches the theorem to the goal. The host chooses allowed axioms.
    Match {
        #[command(flatten)]
        query: TheoremArgs,
        /// UTF-8 file containing one Lean proposition in the trusted foundation.
        #[arg(long, value_name = "FILE")]
        expect: PathBuf,
    },
}

#[derive(ClapArgs)]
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
    /// A Lake module (+Foo.Bar) or source path. Verify defaults to all root-package modules.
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
    /// Read a trusted host's prepared-module manifest.
    #[arg(long,conflicts_with_all=["target","no_build"])]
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

fn query(args: TheoremArgs, expect: Option<PathBuf>) -> ExitCode {
    let report = match request(&args.input, None) {
        Ok(req) => leck::query_theorem(&req, &args.theorem, expect.as_deref()),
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
        println!("{:?} ({})", report.verification.outcome, report.code);
        if let Some(reason) = &report.verification.reason {
            eprintln!("{reason}");
        }
    }
    ExitCode::from(report.verification.exit_code())
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match cli.command {
        None => verify(cli.legacy),
        Some(Command::Verify(args)) => verify(args),
        Some(Command::Inspect(args)) => query(args, None),
        Some(Command::Match {
            query: args,
            expect,
        }) => query(args, Some(expect)),
    }
}
