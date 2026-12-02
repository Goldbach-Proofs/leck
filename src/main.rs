use anyhow::{Context, Result, ensure};
use clap::Parser;
use leck::{Inputs, PreparedModules, Report, State, TargetReplay, VerifyRequest};
use std::{fs::File, path::PathBuf, process::ExitCode};

#[derive(Parser)]
#[command(version, about = "Incremental kernel verification for Lean 4")]
struct Args {
    /// A Lake module (+Foo.Bar) or source path. Omit to check the root package.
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
    /// Write the verification record for one explicit target.
    #[arg(short = 'o', long)]
    output: Option<PathBuf>,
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

fn request(a: &Args) -> Result<VerifyRequest> {
    ensure!(
        a.jobs > 0 && a.threads_per_module > 0,
        "parallelism limits must be positive"
    );
    let inputs = if let Some(path) = &a.prepared {
        let mut input: PreparedModules = serde_json::from_reader(
            File::open(path).with_context(|| format!("reading {}", path.display()))?,
        )?;
        let directory = path
            .canonicalize()?
            .parent()
            .context("manifest has no parent directory")?
            .to_owned();
        for binding in &mut input.modules {
            binding.path = directory.join(&binding.path);
        }
        for root in &mut input.baseline.search_path {
            *root = directory.join(&*root);
        }
        Inputs::PreparedModules(input)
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
        output: a.output.clone(),
        worker: None,
    })
}
fn main() -> ExitCode {
    let args = Args::parse();
    let report = match request(&args) {
        Ok(r) => leck::verify(&r),
        Err(e) => Report::incomplete(format!("{e:#}")),
    };
    if args.json {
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
