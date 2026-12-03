//! Run a series of prepared submissions against one previously issued proposition.
use anyhow::{Context, Result, ensure};
use clap::Parser;
use leck::{Inputs, PreparedModules, Session, SessionLimits, TargetReplay, VerifyRequest};
use serde_json::json;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::time::Instant;

#[derive(Parser)]
#[command(about = "Judge a series of compiled submissions against one proposition")]
struct Args {
    /// Freeze the verified dependencies before accepting the first submission.
    #[arg(long, value_name = "IMPORTS.json", conflicts_with = "warm_imports")]
    pin_imports: Option<PathBuf>,
    /// Also restore the dependency prefix in the first kernel worker during setup.
    #[arg(long, value_name = "IMPORTS.json")]
    warm_imports: Option<PathBuf>,
    /// Rotate the kernel worker after this many submissions (library default: 16).
    #[arg(long)]
    max_requests: Option<NonZeroUsize>,
    store: PathBuf,
    goal: PathBuf,
    /// Pairs of prepared manifests and theorem names, in submission order.
    #[arg(required = true, num_args = 2.., value_name = "MANIFEST THEOREM")]
    submissions: Vec<String>,
}

fn request(manifest: &Path, store: &Path) -> Result<VerifyRequest> {
    Ok(VerifyRequest {
        inputs: Inputs::PreparedModules(PreparedModules::read(manifest)?),
        artifact_dir: store.into(),
        jobs: 1,
        threads_per_module: 1,
        target_replay: TargetReplay::Fresh,
        output: None,
        worker: None,
    })
}
fn main() -> Result<()> {
    let args = Args::parse();
    ensure!(
        args.submissions.len().is_multiple_of(2),
        "each prepared manifest requires a theorem name"
    );
    let start = Instant::now();
    let imports = args.pin_imports.as_deref().or(args.warm_imports.as_deref());
    let authority = request(
        imports.unwrap_or_else(|| Path::new(&args.submissions[0])),
        &args.store,
    )?;
    let mut limits = SessionLimits::default();
    if let Some(count) = args.max_requests {
        limits.max_requests = count.get();
    }
    let mut session = Session::with_limits(&authority, limits)?;
    let goal = session.prepare_goal(
        &std::fs::read_to_string(&args.goal).context("reading the expected proposition")?,
    )?;
    let imports = if imports.is_some() {
        Some(
            session
                .pin_imports(&authority)
                .map_err(|r| anyhow::anyhow!("pinning imports: {:?}", r.reason))?,
        )
    } else {
        None
    };
    let (warmed_prefix, warm_ms) =
        if let Some(pin) = imports.as_ref().filter(|_| args.warm_imports.is_some()) {
            let warm_start = Instant::now();
            let count = session.warm_imports(pin, authority.threads_per_module)?;
            (count, warm_start.elapsed().as_millis())
        } else {
            (0, 0)
        };
    println!(
        "{}",
        json!({"setup_ms":start.elapsed().as_millis(), "goal":goal.key,"goal_cache_hit":goal.cache_hit,
            "issued_imports":imports.as_ref().map_or(0,|p|p.report().modules.len()),
            "warmed_prefix":warmed_prefix, "warm_ms":warm_ms})
    );
    for pair in args.submissions.chunks_exact(2) {
        let start = Instant::now();
        let req = request(Path::new(&pair[0]), &args.store)?;
        let verified = match &imports {
            Some(pin) => session.verify_with_imports(pin, &req),
            None => session.verify_module(&req),
        };
        let (pinned, report) = match verified {
            Ok(mut module) => (
                module.pinned_imports(),
                serde_json::to_value(module.theorem(&pair[1]).check(&goal))?,
            ),
            Err(verification) => (0, serde_json::to_value(verification)?),
        };
        println!(
            "{}",
            json!({"elapsed_ms":start.elapsed().as_millis(),"pinned_imports":pinned,"report":report})
        );
    }
    Ok(())
}
