//! Run a series of prepared submissions against one previously issued proposition.
//! cargo run --release --example judge -- STORE GOAL.txt MANIFEST THEOREM [MANIFEST THEOREM ...]
use anyhow::{Context, Result, ensure};
use leck::{Inputs, PreparedModules, Session, TargetReplay, VerifyRequest};
use serde_json::json;
use std::path::{Path, PathBuf};
use std::time::Instant;

fn request(manifest: &str, store: &Path) -> Result<VerifyRequest> {
    Ok(VerifyRequest {
        inputs: Inputs::PreparedModules(PreparedModules::read(Path::new(manifest))?),
        artifact_dir: store.into(),
        jobs: 1,
        threads_per_module: 1,
        target_replay: TargetReplay::Fresh,
        output: None,
        worker: None,
    })
}
fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    ensure!(
        args.len() >= 4 && args.len().is_multiple_of(2),
        "usage: judge STORE GOAL.txt MANIFEST THEOREM [MANIFEST THEOREM ...]"
    );
    let store = PathBuf::from(&args[0]);
    let start = Instant::now();
    let mut session = Session::open(&request(&args[2], &store)?)?;
    let goal = session.prepare_goal(
        &std::fs::read_to_string(&args[1]).context("reading the expected proposition")?,
    )?;
    println!(
        "{}",
        json!({"setup_ms":start.elapsed().as_millis(), "goal":goal.key,"goal_cache_hit":goal.cache_hit})
    );
    for pair in args[2..].chunks_exact(2) {
        let start = Instant::now();
        let req = request(&pair[0], &store)?;
        let report = match session.verify_module(&req) {
            Ok(mut module) => serde_json::to_value(module.theorem(&pair[1]).check(&goal))?,
            Err(verification) => serde_json::to_value(verification)?,
        };
        println!(
            "{}",
            json!({"elapsed_ms":start.elapsed().as_millis(),"report":report})
        );
    }
    Ok(())
}
