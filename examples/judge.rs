//! Run a series of prepared submissions against one previously issued proposition.
//! judge [--pin-imports IMPORTS.json] STORE GOAL.txt MANIFEST THEOREM [MANIFEST THEOREM ...]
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
    let (imports, args) = match args.as_slice() {
        [flag, manifest, rest @ ..] if flag == "--pin-imports" => (Some(manifest), rest),
        args => (None, args),
    };
    ensure!(
        args.len() >= 4 && args.len().is_multiple_of(2),
        "usage: judge [--pin-imports IMPORTS.json] STORE GOAL.txt MANIFEST THEOREM [MANIFEST THEOREM ...]"
    );
    let store = PathBuf::from(&args[0]);
    let start = Instant::now();
    let authority = request(imports.unwrap_or(&args[2]), &store)?;
    let mut session = Session::open(&authority)?;
    let goal = session.prepare_goal(
        &std::fs::read_to_string(&args[1]).context("reading the expected proposition")?,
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
    println!(
        "{}",
        json!({"setup_ms":start.elapsed().as_millis(), "goal":goal.key,"goal_cache_hit":goal.cache_hit,
            "issued_imports":imports.as_ref().map_or(0,|p|p.report().modules.len())})
    );
    for pair in args[2..].chunks_exact(2) {
        let start = Instant::now();
        let req = request(&pair[0], &store)?;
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
