//! Structured differential fuzzer for `leck-kernel` against Lean 4.36.0's official kernel.
//!
//! Layers:
//! - Layer 1 (`layer1`): Targeted well-typed generator for `compute.rs`, `gc.rs`, `digits.rs`,
//!   `bits.rs`, `List`/`ite` shortcuts, and `Check::separated`, running `compute=on` vs
//!   `compute=off` + low-threshold high-frequency GC + large-heap-path GC + `-j N` self-diff
//!   and official Lean 4.36.0 oracle comparison.
//! - Layer 2 (`layer2`): Seed-based near-well-typed semantic mutator across universe levels,
//!   closures, inductives, positivity, projections, quotients, hints, and proofs against the
//!   persistent official Lean 4.36.0 oracle and isolated `leck-kernel` worker (including `-j N`
//!   concurrent cross-checking).
//!
//! Findings are bucketed into `P0_false_accept`, `P1_false_reject`, and `P2_crash_timeout`,
//! with declaration-level shrinking for P0 and P1. P0 findings are always shrunk before
//! deduplication (by canonical minimal NDJSON hash) so distinct soundness bugs are never
//! collapsed by generic error lines.
#![forbid(unsafe_code)]

mod bucket;
mod layer1;
mod layer2;
mod ndjson;
mod rng;
mod runner;
mod shrink;

use bucket::{
    ArtifactStore, Bucket, SelfDiffClass, classify_parallel, classify_self_diff, classify_vs_oracle,
};
use layer1::{FULL_PRELUDE_ROOTS, PreludeCapabilities};
use ndjson::ExportDoc;
use rng::Rng;
use runner::{CheckOutcome, LeckRunOptions, LeckWorker, OfficialOracle, check_leck_in_process};
use serde::Serialize;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LayerMode {
    Layer1,
    Layer2,
    Both,
}

#[derive(Debug, Clone)]
struct RunArgs {
    layer: LayerMode,
    cases: u64,
    seed: u64,
    oracle: Option<PathBuf>,
    prelude: Option<PathBuf>,
    seeds_dir: Option<PathBuf>,
    out_dir: PathBuf,
    timeout_ms: u64,
    gc_threshold: usize,
    gc_byte_target: usize,
    jobs: usize,
    oracle_every: u64,
    shrink_evals: usize,
    isolate_layer1: bool,
    report_every: u64,
}

impl Default for RunArgs {
    fn default() -> Self {
        Self {
            layer: LayerMode::Both,
            cases: 500,
            seed: 0x1ecd_f022,
            oracle: None,
            prelude: None,
            seeds_dir: None,
            out_dir: PathBuf::from("tools/fuzz/out"),
            timeout_ms: 5_000,
            gc_threshold: 32,
            gc_byte_target: 512,
            jobs: 4,
            oracle_every: 1,
            shrink_evals: 200,
            isolate_layer1: true,
            report_every: 100,
        }
    }
}

#[derive(Debug, Default, Serialize)]
struct CampaignSummary {
    seed: u64,
    layer: String,
    elapsed_ms: u64,
    layer1_cases: u64,
    layer2_cases: u64,
    layer2_parallel_checks: u64,
    oracle_cases: u64,
    oracle_restarts: u64,
    leck_worker_restarts: u64,
    compute_calls: u64,
    compute_hits: u64,
    separated_calls: u64,
    separated_hits: u64,
    low_gc_collections: u64,
    large_gc_collections: u64,
    compute_off_unsupported: u64,
    known_oracle_level_norm_diffs: u64,
    p0_hits: u64,
    p1_hits: u64,
    p2_hits: u64,
    p0_unique_saved: u64,
    p1_unique_saved: u64,
    p2_unique_saved: u64,
}

fn print_usage() {
    eprintln!(
        "\
leck-fuzz — structured differential fuzzer for leck-kernel

USAGE:
  leck-fuzz run [OPTIONS]
      --layer <1|2|both>       Fuzzing layer to run (default: both)
      --cases <N>              Number of test cases (default: 500)
      --seed <U64>             Deterministic PRNG seed (default: 0x1ecdf022)
      --oracle <PATH>          Path to persistent Lean 4.36.0 `leck-fuzz-oracle` binary
      --prelude <PATH>         Optional extracted Init prelude NDJSON for Layer 1
      --seeds-dir <DIR>        Optional directory of extra `.ndjson` seeds for Layer 2
      --out <DIR>              Output directory for P0/P1/P2 buckets (default: tools/fuzz/out)
      --timeout-ms <MS>        Per-case timeout for oracle & isolated worker (default: 5000)
      --gc-threshold <N>       Low-threshold GC cell trigger for Layer 1 (default: 32)
      --gc-byte-target <N>     Low-threshold GC big-int byte trigger (default: 512)
      --jobs <N>               Parallel job count for multi-thread cross-check in L1 & L2 (default: 4)
      --oracle-every <K>       In Layer 1, call official oracle every K cases (default: 1)
      --shrink-evals <N>       Max evaluations during P0/P1 declaration shrinking (default: 200)
      --in-process-layer1      Run Layer 1 self-diff in-process without per-case timeout isolation
      --report-every <N>       Progress log cadence (default: 100)

  leck-fuzz extract-prelude --from <INIT.ndjson> --out <PRELUDE.ndjson>
      Extract minimal Lean 4.36.0 Init closure for Layer 1 primitives & List/ite shortcuts.

  leck-fuzz replay --input <CASE.ndjson> [--oracle <PATH>] [--timeout-ms <MS>] [--gc-threshold <N>]
      Replay one NDJSON file across compute=on, compute=off, low-threshold GC, and optional oracle.

  leck-fuzz shrink --input <CASE.ndjson> --oracle <PATH> --out <MINIMAL.ndjson> [--timeout-ms <MS>] [--shrink-evals <N>]
      Minimize a P0/P1 failing NDJSON file at the declaration level.
"
    );
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--leck-worker" {
        return match runner::run_leck_worker_loop() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("leck-worker error: {e}");
                ExitCode::from(2)
            }
        };
    }

    if args.len() < 2 || matches!(args[1].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return ExitCode::SUCCESS;
    }

    let res = match args[1].as_str() {
        "run" => cmd_run(&args[2..]),
        "extract-prelude" => cmd_extract_prelude(&args[2..]),
        "replay" => cmd_replay(&args[2..]),
        "shrink" => cmd_shrink(&args[2..]),
        other => Err(format!("unknown subcommand `{other}` (try --help)")),
    };

    match res {
        Ok(code) => code,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(2)
        }
    }
}

fn parse_u64(s: &str) -> Result<u64, String> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex u64 `{s}`: {e}"))
    } else {
        s.parse::<u64>()
            .map_err(|e| format!("invalid u64 `{s}`: {e}"))
    }
}

fn next_arg<'a>(args: &'a [String], i: &mut usize, flag: &str) -> Result<&'a str, String> {
    *i += 1;
    args.get(*i)
        .map(String::as_str)
        .ok_or_else(|| format!("missing value for {flag}"))
}

/// Check `leck` vs `oracle` with second-pass `CASE_NORM` verification on potential P0s.
/// Returns `Ok(None)` when they agree or when `CASE_NORM` confirms official Lean only rejected
/// due to un-normalized `Level.imax` in `LeanExport.Parse`.
enum OracleVerdict {
    Agree,
    KnownLevelNormDiff,
    Finding(Bucket, &'static str),
}

fn evaluate_vs_oracle(
    leck: &CheckOutcome,
    oracle_raw: &CheckOutcome,
    bytes: &[u8],
    oracle: &mut OfficialOracle,
) -> OracleVerdict {
    let Some((bkt, sub)) = classify_vs_oracle(leck, oracle_raw) else {
        return OracleVerdict::Agree;
    };
    if bkt == Bucket::P0FalseAccept {
        let norm_res = oracle.check_normalized(bytes);
        if norm_res.is_accepted() {
            return OracleVerdict::KnownLevelNormDiff;
        }
    }
    OracleVerdict::Finding(bkt, sub)
}

fn cmd_extract_prelude(args: &[String]) -> Result<ExitCode, String> {
    let mut from: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--from" => from = Some(PathBuf::from(next_arg(args, &mut i, "--from")?)),
            "--out" => out = Some(PathBuf::from(next_arg(args, &mut i, "--out")?)),
            other => return Err(format!("unexpected argument `{other}`")),
        }
        i += 1;
    }
    let from = from.ok_or("missing --from <INIT.ndjson>")?;
    let out = out.ok_or("missing --out <PRELUDE.ndjson>")?;
    let raw =
        fs::read_to_string(&from).map_err(|e| format!("failed reading {}: {e}", from.display()))?;
    let doc = ExportDoc::from_ndjson(&raw)?;
    let closure = doc.extract_closure(FULL_PRELUDE_ROOTS)?;
    let ndjson = closure.to_ndjson();
    let check = check_leck_in_process(ndjson.as_bytes(), LeckRunOptions::default());
    if !check.is_accepted() {
        return Err(format!(
            "extracted prelude failed leck-kernel check: {check:?}"
        ));
    }
    if let Some(parent) = out.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed creating {}: {e}", parent.display()))?;
    }
    fs::write(&out, &ndjson).map_err(|e| format!("failed writing {}: {e}", out.display()))?;
    println!(
        "Extracted prelude: {} decls, {} exprs, {} bytes -> {}",
        closure.decls.len(),
        closure.exprs.len(),
        ndjson.len(),
        out.display()
    );
    Ok(ExitCode::SUCCESS)
}

fn cmd_replay(args: &[String]) -> Result<ExitCode, String> {
    let mut input: Option<PathBuf> = None;
    let mut oracle_path: Option<PathBuf> = None;
    let mut timeout_ms = 5_000u64;
    let mut gc_threshold = 32usize;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--input" => input = Some(PathBuf::from(next_arg(args, &mut i, "--input")?)),
            "--oracle" => oracle_path = Some(PathBuf::from(next_arg(args, &mut i, "--oracle")?)),
            "--timeout-ms" => timeout_ms = parse_u64(next_arg(args, &mut i, "--timeout-ms")?)?,
            "--gc-threshold" => {
                gc_threshold = parse_u64(next_arg(args, &mut i, "--gc-threshold")?)? as usize
            }
            other => return Err(format!("unexpected argument `{other}`")),
        }
        i += 1;
    }
    let input = input.ok_or("missing --input <CASE.ndjson>")?;
    let bytes = fs::read(&input).map_err(|e| format!("failed reading {}: {e}", input.display()))?;

    let mut worker = LeckWorker::new(Duration::from_millis(timeout_ms))?;
    let on = worker.check(&bytes, LeckRunOptions::default());
    let off = worker.check(
        &bytes,
        LeckRunOptions {
            disable_compute: true,
            ..Default::default()
        },
    );
    let low_gc = worker.check(
        &bytes,
        LeckRunOptions {
            gc_threshold: Some(gc_threshold),
            gc_byte_target: Some(512),
            ..Default::default()
        },
    );
    let large_gc = worker.check(
        &bytes,
        LeckRunOptions {
            gc_threshold: Some(gc_threshold),
            gc_byte_target: Some(512),
            force_large_heap_paths: true,
            ..Default::default()
        },
    );
    println!("compute=on   : {}", serde_json::to_string(&on).unwrap());
    println!("compute=off  : {}", serde_json::to_string(&off).unwrap());
    println!(
        "low-gc({gc_threshold})   : {}",
        serde_json::to_string(&low_gc).unwrap()
    );
    println!(
        "large-gc({gc_threshold}) : {}",
        serde_json::to_string(&large_gc).unwrap()
    );

    if let Some(op) = oracle_path {
        let mut oracle = OfficialOracle::new(op, Duration::from_millis(timeout_ms))?;
        let ores = oracle.check(&bytes);
        println!("oracle       : {}", serde_json::to_string(&ores).unwrap());
        match evaluate_vs_oracle(&on, &ores, &bytes, &mut oracle) {
            OracleVerdict::Finding(bucket, sub) => {
                println!("VERDICT      : {} ({sub})", bucket.dir_name());
                return Ok(ExitCode::from(1));
            }
            OracleVerdict::KnownLevelNormDiff => {
                println!(
                    "oracle_norm  : accepted (known Lean 4.36.0 LeanExport.Parse un-normalized level quirk)"
                );
            }
            OracleVerdict::Agree => {}
        }
    }
    match classify_self_diff(&on, &off, &low_gc, &large_gc, None) {
        SelfDiffClass::Finding(bucket, sub) => {
            println!("SELF-DIFF    : {} ({sub})", bucket.dir_name());
            return Ok(ExitCode::from(1));
        }
        SelfDiffClass::ComputeOffUnsupported => {
            println!("SELF-DIFF    : compute=off returned Unsupported (not a P0 bug)");
        }
        SelfDiffClass::Agree => {}
    }
    println!("VERDICT      : AGREE");
    Ok(ExitCode::SUCCESS)
}

fn cmd_shrink(args: &[String]) -> Result<ExitCode, String> {
    let mut input: Option<PathBuf> = None;
    let mut oracle_path: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;
    let mut timeout_ms = 5_000u64;
    let mut shrink_evals = 300usize;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--input" => input = Some(PathBuf::from(next_arg(args, &mut i, "--input")?)),
            "--oracle" => oracle_path = Some(PathBuf::from(next_arg(args, &mut i, "--oracle")?)),
            "--out" => out = Some(PathBuf::from(next_arg(args, &mut i, "--out")?)),
            "--timeout-ms" => timeout_ms = parse_u64(next_arg(args, &mut i, "--timeout-ms")?)?,
            "--shrink-evals" => {
                shrink_evals = parse_u64(next_arg(args, &mut i, "--shrink-evals")?)? as usize
            }
            other => return Err(format!("unexpected argument `{other}`")),
        }
        i += 1;
    }
    let input = input.ok_or("missing --input")?;
    let oracle_path = oracle_path.ok_or("missing --oracle")?;
    let out = out.ok_or("missing --out")?;
    let raw = fs::read_to_string(&input)
        .map_err(|e| format!("failed reading {}: {e}", input.display()))?;
    let doc = ExportDoc::from_ndjson(&raw)?;
    let timeout = Duration::from_millis(timeout_ms);
    let mut worker = LeckWorker::new(timeout)?;
    let mut oracle = OfficialOracle::new(oracle_path, timeout)?;

    let nd = doc.to_ndjson();
    let leck0 = worker.check(nd.as_bytes(), LeckRunOptions::default());
    let oracle0 = oracle.check(nd.as_bytes());
    let OracleVerdict::Finding(target_bucket, sub) =
        evaluate_vs_oracle(&leck0, &oracle0, nd.as_bytes(), &mut oracle)
    else {
        return Err(format!(
            "input does not exhibit an actionable discrepancy (leck={}, oracle={})",
            leck0.short_label(),
            oracle0.short_label()
        ));
    };
    let shrunk = shrink::shrink_declarations(&doc, shrink_evals, |cand| {
        let txt = cand.to_ndjson();
        let bs = txt.as_bytes();
        let l = worker.check(bs, LeckRunOptions::default());
        let o = oracle.check(bs);
        matches!(
            evaluate_vs_oracle(&l, &o, bs, &mut oracle),
            OracleVerdict::Finding(b, _) if b == target_bucket
        )
    });
    fs::write(&out, shrunk.minimal.to_ndjson())
        .map_err(|e| format!("failed writing {}: {e}", out.display()))?;
    println!(
        "Shrunk {} ({sub}): {} -> {} decls ({} evals) -> {}",
        target_bucket.code(),
        shrunk.original_decls,
        shrunk.minimal_decls,
        shrunk.evals,
        out.display()
    );
    Ok(ExitCode::SUCCESS)
}

/// Record a finding into the store:
/// - For `P0FalseAccept`: ALWAYS shrink first (with timeout-protected worker/oracle) and
///   deduplicate strictly by the canonical minimized NDJSON hash so distinct soundness bugs
///   sharing generic error lines are NEVER swallowed.
/// - For `P1FalseReject`: deduplicate by enriched `(source_tag + 2 error lines)` signature,
///   then shrink before saving.
/// - For `P2CrashTimeout`: deduplicate by enriched signature and save original immediately.
#[allow(clippy::too_many_arguments)]
fn record_and_maybe_save<F>(
    store: &mut ArtifactStore,
    bucket: Bucket,
    sub_kind: &str,
    layer: &str,
    seed: u64,
    case_index: u64,
    source_tag: &str,
    source_desc: String,
    original: &ExportDoc,
    leck_outcome: CheckOutcome,
    reference_label: &str,
    reference_outcome: CheckOutcome,
    shrink_evals: usize,
    reproduces_fn: F,
) -> Result<(), String>
where
    F: FnMut(&ExportDoc) -> bool,
{
    store.record_hit(bucket);

    if bucket == Bucket::P0FalseAccept {
        let sr = shrink::shrink_declarations(original, shrink_evals, reproduces_fn);
        let sig = ArtifactStore::p0_minimal_signature(sub_kind, &sr.minimal);
        if !store.is_duplicate(&sig) {
            let saved = store.save_finding(
                bucket,
                sub_kind,
                &sig,
                layer,
                seed,
                case_index,
                source_desc.clone(),
                original,
                Some((&sr.minimal, sr.evals)),
                leck_outcome,
                reference_label,
                reference_outcome,
            )?;
            eprintln!(
                "[P0] {layer} ({sub_kind}) case={case_index} decls={}->{} ({source_desc}) saved -> {}",
                sr.original_decls,
                sr.minimal_decls,
                saved.display()
            );
        }
        return Ok(());
    }

    let sig = ArtifactStore::signature(
        bucket,
        sub_kind,
        source_tag,
        &leck_outcome,
        &reference_outcome,
    );
    if store.is_duplicate(&sig) {
        return Ok(());
    }

    let shrunk = if bucket == Bucket::P1FalseReject {
        let sr = shrink::shrink_declarations(original, shrink_evals, reproduces_fn);
        Some((sr.minimal, sr.evals))
    } else {
        None
    };
    let min_ref = shrunk.as_ref().map(|(d, e)| (d, *e));
    let saved = store.save_finding(
        bucket,
        sub_kind,
        &sig,
        layer,
        seed,
        case_index,
        source_desc.clone(),
        original,
        min_ref,
        leck_outcome,
        reference_label,
        reference_outcome,
    )?;
    eprintln!(
        "[{}] {layer} ({sub_kind}) case={case_index} ({source_desc}) saved -> {}",
        bucket.code(),
        saved.display()
    );
    Ok(())
}

fn cmd_run(args: &[String]) -> Result<ExitCode, String> {
    let mut cfg = RunArgs::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--layer" => {
                cfg.layer = match next_arg(args, &mut i, "--layer")? {
                    "1" => LayerMode::Layer1,
                    "2" => LayerMode::Layer2,
                    "both" => LayerMode::Both,
                    other => return Err(format!("invalid --layer `{other}` (use 1, 2, or both)")),
                };
            }
            "--cases" => cfg.cases = parse_u64(next_arg(args, &mut i, "--cases")?)?,
            "--seed" => cfg.seed = parse_u64(next_arg(args, &mut i, "--seed")?)?,
            "--oracle" => cfg.oracle = Some(PathBuf::from(next_arg(args, &mut i, "--oracle")?)),
            "--prelude" => cfg.prelude = Some(PathBuf::from(next_arg(args, &mut i, "--prelude")?)),
            "--seeds-dir" => {
                cfg.seeds_dir = Some(PathBuf::from(next_arg(args, &mut i, "--seeds-dir")?))
            }
            "--out" => cfg.out_dir = PathBuf::from(next_arg(args, &mut i, "--out")?),
            "--timeout-ms" => cfg.timeout_ms = parse_u64(next_arg(args, &mut i, "--timeout-ms")?)?,
            "--gc-threshold" => {
                cfg.gc_threshold = parse_u64(next_arg(args, &mut i, "--gc-threshold")?)? as usize
            }
            "--gc-byte-target" => {
                cfg.gc_byte_target =
                    parse_u64(next_arg(args, &mut i, "--gc-byte-target")?)? as usize
            }
            "--jobs" => cfg.jobs = (parse_u64(next_arg(args, &mut i, "--jobs")?)? as usize).max(1),
            "--oracle-every" => {
                cfg.oracle_every = parse_u64(next_arg(args, &mut i, "--oracle-every")?)?.max(1)
            }
            "--shrink-evals" => {
                cfg.shrink_evals = parse_u64(next_arg(args, &mut i, "--shrink-evals")?)? as usize
            }
            "--isolate-layer1" => cfg.isolate_layer1 = true,
            "--in-process-layer1" => cfg.isolate_layer1 = false,
            "--report-every" => {
                cfg.report_every = parse_u64(next_arg(args, &mut i, "--report-every")?)?.max(1)
            }
            other => return Err(format!("unexpected argument `{other}`")),
        }
        i += 1;
    }

    if matches!(cfg.layer, LayerMode::Layer2 | LayerMode::Both) && cfg.oracle.is_none() {
        return Err(
            "Layer 2 requires --oracle <path-to-leck-fuzz-oracle> (build tools/fuzz/oracle with `lake build`)"
                .into(),
        );
    }

    let timeout = Duration::from_millis(cfg.timeout_ms);
    let mut store = ArtifactStore::new(cfg.out_dir.clone())?;
    let mut oracle = match &cfg.oracle {
        Some(p) => Some(OfficialOracle::new(p.clone(), timeout)?),
        None => None,
    };
    let mut worker = LeckWorker::new(timeout)?;

    let prelude = if matches!(cfg.layer, LayerMode::Layer1 | LayerMode::Both) {
        Some(load_prelude(cfg.prelude.as_deref())?)
    } else {
        None
    };
    let seeds = if matches!(cfg.layer, LayerMode::Layer2 | LayerMode::Both) {
        layer2::load_seeds(cfg.seeds_dir.as_deref())?
    } else {
        Vec::new()
    };

    let mut summary = CampaignSummary {
        seed: cfg.seed,
        layer: match cfg.layer {
            LayerMode::Layer1 => "layer1".into(),
            LayerMode::Layer2 => "layer2".into(),
            LayerMode::Both => "both".into(),
        },
        ..Default::default()
    };

    let start = Instant::now();
    let rng = Rng::new(cfg.seed);

    for case_idx in 0..cfg.cases {
        let run_l1 = match cfg.layer {
            LayerMode::Layer1 => true,
            LayerMode::Layer2 => false,
            LayerMode::Both => case_idx % 2 == 0,
        };
        let mut case_rng = rng.fork(case_idx + 1);

        if run_l1 {
            summary.layer1_cases += 1;
            let pre = prelude.as_ref().unwrap();
            let generated = layer1::generate_case(pre, &mut case_rng, case_idx);
            let ndjson = generated.doc.to_ndjson();
            let bytes = ndjson.as_bytes();

            let opts_on = LeckRunOptions::default();
            let opts_off = LeckRunOptions {
                disable_compute: true,
                ..Default::default()
            };
            let opts_low_gc = LeckRunOptions {
                gc_threshold: Some(cfg.gc_threshold),
                gc_byte_target: Some(cfg.gc_byte_target),
                ..Default::default()
            };
            let opts_large_gc = LeckRunOptions {
                gc_threshold: Some(cfg.gc_threshold),
                gc_byte_target: Some(cfg.gc_byte_target),
                force_large_heap_paths: true,
                ..Default::default()
            };
            let opts_par = LeckRunOptions {
                jobs: cfg.jobs,
                ..Default::default()
            };

            let (on, off, low_gc, large_gc, par) = if cfg.isolate_layer1 {
                (
                    worker.check(bytes, opts_on),
                    worker.check(bytes, opts_off),
                    worker.check(bytes, opts_low_gc),
                    worker.check(bytes, opts_large_gc),
                    if cfg.jobs > 1 {
                        Some(worker.check(bytes, opts_par))
                    } else {
                        None
                    },
                )
            } else {
                (
                    check_leck_in_process(bytes, opts_on),
                    check_leck_in_process(bytes, opts_off),
                    check_leck_in_process(bytes, opts_low_gc),
                    check_leck_in_process(bytes, opts_large_gc),
                    if cfg.jobs > 1 {
                        Some(check_leck_in_process(bytes, opts_par))
                    } else {
                        None
                    },
                )
            };

            if let CheckOutcome::Accepted {
                compute_calls,
                compute_hits,
                separated_calls,
                separated_hits,
                ..
            } = on
            {
                summary.compute_calls += compute_calls;
                summary.compute_hits += compute_hits;
                summary.separated_calls += separated_calls;
                summary.separated_hits += separated_hits;
            }
            if let CheckOutcome::Accepted { gc_collections, .. } = low_gc {
                summary.low_gc_collections += gc_collections;
            }
            if let CheckOutcome::Accepted { gc_collections, .. } = large_gc {
                summary.large_gc_collections += gc_collections;
            }

            // 1) Self-differential check with explicit 3-state semantics.
            match classify_self_diff(&on, &off, &low_gc, &large_gc, par.as_ref()) {
                SelfDiffClass::Agree => {}
                SelfDiffClass::ComputeOffUnsupported => {
                    summary.compute_off_unsupported += 1;
                }
                SelfDiffClass::Finding(bkt, sub) => {
                    let ref_out = if sub.contains("low_gc") {
                        low_gc.clone()
                    } else if sub.contains("large_heap") || sub.contains("large_gc") {
                        large_gc.clone()
                    } else if sub.contains("parallel") {
                        par.clone().unwrap_or_else(|| off.clone())
                    } else {
                        off.clone()
                    };
                    // Shrink ALWAYS runs through the isolated `worker` subprocess with hard timeout!
                    record_and_maybe_save(
                        &mut store,
                        bkt,
                        sub,
                        "layer1_self_diff",
                        cfg.seed,
                        case_idx,
                        generated.family,
                        format!("{}: {}", generated.family, generated.summary),
                        &generated.doc,
                        on.clone(),
                        "compute_off_or_gc",
                        ref_out,
                        cfg.shrink_evals,
                        |cand| {
                            let s = cand.to_ndjson();
                            let bs = s.as_bytes();
                            let c_on = worker.check(bs, opts_on);
                            let c_off = worker.check(bs, opts_off);
                            let c_low = worker.check(bs, opts_low_gc);
                            let c_lg = worker.check(bs, opts_large_gc);
                            matches!(
                                classify_self_diff(&c_on, &c_off, &c_low, &c_lg, None),
                                SelfDiffClass::Finding(b, _) if b == bkt
                            )
                        },
                    )?;
                }
            }

            // 2) Cross-check against the persistent official Lean 4.36.0 oracle!
            if let Some(ref mut ora) = oracle
                && case_idx % cfg.oracle_every == 0
            {
                summary.oracle_cases += 1;
                let o_res = ora.check(bytes);
                match evaluate_vs_oracle(&on, &o_res, bytes, ora) {
                    OracleVerdict::Agree => {}
                    OracleVerdict::KnownLevelNormDiff => {
                        summary.known_oracle_level_norm_diffs += 1;
                    }
                    OracleVerdict::Finding(bkt, sub) => {
                        record_and_maybe_save(
                            &mut store,
                            bkt,
                            sub,
                            "layer1_vs_oracle",
                            cfg.seed,
                            case_idx,
                            generated.family,
                            format!("{}: {}", generated.family, generated.summary),
                            &generated.doc,
                            on,
                            "official_lean_4_36",
                            o_res,
                            cfg.shrink_evals,
                            |cand| {
                                let s = cand.to_ndjson();
                                let bs = s.as_bytes();
                                let l = worker.check(bs, opts_on);
                                let o = ora.check(bs);
                                matches!(
                                    evaluate_vs_oracle(&l, &o, bs, ora),
                                    OracleVerdict::Finding(b, _) if b == bkt
                                )
                            },
                        )?;
                    }
                }
            }
        } else {
            // Layer 2: seed-based semantic mutator vs isolated LeckWorker (-j 1 & -j N) + OfficialOracle.
            summary.layer2_cases += 1;
            let mutated = layer2::mutate_seed(&seeds, &mut case_rng);
            let ndjson = mutated.doc.to_ndjson();
            let bytes = ndjson.as_bytes();
            let source_tag = format!("{}|{}", mutated.seed_name, mutated.mutations.join(","));
            let source_desc = format!(
                "seed={} muts=[{}]",
                mutated.seed_name,
                mutated.mutations.join(", ")
            );

            let opts_serial = LeckRunOptions::default();
            let l_res = worker.check(bytes, opts_serial);

            // Multi-threaded cross-check for mutated exports (catches concurrent group/inductive races).
            if cfg.jobs > 1 {
                summary.layer2_parallel_checks += 1;
                let opts_par = LeckRunOptions {
                    jobs: cfg.jobs,
                    ..opts_serial
                };
                let l_par = worker.check(bytes, opts_par);
                if let Some((bkt, sub)) = classify_parallel(&l_res, &l_par) {
                    record_and_maybe_save(
                        &mut store,
                        bkt,
                        sub,
                        "layer2_parallel",
                        cfg.seed,
                        case_idx,
                        &source_tag,
                        source_desc.clone(),
                        &mutated.doc,
                        l_res.clone(),
                        &format!("leck_jobs_{}", cfg.jobs),
                        l_par,
                        cfg.shrink_evals,
                        |_| false,
                    )?;
                }
            }

            let ora = oracle.as_mut().unwrap();
            summary.oracle_cases += 1;
            let o_res = ora.check(bytes);

            match evaluate_vs_oracle(&l_res, &o_res, bytes, ora) {
                OracleVerdict::Agree => {}
                OracleVerdict::KnownLevelNormDiff => {
                    summary.known_oracle_level_norm_diffs += 1;
                }
                OracleVerdict::Finding(bkt, sub) => {
                    record_and_maybe_save(
                        &mut store,
                        bkt,
                        sub,
                        "layer2_mutator",
                        cfg.seed,
                        case_idx,
                        &source_tag,
                        source_desc,
                        &mutated.doc,
                        l_res,
                        "official_lean_4_36",
                        o_res,
                        cfg.shrink_evals,
                        |cand| {
                            let s = cand.to_ndjson();
                            let bs = s.as_bytes();
                            let l = worker.check(bs, opts_serial);
                            let o = ora.check(bs);
                            matches!(
                                evaluate_vs_oracle(&l, &o, bs, ora),
                                OracleVerdict::Finding(b, _) if b == bkt
                            )
                        },
                    )?;
                }
            }
        }

        if (case_idx + 1) % cfg.report_every == 0 || case_idx + 1 == cfg.cases {
            let secs = start.elapsed().as_secs_f64().max(1e-6);
            let rate = (case_idx + 1) as f64 / secs;
            eprintln!(
                "progress {}/{} ({:.1} cases/s) | L1={} L2={} L2_par={} oracle={} | compute_hits={} low_gc={} large_gc={} | off_unsup={} norm_diff={} | P0={}({}) P1={}({}) P2={}({}) | restarts(oracle={}, worker={})",
                case_idx + 1,
                cfg.cases,
                rate,
                summary.layer1_cases,
                summary.layer2_cases,
                summary.layer2_parallel_checks,
                summary.oracle_cases,
                summary.compute_hits,
                summary.low_gc_collections,
                summary.large_gc_collections,
                summary.compute_off_unsupported,
                summary.known_oracle_level_norm_diffs,
                store.counts[0],
                store.unique_saved[0],
                store.counts[1],
                store.unique_saved[1],
                store.counts[2],
                store.unique_saved[2],
                oracle.as_ref().map_or(0, |o| o.restarts),
                worker.restarts,
            );
        }
    }

    summary.elapsed_ms = start.elapsed().as_millis() as u64;
    summary.oracle_restarts = oracle.as_ref().map_or(0, |o| o.restarts);
    summary.leck_worker_restarts = worker.restarts;
    summary.p0_hits = store.counts[0];
    summary.p1_hits = store.counts[1];
    summary.p2_hits = store.counts[2];
    summary.p0_unique_saved = store.unique_saved[0];
    summary.p1_unique_saved = store.unique_saved[1];
    summary.p2_unique_saved = store.unique_saved[2];

    let summary_path = store.root().join("summary.json");
    fs::write(
        &summary_path,
        serde_json::to_string_pretty(&summary).unwrap(),
    )
    .map_err(|e| format!("failed writing {}: {e}", summary_path.display()))?;

    println!(
        "DONE: {} cases in {:.2}s -> summary at {}",
        cfg.cases,
        start.elapsed().as_secs_f64(),
        summary_path.display()
    );

    if summary.p0_hits > 0 || summary.p1_hits > 0 {
        Ok(ExitCode::from(1))
    } else {
        Ok(ExitCode::SUCCESS)
    }
}

fn load_prelude(path: Option<&Path>) -> Result<PreludeCapabilities, String> {
    if let Some(p) = path {
        let raw = fs::read_to_string(p)
            .map_err(|e| format!("failed reading prelude {}: {e}", p.display()))?;
        let doc = ExportDoc::from_ndjson(&raw)?;
        PreludeCapabilities::from_doc(doc)
    } else {
        PreludeCapabilities::default_embedded()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ndjson::{BinderInfo, ExportBuilder};

    fn dummy_accepted() -> CheckOutcome {
        CheckOutcome::Accepted {
            compute_calls: 0,
            compute_hits: 0,
            separated_calls: 0,
            separated_hits: 0,
            gc_collections: 0,
        }
    }

    #[test]
    fn embedded_seeds_all_roundtrip_and_check_cleanly() {
        let seeds = layer2::load_seeds(None).unwrap();
        assert!(seeds.len() >= 13);
        for seed in &seeds {
            let txt = seed.doc.to_ndjson();
            let parsed = ExportDoc::from_ndjson(&txt).unwrap();
            assert_eq!(
                parsed.decls.len(),
                seed.doc.decls.len(),
                "seed {}",
                seed.name
            );
            let res = check_leck_in_process(txt.as_bytes(), LeckRunOptions::default());
            assert!(
                res.is_accepted(),
                "embedded seed `{}` rejected: {res:?}",
                seed.name
            );
            let compacted = seed.doc.compact();
            let ctxt = compacted.to_ndjson();
            let cres = check_leck_in_process(ctxt.as_bytes(), LeckRunOptions::default());
            assert!(
                cres.is_accepted(),
                "compacted seed `{}` rejected: {cres:?}",
                seed.name
            );
        }
    }

    #[test]
    fn layer1_self_diff_and_low_threshold_gc_trigger_cleanly() {
        let pre = PreludeCapabilities::default_embedded().unwrap();
        let mut rng = Rng::new(42);
        let mut total_compute_hits = 0u64;
        let mut total_low_gc = 0u64;
        let mut total_large_gc = 0u64;
        let mut accepted = 0u64;
        let mut rejected = 0u64;

        for i in 0..40 {
            let generated = layer1::generate_case(&pre, &mut rng, i);
            let txt = generated.doc.to_ndjson();
            let bs = txt.as_bytes();
            let on = check_leck_in_process(bs, LeckRunOptions::default());
            let off = check_leck_in_process(
                bs,
                LeckRunOptions {
                    disable_compute: true,
                    ..Default::default()
                },
            );
            let low_gc = check_leck_in_process(
                bs,
                LeckRunOptions {
                    gc_threshold: Some(16),
                    gc_byte_target: Some(256),
                    ..Default::default()
                },
            );
            let large_gc = check_leck_in_process(
                bs,
                LeckRunOptions {
                    gc_threshold: Some(16),
                    gc_byte_target: Some(256),
                    force_large_heap_paths: true,
                    ..Default::default()
                },
            );

            assert_eq!(
                on.is_accepted(),
                generated.expect_accept,
                "case {i} ({} / {}): on={on:?}",
                generated.family,
                generated.summary
            );
            assert_eq!(
                classify_self_diff(&on, &off, &low_gc, &large_gc, None),
                SelfDiffClass::Agree,
                "self-diff mismatch on case {i} ({}): on={on:?} off={off:?} low={low_gc:?} large={large_gc:?}",
                generated.summary
            );
            if on.is_accepted() {
                accepted += 1;
            } else {
                rejected += 1;
            }
            if let CheckOutcome::Accepted { compute_hits, .. } = on {
                total_compute_hits += compute_hits;
            }
            if let CheckOutcome::Accepted { gc_collections, .. } = low_gc {
                total_low_gc += gc_collections;
            }
            if let CheckOutcome::Accepted { gc_collections, .. } = large_gc {
                total_large_gc += gc_collections;
            }
        }
        assert!(accepted > 0 && rejected > 0);
        assert!(total_compute_hits > 0);
        assert!(total_low_gc > 0);
        assert!(total_large_gc > 0);
    }

    #[test]
    fn declaration_shrinker_minimizes_and_abstracts_to_minimal_reproducer() {
        let mut b = ExportBuilder::new();
        let prop = b.sort(0);
        for i in 0..15 {
            let n = b.name(&format!("Dummy.pre_{i}"));
            b.add_axiom(n, vec![], prop);
        }
        let target_p = b.name("Target.P");
        b.add_axiom(target_p, vec![], prop);
        let p_c = b.cnst_id(target_p, vec![]);
        let bad_thm = b.name("Target.bad");
        b.add_thm(bad_thm, vec![], p_c, prop);
        for i in 0..5 {
            let n = b.name(&format!("Dummy.post_{i}"));
            b.add_axiom(n, vec![], prop);
        }
        let doc = b.finish();
        assert_eq!(doc.decls.len(), 22);

        let shrunk = shrink::shrink_declarations(&doc, 200, |cand| {
            let txt = cand.to_ndjson();
            let res = check_leck_in_process(txt.as_bytes(), LeckRunOptions::default());
            matches!(
                res,
                CheckOutcome::Rejected { ref error, .. }
                    if error.contains("Target.bad") && error.contains("type mismatch")
            )
        });

        assert_eq!(shrunk.original_decls, 22);
        assert_eq!(shrunk.minimal_decls, 2);
        let names: Vec<String> = shrunk
            .minimal
            .decls
            .iter()
            .map(|d| shrunk.minimal.name_string(d.primary_name()))
            .collect();
        assert_eq!(names, vec!["Target.P", "Target.bad"]);
    }

    #[test]
    fn self_diff_uses_three_state_matching_and_p0_dedup_preserves_distinct_repros() {
        let acc = dummy_accepted();
        let rej = CheckOutcome::Rejected {
            stage: "check".into(),
            error: "type mismatch".into(),
        };
        let unsup = CheckOutcome::Unsupported {
            error: "incomplete: recursion depth".into(),
        };

        // Review fix #2: `(compute_on=Accepted, compute_off=Unsupported)` must NOT be P0!
        assert_eq!(
            classify_self_diff(&acc, &unsup, &acc, &acc, None),
            SelfDiffClass::ComputeOffUnsupported
        );
        // Only `(compute_on=Accepted, compute_off=Rejected)` is P0!
        assert_eq!(
            classify_self_diff(&acc, &rej, &acc, &acc, None),
            SelfDiffClass::Finding(Bucket::P0FalseAccept, "compute_on_accept_off_reject")
        );
        // `(compute_on=Unsupported, compute_off=Accepted)` is P1 completeness!
        assert_eq!(
            classify_self_diff(&unsup, &acc, &unsup, &unsup, None),
            SelfDiffClass::Finding(Bucket::P1FalseReject, "compute_on_unsupported_off_accept")
        );
        // GC changing Accepted <-> Unsupported or Rejected <-> Unsupported is flagged as P2!
        assert_eq!(
            classify_self_diff(&acc, &acc, &unsup, &acc, None),
            SelfDiffClass::Finding(Bucket::P2CrashTimeout, "low_gc_unsupported_mismatch")
        );
        assert_eq!(
            classify_self_diff(&rej, &rej, &rej, &unsup, None),
            SelfDiffClass::Finding(Bucket::P2CrashTimeout, "large_heap_gc_unsupported_mismatch")
        );
        // Parallel 3-state mismatch (including Rejected vs Unsupported) is caught as P2!
        assert_eq!(
            classify_parallel(&rej, &unsup),
            Some((Bucket::P2CrashTimeout, "parallel_verdict_nondeterminism"))
        );

        // Review fix #1: two distinct minimal P0 docs with identical generic error strings MUST NOT collide!
        let mut b1 = ExportBuilder::new();
        let prop1 = b1.sort(0);
        let n1 = b1.name("BugA");
        b1.add_axiom(n1, vec![], prop1);
        let doc1 = b1.finish();

        let mut b2 = ExportBuilder::new();
        let prop2 = b2.sort(0);
        let n2 = b2.name("BugB");
        b2.add_axiom(n2, vec![], prop2);
        let doc2 = b2.finish();

        let p0_sig1 = ArtifactStore::p0_minimal_signature("oracle_reject_leck_accept", &doc1);
        let p0_sig2 = ArtifactStore::p0_minimal_signature("oracle_reject_leck_accept", &doc2);
        assert_ne!(
            p0_sig1, p0_sig2,
            "distinct minimal P0 reproducers must keep distinct signatures"
        );
        assert_eq!(
            p0_sig1,
            ArtifactStore::p0_minimal_signature("oracle_reject_leck_accept", &doc1)
        );
    }

    #[test]
    fn bucketing_and_artifact_store_classify_p0_p1_p2_and_deduplicate() {
        let acc = dummy_accepted();
        let rej = CheckOutcome::Rejected {
            stage: "check".into(),
            error: "while replaying 'A':\n(kernel) type mismatch at decl 12".into(),
        };
        let pin = CheckOutcome::Rejected {
            stage: "check".into(),
            error: "invalid: incompatible primitive Nat.add (deadbeef)".into(),
        };
        let to = CheckOutcome::Timeout { timeout_ms: 500 };

        assert_eq!(
            classify_vs_oracle(&acc, &rej),
            Some((Bucket::P0FalseAccept, "oracle_reject_leck_accept"))
        );
        assert_eq!(
            classify_vs_oracle(&rej, &acc),
            Some((Bucket::P1FalseReject, "oracle_accept_leck_reject"))
        );
        assert_eq!(classify_vs_oracle(&pin, &acc), None);
        assert_eq!(
            classify_vs_oracle(&to, &acc),
            Some((Bucket::P2CrashTimeout, "leck_timeout"))
        );
        assert_eq!(
            classify_vs_oracle(&acc, &to),
            Some((Bucket::P2CrashTimeout, "oracle_timeout"))
        );

        let rej2 = CheckOutcome::Rejected {
            stage: "check".into(),
            error: "while replaying 'A':\n(kernel) type mismatch at decl 999".into(),
        };
        let s1 = ArtifactStore::signature(
            Bucket::P1FalseReject,
            "oracle_accept_leck_reject",
            "seedA|mut1",
            &rej,
            &acc,
        );
        let s2 = ArtifactStore::signature(
            Bucket::P1FalseReject,
            "oracle_accept_leck_reject",
            "seedA|mut1",
            &rej2,
            &acc,
        );
        let s3 = ArtifactStore::signature(
            Bucket::P1FalseReject,
            "oracle_accept_leck_reject",
            "seedB|mut2",
            &rej2,
            &acc,
        );
        assert_eq!(s1, s2);
        assert_ne!(s1, s3);

        let mut tmp = std::env::temp_dir();
        tmp.push(format!("leck-fuzz-bucket-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        let mut store = ArtifactStore::new(tmp.clone()).unwrap();
        let mut b = ExportBuilder::new();
        let prop = b.sort(0);
        let n = b.name("A");
        b.add_axiom(n, vec![], prop);
        let doc = b.finish();
        let p0_sig = ArtifactStore::p0_minimal_signature("oracle_reject_leck_accept", &doc);
        let saved = store
            .save_finding(
                Bucket::P0FalseAccept,
                "oracle_reject_leck_accept",
                &p0_sig,
                "unit_test",
                1,
                0,
                "synthetic".into(),
                &doc,
                Some((&doc, 3)),
                acc,
                "official",
                rej,
            )
            .unwrap();
        assert!(saved.join("original.ndjson").exists());
        assert!(saved.join("minimal.ndjson").exists());
        assert!(saved.join("report.json").exists());
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn layer2_mutator_produces_valid_json_across_all_seeds() {
        let seeds = layer2::load_seeds(None).unwrap();
        let mut rng = Rng::new(12345);
        for _ in 0..80 {
            let m = layer2::mutate_seed(&seeds, &mut rng);
            let txt = m.doc.to_ndjson();
            let round = ExportDoc::from_ndjson(&txt);
            assert!(
                round.is_ok(),
                "mutated NDJSON failed parse: {:?}",
                m.mutations
            );
            let _ = check_leck_in_process(txt.as_bytes(), LeckRunOptions::default());
        }
        let _ = BinderInfo::Default;
    }
}
