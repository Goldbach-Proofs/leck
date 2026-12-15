//! P0 / P1 / P2 severity bucketing, signature deduplication, and reproducible artifact writer.
use crate::ndjson::ExportDoc;
use crate::runner::CheckOutcome;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum Bucket {
    /// Soundness failure: official kernel rejected while `leck-kernel` accepted,
    /// OR `compute=on` vs `compute=off` self-differential verdict mismatch!
    P0FalseAccept,
    /// Completeness failure: official kernel accepted while `leck-kernel` rejected or declined.
    P1FalseReject,
    /// Stability / reliability issue: crash, panic, timeout, or concurrency/GC divergence.
    P2CrashTimeout,
}

impl Bucket {
    pub fn dir_name(self) -> &'static str {
        match self {
            Self::P0FalseAccept => "P0_false_accept",
            Self::P1FalseReject => "P1_false_reject",
            Self::P2CrashTimeout => "P2_crash_timeout",
        }
    }

    pub fn code(self) -> &'static str {
        match self {
            Self::P0FalseAccept => "P0",
            Self::P1FalseReject => "P1",
            Self::P2CrashTimeout => "P2",
        }
    }
}

/// Classify a differential comparison between `leck-kernel` and the official Lean 4.36.0 oracle.
/// Returns `None` when both agree (or when `leck` hit its intentional pinned-prelude rejection).
pub fn classify_vs_oracle(
    leck: &CheckOutcome,
    oracle: &CheckOutcome,
) -> Option<(Bucket, &'static str)> {
    // 1. Crashes / timeouts go to P2.
    if leck.is_crash_or_timeout() {
        let sub = match leck {
            CheckOutcome::Timeout { .. } => "leck_timeout",
            _ => "leck_crash",
        };
        return Some((Bucket::P2CrashTimeout, sub));
    }
    if oracle.is_crash_or_timeout() {
        let sub = match oracle {
            CheckOutcome::Timeout { .. } => "oracle_timeout",
            _ => "oracle_crash",
        };
        return Some((Bucket::P2CrashTimeout, sub));
    }

    // 2. Verdict comparison.
    match (leck, oracle) {
        (CheckOutcome::Accepted { .. }, CheckOutcome::Accepted { .. }) => None,
        (CheckOutcome::Rejected { .. }, CheckOutcome::Rejected { .. }) => None,
        (CheckOutcome::Unsupported { .. }, CheckOutcome::Rejected { .. }) => None,
        (CheckOutcome::Accepted { .. }, CheckOutcome::Rejected { .. }) => {
            Some((Bucket::P0FalseAccept, "oracle_reject_leck_accept"))
        }
        (CheckOutcome::Rejected { .. }, CheckOutcome::Accepted { .. }) => {
            if leck.is_pinned_prelude_reject() {
                // Intentional design choice in `kernel/src/prelude.rs`.
                return None;
            }
            Some((Bucket::P1FalseReject, "oracle_accept_leck_reject"))
        }
        (CheckOutcome::Unsupported { .. }, CheckOutcome::Accepted { .. }) => {
            Some((Bucket::P1FalseReject, "oracle_accept_leck_unsupported"))
        }
        _ => None,
    }
}

/// Classify an in-process Layer 1 self-differential run across:
/// - `compute_on`: default `compute.rs` fast path
/// - `compute_off`: `disable_compute = true` (ordinary conversion fallback)
/// - `low_gc`: low-threshold high-frequency GC (`gc_threshold = Some(32)` + byte target)
/// - `large_gc`: low-threshold GC + `force_large_heap_paths = true`
/// - `parallel`: multi-threaded `-j 4`
pub fn classify_self_diff(
    compute_on: &CheckOutcome,
    compute_off: &CheckOutcome,
    low_gc: &CheckOutcome,
    large_gc: &CheckOutcome,
    parallel: Option<&CheckOutcome>,
) -> Option<(Bucket, &'static str)> {
    for (tag, o) in [
        ("compute_on", compute_on),
        ("compute_off", compute_off),
        ("low_gc", low_gc),
        ("large_gc", large_gc),
    ] {
        if o.is_crash_or_timeout() {
            return Some((
                Bucket::P2CrashTimeout,
                match (tag, o) {
                    ("low_gc", CheckOutcome::Crash { .. }) => "low_gc_crash",
                    ("large_gc", CheckOutcome::Crash { .. }) => "large_gc_crash",
                    ("compute_off", CheckOutcome::Timeout { .. }) => "compute_off_timeout",
                    (_, CheckOutcome::Timeout { .. }) => "leck_timeout",
                    _ => "leck_crash",
                },
            ));
        }
    }
    if let Some(par) = parallel
        && par.is_crash_or_timeout()
    {
        return Some((Bucket::P2CrashTimeout, "parallel_crash_or_timeout"));
    }

    // Check `compute=on` vs `compute=off` soundness / completeness discrepancy!
    match (compute_on.is_accepted(), compute_off.is_accepted()) {
        (true, false) => return Some((Bucket::P0FalseAccept, "compute_on_accept_off_reject")),
        (false, true) => return Some((Bucket::P1FalseReject, "compute_on_reject_off_accept")),
        _ => {}
    }

    // Check GC modes vs `compute_on`.
    if low_gc.is_accepted() != compute_on.is_accepted() {
        return Some((Bucket::P0FalseAccept, "low_gc_verdict_mismatch"));
    }
    if large_gc.is_accepted() != compute_on.is_accepted() {
        return Some((Bucket::P0FalseAccept, "large_heap_gc_verdict_mismatch"));
    }
    if let Some(par) = parallel
        && par.is_accepted() != compute_on.is_accepted()
    {
        return Some((Bucket::P2CrashTimeout, "parallel_verdict_nondeterminism"));
    }
    None
}

#[derive(Debug, Serialize)]
pub struct FindingReport {
    pub bucket: Bucket,
    pub sub_kind: String,
    pub signature: String,
    pub layer: String,
    pub seed: u64,
    pub case_index: u64,
    pub source_desc: String,
    pub original_decls: usize,
    pub minimal_decls: Option<usize>,
    pub shrink_evals: Option<usize>,
    pub leck_outcome: CheckOutcome,
    pub reference_label: String,
    pub reference_outcome: CheckOutcome,
    pub repro_command: String,
}

pub struct ArtifactStore {
    root: PathBuf,
    seen_signatures: HashSet<String>,
    pub counts: [u64; 3],
    pub unique_saved: [u64; 3],
}

impl ArtifactStore {
    pub fn new(root: PathBuf) -> Result<Self, String> {
        for b in [
            Bucket::P0FalseAccept,
            Bucket::P1FalseReject,
            Bucket::P2CrashTimeout,
        ] {
            let p = root.join(b.dir_name());
            fs::create_dir_all(&p)
                .map_err(|e| format!("failed to create bucket dir {}: {e}", p.display()))?;
        }
        Ok(Self {
            root,
            seen_signatures: HashSet::new(),
            counts: [0; 3],
            unique_saved: [0; 3],
        })
    }

    fn bucket_idx(b: Bucket) -> usize {
        match b {
            Bucket::P0FalseAccept => 0,
            Bucket::P1FalseReject => 1,
            Bucket::P2CrashTimeout => 2,
        }
    }

    pub fn signature(
        bucket: Bucket,
        sub_kind: &str,
        leck: &CheckOutcome,
        reference: &CheckOutcome,
    ) -> String {
        let norm = |s: &str| -> String {
            // Collapse runs of digits into `#` so structurally identical errors deduplicate cleanly.
            let mut out = String::new();
            let mut in_digits = false;
            for c in s.lines().next().unwrap_or("").chars() {
                if c.is_ascii_digit() {
                    if !in_digits {
                        out.push('#');
                        in_digits = true;
                    }
                } else {
                    in_digits = false;
                    out.push(c);
                }
                if out.len() >= 120 {
                    break;
                }
            }
            out
        };
        let key = format!(
            "{}|{}|{}|{}",
            bucket.code(),
            sub_kind,
            norm(leck.error_text()),
            norm(reference.error_text())
        );
        let mut h = Sha256::new();
        h.update(key.as_bytes());
        let hex = format!("{:x}", h.finalize());
        format!("{}_{}", sub_kind, &hex[..10])
    }

    pub fn is_duplicate(&self, sig: &str) -> bool {
        self.seen_signatures.contains(sig)
    }

    pub fn record_hit(&mut self, bucket: Bucket) {
        self.counts[Self::bucket_idx(bucket)] += 1;
    }

    #[allow(clippy::too_many_arguments)]
    pub fn save_finding(
        &mut self,
        bucket: Bucket,
        sub_kind: &str,
        sig: &str,
        layer: &str,
        seed: u64,
        case_index: u64,
        source_desc: String,
        original: &ExportDoc,
        minimal: Option<(&ExportDoc, usize)>,
        leck_outcome: CheckOutcome,
        reference_label: &str,
        reference_outcome: CheckOutcome,
    ) -> Result<PathBuf, String> {
        self.seen_signatures.insert(sig.to_string());
        let bidx = Self::bucket_idx(bucket);
        self.unique_saved[bidx] += 1;

        let dir = self
            .root
            .join(bucket.dir_name())
            .join(format!("{:04}_{sig}", self.unique_saved[bidx]));
        fs::create_dir_all(&dir)
            .map_err(|e| format!("failed creating finding dir {}: {e}", dir.display()))?;

        let orig_path = dir.join("original.ndjson");
        fs::write(&orig_path, original.to_ndjson())
            .map_err(|e| format!("failed writing {}: {e}", orig_path.display()))?;

        let (minimal_decls, shrink_evals, repro_target) = if let Some((min_doc, evals)) = minimal {
            let min_path = dir.join("minimal.ndjson");
            fs::write(&min_path, min_doc.to_ndjson())
                .map_err(|e| format!("failed writing {}: {e}", min_path.display()))?;
            (Some(min_doc.decls.len()), Some(evals), min_path)
        } else {
            (None, None, orig_path)
        };

        let report = FindingReport {
            bucket,
            sub_kind: sub_kind.to_string(),
            signature: sig.to_string(),
            layer: layer.to_string(),
            seed,
            case_index,
            source_desc,
            original_decls: original.decls.len(),
            minimal_decls,
            shrink_evals,
            leck_outcome,
            reference_label: reference_label.to_string(),
            reference_outcome,
            repro_command: format!("leck-kernel {}", repro_target.display()),
        };
        let report_path = dir.join("report.json");
        let pretty = serde_json::to_string_pretty(&report)
            .map_err(|e| format!("failed serializing report: {e}"))?;
        fs::write(&report_path, pretty)
            .map_err(|e| format!("failed writing {}: {e}", report_path.display()))?;
        Ok(dir)
    }

    pub fn root(&self) -> &Path {
        &self.root
    }
}
