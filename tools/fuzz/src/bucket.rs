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
    /// OR `compute=on` accepted while `compute=off`/GC rejected (explicit 3-state match).
    P0FalseAccept,
    /// Completeness failure: official kernel accepted while `leck-kernel` rejected or declined,
    /// OR `compute=on` rejected/declined while `compute=off` accepted.
    P1FalseReject,
    /// Stability / reliability issue: crash, panic, timeout, GC unsupported divergence,
    /// or multi-thread `-j 1` vs `-j N` nondeterminism.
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

/// Result of classifying Layer 1 self-differential modes with explicit 3-state matching.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelfDiffClass {
    /// All modes agree cleanly.
    Agree,
    /// `compute=on` accepted while `compute=off` returned `Unsupported` (e.g. recursion depth /
    /// resource bound on slow general conversion) — expected, NOT a P0 soundness bug.
    ComputeOffUnsupported,
    /// Actionable P0 / P1 / P2 finding.
    Finding(Bucket, &'static str),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TriState {
    Accepted,
    Rejected,
    Unsupported,
}

fn tri_state(o: &CheckOutcome) -> Option<TriState> {
    match o {
        CheckOutcome::Accepted { .. } => Some(TriState::Accepted),
        CheckOutcome::Rejected { .. } => Some(TriState::Rejected),
        CheckOutcome::Unsupported { .. } => Some(TriState::Unsupported),
        CheckOutcome::Timeout { .. } | CheckOutcome::Crash { .. } => None,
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

    // 2. Explicit 3-state verdict comparison.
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

/// Classify a `-j 1` vs `-j N` parallel cross-check (used by both Layer 1 and Layer 2).
pub fn classify_parallel(
    serial: &CheckOutcome,
    parallel: &CheckOutcome,
) -> Option<(Bucket, &'static str)> {
    if parallel.is_crash_or_timeout() {
        let sub = match parallel {
            CheckOutcome::Timeout { .. } => "parallel_timeout",
            _ => "parallel_crash",
        };
        return Some((Bucket::P2CrashTimeout, sub));
    }
    if serial.is_crash_or_timeout() {
        return None;
    }
    if tri_state(serial) != tri_state(parallel) {
        return Some((Bucket::P2CrashTimeout, "parallel_verdict_nondeterminism"));
    }
    None
}

/// Classify a Layer 1 self-differential run across:
/// - `compute_on`: default `compute.rs` fast path
/// - `compute_off`: `disable_compute = true` (ordinary conversion fallback)
/// - `low_gc`: low-threshold high-frequency GC
/// - `large_gc`: low-threshold GC + `force_large_heap_paths = true`
/// - `parallel`: multi-threaded `-j N`
///
/// Uses explicit 3-state (`Accepted` / `Rejected` / `Unsupported`) matching so that
/// `(compute_on=Accepted, compute_off=Unsupported)` is counted separately rather than
/// misreported as a P0 soundness bug.
pub fn classify_self_diff(
    compute_on: &CheckOutcome,
    compute_off: &CheckOutcome,
    low_gc: &CheckOutcome,
    large_gc: &CheckOutcome,
    parallel: Option<&CheckOutcome>,
) -> SelfDiffClass {
    for (tag, o) in [
        ("compute_on", compute_on),
        ("compute_off", compute_off),
        ("low_gc", low_gc),
        ("large_gc", large_gc),
    ] {
        if o.is_crash_or_timeout() {
            return SelfDiffClass::Finding(
                Bucket::P2CrashTimeout,
                match (tag, o) {
                    ("low_gc", CheckOutcome::Crash { .. }) => "low_gc_crash",
                    ("large_gc", CheckOutcome::Crash { .. }) => "large_gc_crash",
                    ("compute_off", CheckOutcome::Timeout { .. }) => "compute_off_timeout",
                    (_, CheckOutcome::Timeout { .. }) => "leck_timeout",
                    _ => "leck_crash",
                },
            );
        }
    }
    if let Some(par) = parallel
        && let Some((b, sub)) = classify_parallel(compute_on, par)
    {
        return SelfDiffClass::Finding(b, sub);
    }

    let (Some(s_on), Some(s_off), Some(s_low), Some(s_large)) = (
        tri_state(compute_on),
        tri_state(compute_off),
        tri_state(low_gc),
        tri_state(large_gc),
    ) else {
        return SelfDiffClass::Finding(Bucket::P2CrashTimeout, "unexpected_state");
    };

    // 1) Check low-threshold GC and large-heap-path GC against `compute_on`.
    // Same algorithm with different GC thresholds should never change any of the 3 states!
    for (s_gc, verdict_sub, unsup_sub) in [
        (
            s_low,
            "low_gc_verdict_mismatch",
            "low_gc_unsupported_mismatch",
        ),
        (
            s_large,
            "large_heap_gc_verdict_mismatch",
            "large_heap_gc_unsupported_mismatch",
        ),
    ] {
        match (s_on, s_gc) {
            (a, b) if a == b => {}
            (TriState::Accepted, TriState::Rejected) | (TriState::Rejected, TriState::Accepted) => {
                return SelfDiffClass::Finding(Bucket::P0FalseAccept, verdict_sub);
            }
            _ => {
                return SelfDiffClass::Finding(Bucket::P2CrashTimeout, unsup_sub);
            }
        }
    }

    // 2) Check `compute=on` vs `compute=off` using explicit 3-state semantics.
    match (s_on, s_off) {
        (TriState::Accepted, TriState::Rejected) => {
            SelfDiffClass::Finding(Bucket::P0FalseAccept, "compute_on_accept_off_reject")
        }
        (TriState::Rejected, TriState::Accepted) => {
            SelfDiffClass::Finding(Bucket::P1FalseReject, "compute_on_reject_off_accept")
        }
        (TriState::Unsupported, TriState::Accepted) => {
            SelfDiffClass::Finding(Bucket::P1FalseReject, "compute_on_unsupported_off_accept")
        }
        (TriState::Accepted, TriState::Unsupported) => SelfDiffClass::ComputeOffUnsupported,
        _ => SelfDiffClass::Agree,
    }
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

    /// Signature for P0 findings based on the canonical minimized NDJSON reproducer so that
    /// distinct soundness bugs sharing a generic error header are never silently deduplicated.
    pub fn p0_minimal_signature(sub_kind: &str, minimal: &ExportDoc) -> String {
        let mut h = Sha256::new();
        h.update(b"P0-minimal|");
        h.update(sub_kind.as_bytes());
        h.update(b"|");
        h.update(minimal.to_ndjson().as_bytes());
        let hex = format!("{:x}", h.finalize());
        format!("{}_{}", sub_kind, &hex[..12])
    }

    /// Signature for P1 / P2 findings combining bucket, sub_kind, normalized source tag,
    /// and the first 2 non-empty normalized error lines from both sides.
    pub fn signature(
        bucket: Bucket,
        sub_kind: &str,
        source_tag: &str,
        leck: &CheckOutcome,
        reference: &CheckOutcome,
    ) -> String {
        let norm_text = |s: &str| -> String {
            let mut out = String::new();
            let mut in_digits = false;
            let mut lines_taken = 0usize;
            for line in s.lines() {
                let t = line.trim();
                if t.is_empty() {
                    continue;
                }
                if lines_taken > 0 {
                    out.push_str(" // ");
                }
                for c in t.chars() {
                    if c.is_ascii_digit() {
                        if !in_digits {
                            out.push('#');
                            in_digits = true;
                        }
                    } else {
                        in_digits = false;
                        out.push(c);
                    }
                    if out.len() >= 180 {
                        return out;
                    }
                }
                in_digits = false;
                lines_taken += 1;
                if lines_taken >= 2 {
                    break;
                }
            }
            out
        };
        let key = format!(
            "{}|{}|{}|{}|{}",
            bucket.code(),
            sub_kind,
            norm_text(source_tag),
            norm_text(leck.error_text()),
            norm_text(reference.error_text())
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
