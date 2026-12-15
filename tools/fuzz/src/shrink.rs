//! Declaration-level minimizer (shrinker) for P0 (false accept) and P1 (false reject) findings.
//!
//! Strategy:
//! 1. Binary search the shortest prefix `decls[0..k]` that still triggers the exact discrepancy.
//! 2. Chunked ddmin + backward single-declaration pruning (respecting referenced constants first,
//!    then trying general deletion so redundant intermediate declarations disappear cleanly).
//! 3. Axiom abstraction: replace non-essential `Def`/`Thm`/`Opaque` bodies with `Axiom` of the
//!    same signature whenever doing so preserves the discrepancy.
//! 4. `ExportDoc::compact()` to drop dead `in`/`il`/`ie` records and densely renumber indices.
use crate::ndjson::ExportDoc;
use std::collections::HashSet;

#[derive(Debug, Clone)]
pub struct ShrinkResult {
    pub minimal: ExportDoc,
    pub original_decls: usize,
    pub minimal_decls: usize,
    pub evals: usize,
}

/// Shrink `doc` while `reproduces(&candidate)` remains `true`, bounded by `max_evals`.
pub fn shrink_declarations(
    doc: &ExportDoc,
    max_evals: usize,
    mut reproduces: impl FnMut(&ExportDoc) -> bool,
) -> ShrinkResult {
    let original_decls = doc.decls.len();
    let mut best = doc.clone();
    let mut evals = 0usize;

    macro_rules! check {
        ($cand:expr) => {{
            if evals >= max_evals {
                false
            } else {
                evals += 1;
                reproduces($cand)
            }
        }};
    }

    // Phase 1: Binary search the shortest failing prefix.
    if best.decls.len() > 1 {
        let mut lo = 1usize;
        let mut hi = best.decls.len();
        while lo < hi && evals < max_evals {
            let mid = lo + (hi - lo) / 2;
            let mut cand = best.clone();
            cand.decls.truncate(mid);
            if check!(&cand) {
                hi = mid;
                best = cand;
            } else {
                lo = mid + 1;
            }
        }
    }

    // Phase 2a: Chunked ddmin over declarations.
    let mut chunk_size = best.decls.len() / 2;
    while chunk_size >= 2 && evals < max_evals {
        let mut idx = 0usize;
        let mut changed = false;
        while idx < best.decls.len() && evals < max_evals {
            let end = (idx + chunk_size).min(best.decls.len());
            if end - idx == best.decls.len() {
                break;
            }
            let mut cand = best.clone();
            cand.decls.drain(idx..end);
            if !cand.decls.is_empty() && check!(&cand) {
                best = cand;
                changed = true;
            } else {
                idx += chunk_size;
            }
        }
        if !changed {
            chunk_size /= 2;
        }
    }

    // Phase 2b: Fixpoint backward single-declaration removal.
    let mut progress = true;
    while progress && best.decls.len() > 1 && evals < max_evals {
        progress = false;
        let referenced = collect_later_references(&best);
        for i in (0..best.decls.len()).rev() {
            if evals >= max_evals || best.decls.len() <= 1 {
                break;
            }
            let defs = best.decls[i].defined_names();
            if defs.iter().any(|n| referenced[i].contains(n)) {
                continue;
            }
            let mut cand = best.clone();
            cand.decls.remove(i);
            if check!(&cand) {
                best = cand;
                progress = true;
                break;
            }
        }
        if progress {
            continue;
        }
        for i in (0..best.decls.len()).rev() {
            if evals >= max_evals || best.decls.len() <= 1 {
                break;
            }
            let mut cand = best.clone();
            cand.decls.remove(i);
            if check!(&cand) {
                best = cand;
                progress = true;
                break;
            }
        }
    }

    // Phase 3: Axiom abstraction (convert non-essential `Def`/`Thm`/`Opaque` bodies into `Axiom`s).
    for i in 0..best.decls.len() {
        if evals >= max_evals {
            break;
        }
        if let Some(ax) = best.decls[i].to_axiom() {
            let mut cand = best.clone();
            cand.decls[i] = ax;
            if check!(&cand) {
                best = cand;
            }
        }
    }

    // Phase 4: Compact unused `in`/`il`/`ie` tables and renumber densely.
    let compacted = best.compact();
    let minimal = if evals < max_evals && check!(&compacted) {
        compacted
    } else {
        best
    };

    let minimal_decls = minimal.decls.len();
    ShrinkResult {
        minimal,
        original_decls,
        minimal_decls,
        evals,
    }
}

/// For each declaration `i`, compute the set of constant names referenced by declarations `j > i`.
fn collect_later_references(doc: &ExportDoc) -> Vec<HashSet<u32>> {
    let n = doc.decls.len();
    let mut later = vec![HashSet::new(); n];
    let mut acc = HashSet::new();
    for i in (0..n).rev() {
        later[i] = acc.clone();
        acc.extend(doc.decl_referenced_consts(&doc.decls[i]));
    }
    later
}
