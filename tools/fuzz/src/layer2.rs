//! Layer 2: Seed-based near-well-typed semantic mutator for NDJSON `3.1.0` exports.
//! Loads genuine Lean 4.36.0 fixtures (and optional user seeds) and applies targeted
//! kernel-semantic mutations across universes, expressions, inductives, projections,
//! quotients, reducibility hints, and proof terms.
use crate::ndjson::{
    BinderInfo, DeclRec, ExportBuilder, ExportDoc, ExprRec, Hints, LevelRec, PINNED_PRELUDE_NAMES,
    QuotKind, Safety,
};
use crate::rng::Rng;
use serde_json::json;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

const EMBEDDED_SEEDS: &[(&str, &str)] = &[
    (
        "box-prop",
        include_str!("../../../kernel/src/input/fixtures/box-prop.ndjson"),
    ),
    (
        "k-elim",
        include_str!("../../../kernel/src/input/fixtures/k-elim.ndjson"),
    ),
    (
        "mutual-ind",
        include_str!("../../../kernel/src/input/fixtures/mutual-ind.ndjson"),
    ),
    (
        "nested",
        include_str!("../../../kernel/src/input/fixtures/nested.ndjson"),
    ),
    (
        "nested-index",
        include_str!("../../../kernel/src/input/fixtures/nested-index.ndjson"),
    ),
    (
        "open-arithmetic",
        include_str!("../../../kernel/src/input/fixtures/open-arithmetic.ndjson"),
    ),
    (
        "pair-eta",
        include_str!("../../../kernel/src/input/fixtures/pair-eta.ndjson"),
    ),
    (
        "projections",
        include_str!("../../../kernel/src/input/fixtures/projections.ndjson"),
    ),
    (
        "quotient",
        include_str!("../../../kernel/src/input/fixtures/quotient.ndjson"),
    ),
    (
        "successor-chain",
        include_str!("../../../kernel/src/input/fixtures/successor-chain.ndjson"),
    ),
    (
        "ticket",
        include_str!("../../../kernel/src/input/fixtures/ticket.ndjson"),
    ),
];

#[derive(Debug, Clone)]
pub struct SeedEntry {
    pub name: String,
    pub doc: ExportDoc,
    /// Indices of declarations that belong to pinned prelude symbols (kept intact during mutation
    /// to avoid noisy intentional `incompatible primitive` rejections).
    pub protected_decls: HashSet<usize>,
}

#[derive(Debug, Clone)]
pub struct MutatedCase {
    pub seed_name: String,
    pub mutations: Vec<String>,
    pub doc: ExportDoc,
}

impl SeedEntry {
    pub fn new(name: String, doc: ExportDoc) -> Self {
        let protected_decls = compute_protected_decls(&doc);
        Self {
            name,
            doc,
            protected_decls,
        }
    }
}

/// Mark declarations whose names are in `PINNED_PRELUDE_NAMES` (and their transitive deps)
/// as protected so mutations focus on user declarations rather than intentional prelude pins.
fn compute_protected_decls(doc: &ExportDoc) -> HashSet<usize> {
    let pinned: HashSet<&str> = PINNED_PRELUDE_NAMES.iter().copied().collect();
    let mut decl_of_name: HashMap<u32, usize> = HashMap::new();
    let mut stack = Vec::new();
    for (idx, d) in doc.decls.iter().enumerate() {
        for n in d.defined_names() {
            decl_of_name.insert(n, idx);
            if pinned.contains(doc.name_string(n).as_str()) {
                stack.push(idx);
            }
        }
    }
    let mut protected = HashSet::new();
    while let Some(di) = stack.pop() {
        if !protected.insert(di) {
            continue;
        }
        for cname in doc.decl_referenced_consts(&doc.decls[di]) {
            if let Some(&dep) = decl_of_name.get(&cname)
                && !protected.contains(&dep)
            {
                stack.push(dep);
            }
        }
    }
    protected
}

/// Load built-in embedded Lean 4.36.0 fixtures, programmatic universe-polymorphic seeds,
/// and any extra `.ndjson` files in `extra_dir`.
pub fn load_seeds(extra_dir: Option<&Path>) -> Result<Vec<SeedEntry>, String> {
    let mut seeds = Vec::new();
    for &(name, src) in EMBEDDED_SEEDS {
        let doc = ExportDoc::from_ndjson(src)
            .map_err(|e| format!("failed to parse embedded seed `{name}`: {e}"))?;
        seeds.push(SeedEntry::new(name.to_string(), doc));
    }
    seeds.push(build_universe_poly_seed());
    seeds.push(build_imax_and_prop_eta_seed());

    if let Some(dir) = extra_dir {
        let entries = fs::read_dir(dir)
            .map_err(|e| format!("cannot read seeds dir {}: {e}", dir.display()))?;
        let mut paths = Vec::new();
        for ent in entries {
            let ent = ent.map_err(|e| format!("dir entry error: {e}"))?;
            let p = ent.path();
            if p.extension().and_then(|s| s.to_str()) == Some("ndjson") {
                paths.push(p);
            }
        }
        paths.sort();
        for p in paths {
            let txt = fs::read_to_string(&p)
                .map_err(|e| format!("failed reading {}: {e}", p.display()))?;
            if let Ok(doc) = ExportDoc::from_ndjson(&txt) {
                let name = p
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or("seed")
                    .to_string();
                seeds.push(SeedEntry::new(name, doc));
            }
        }
    }
    Ok(seeds)
}

/// Valid universe-polymorphic seed exercising `Sort (max 1 (u+1))`, `imax`, and closures.
fn build_universe_poly_seed() -> SeedEntry {
    let mut b = ExportBuilder::new();
    let u_n = b.name("u");
    let v_n = b.name("v");
    let u = b.level_param(u_n);
    let v = b.level_param(v_n);
    let l1 = b.level_succ(0);
    let u1 = b.level_succ(u);
    let v1 = b.level_succ(v);
    let imax_uv = b.level_imax(u, v);
    let max_1_u1 = b.level_max(l1, u1);

    let prop = b.sort(0);
    let type0 = b.sort(l1);
    let su = b.sort(u);
    let sv = b.sort(v);
    let su1 = b.sort(u1);
    let simax = b.sort(imax_uv);
    let smax = b.sort(max_1_u1);

    let a_n = b.name("A");
    let b_n = b.name("B");
    let x_n = b.name("x");
    let f_n = b.name("f");

    // def Id.{u} (A : Sort u) (x : A) : A := x
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);
    let id_ty1 = b.forall_e(x_n, bv0, bv1, BinderInfo::Default);
    let id_ty = b.forall_e(a_n, su, id_ty1, BinderInfo::Implicit);
    let id_val1 = b.lam(x_n, bv0, bv0, BinderInfo::Default);
    let id_val = b.lam(a_n, su, id_val1, BinderInfo::Implicit);
    let id_n = b.name("Poly.Id");
    b.add_def(id_n, vec![u_n], id_ty, id_val, Hints::Regular(1));

    // def Arrow.{u, v} (A : Sort u) (B : Sort v) : Sort (imax u v) := A -> B
    let arr_body = b.forall_e(x_n, bv1, bv1, BinderInfo::Default);
    let arr_ty1 = b.forall_e(b_n, sv, simax, BinderInfo::Default);
    let arr_ty = b.forall_e(a_n, su, arr_ty1, BinderInfo::Default);
    let arr_val1 = b.lam(b_n, sv, arr_body, BinderInfo::Default);
    let arr_val = b.lam(a_n, su, arr_val1, BinderInfo::Default);
    let arr_n = b.name("Poly.Arrow");
    b.add_def(arr_n, vec![u_n, v_n], arr_ty, arr_val, Hints::Regular(1));

    // def Family.{u} : Sort (max 1 (u+1)) := (Prop -> Prop) -> Sort u
    let p2p = b.forall_e(x_n, prop, prop, BinderInfo::Default);
    let fam_val = b.forall_e(f_n, p2p, su, BinderInfo::Default);
    let fam_n = b.name("Poly.Family");
    b.add_def(fam_n, vec![u_n], smax, fam_val, Hints::Regular(1));

    // def good : Family.{1} := fun _ => Prop
    let fam1 = b.cnst_id(fam_n, vec![l1]);
    let good_val = b.lam(f_n, p2p, prop, BinderInfo::Default);
    let good_n = b.name("Poly.good");
    b.add_def(good_n, vec![], fam1, good_val, Hints::Regular(2));

    // def wrap.{u} (A : Sort u) : Sort (u+1) := Sort u -> Sort u
    let wrap_val = b.forall_e(x_n, su, su, BinderInfo::Default);
    let wrap_ty = b.forall_e(a_n, su, su1, BinderInfo::Default);
    let wrap_lam = b.lam(a_n, su, wrap_val, BinderInfo::Default);
    let wrap_n = b.name("Poly.wrap");
    b.add_def(wrap_n, vec![u_n], wrap_ty, wrap_lam, Hints::Abbrev);

    // def useId : Prop -> Prop := Poly.Id.{1} (Prop -> Prop) (fun p => p)
    let id1 = b.cnst_id(id_n, vec![l1]);
    let id_p = b.lam(x_n, prop, bv0, BinderInfo::Default);
    let use_val = b.app_many(id1, &[p2p, id_p]);
    let use_n = b.name("Poly.useId");
    b.add_def(use_n, vec![], p2p, use_val, Hints::Regular(3));

    // Keep v1/type0 referenced by a simple polymorphic const def.
    let sv1 = b.sort(v1);
    let k_ty = b.forall_e(a_n, type0, sv1, BinderInfo::Default);
    let k_val = b.lam(a_n, type0, sv, BinderInfo::Default);
    let k_n = b.name("Poly.constSort");
    b.add_def(k_n, vec![v_n], k_ty, k_val, Hints::Regular(1));

    SeedEntry::new("poly-universes".to_string(), b.finish())
}

/// Valid seed exercising `imax u 0 == 0`, function eta, `let`, and Prop proof irrelevance.
fn build_imax_and_prop_eta_seed() -> SeedEntry {
    let mut b = ExportBuilder::new();
    let u_n = b.name("u");
    let u = b.level_param(u_n);
    let imax_u0 = b.level_imax(u, 0);
    let prop = b.sort(0);
    let su = b.sort(u);
    let s_imax = b.sort(imax_u0);

    let p_n = b.name("P");
    let x_n = b.name("x");
    let h_n = b.name("h");
    let f_n = b.name("f");
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);

    // axiom A.{u} : Sort u
    let a_n = b.name("Eta.A");
    b.add_axiom(a_n, vec![u_n], su);
    let au = b.cnst_id(a_n, vec![u]);

    // axiom P : Prop
    let p_decl = b.name("Eta.P");
    b.add_axiom(p_decl, vec![], prop);
    let p_c = b.cnst_id(p_decl, vec![]);

    // axiom h1 : P, axiom h2 : P
    let h1_n = b.name("Eta.h1");
    let h2_n = b.name("Eta.h2");
    b.add_axiom(h1_n, vec![], p_c);
    b.add_axiom(h2_n, vec![], p_c);
    let h1 = b.cnst_id(h1_n, vec![]);
    let h2 = b.cnst_id(h2_n, vec![]);

    // axiom D : P -> Prop
    let d_n = b.name("Eta.D");
    let d_ty = b.forall_e(h_n, p_c, prop, BinderInfo::Default);
    b.add_axiom(d_n, vec![], d_ty);
    let d_c = b.cnst_id(d_n, vec![]);

    // axiom dh1 : D h1
    let dh1_n = b.name("Eta.dh1");
    let d_h1 = b.app(d_c, h1);
    b.add_axiom(dh1_n, vec![], d_h1);
    let dh1 = b.cnst_id(dh1_n, vec![]);

    // theorem irrel : D h2 := dh1 (Prop proof irrelevance!)
    let d_h2 = b.app(d_c, h2);
    let irrel_n = b.name("Eta.irrel");
    b.add_thm(irrel_n, vec![], d_h2, dh1);

    // def imaxProp.{u} (x : A.{u}) : Sort (imax u 0) := P
    let ip_ty = b.forall_e(x_n, au, s_imax, BinderInfo::Default);
    let ip_val = b.lam(x_n, au, p_c, BinderInfo::Default);
    let ip_n = b.name("Eta.imaxProp");
    b.add_def(ip_n, vec![u_n], ip_ty, ip_val, Hints::Regular(1));

    // Function eta test: axiom F : (P -> P) -> Prop; axiom f : P -> P; axiom hf : F f
    // theorem etaOk : F (fun x => f x) := hf
    let p2p = b.forall_e(x_n, p_c, p_c, BinderInfo::Default);
    let fn_prop_n = b.name("Eta.F");
    let fn_prop_ty = b.forall_e(f_n, p2p, prop, BinderInfo::Default);
    b.add_axiom(fn_prop_n, vec![], fn_prop_ty);
    let fn_prop = b.cnst_id(fn_prop_n, vec![]);

    let f_decl = b.name("Eta.f");
    b.add_axiom(f_decl, vec![], p2p);
    let f_c = b.cnst_id(f_decl, vec![]);

    let hf_n = b.name("Eta.hf");
    let ff = b.app(fn_prop, f_c);
    b.add_axiom(hf_n, vec![], ff);
    let hf = b.cnst_id(hf_n, vec![]);

    let f_bv0 = b.app(f_c, bv0);
    let eta_f = b.lam(x_n, p_c, f_bv0, BinderInfo::Default);
    let f_eta_f = b.app(fn_prop, eta_f);
    let eta_ok_n = b.name("Eta.etaOk");
    b.add_thm(eta_ok_n, vec![], f_eta_f, hf);

    let _ = (p_n, bv1);
    SeedEntry::new("imax-prop-eta".to_string(), b.finish())
}

/// Apply 1..=3 targeted kernel-semantic mutations to a chosen seed.
pub fn mutate_seed(seeds: &[SeedEntry], rng: &mut Rng) -> MutatedCase {
    let seed = &seeds[rng.gen_range(seeds.len())];
    let mut doc = seed.doc.clone();
    let num_muts = match rng.gen_range(6) {
        0..=2 => 1,
        3..=4 => 2,
        _ => 3,
    };
    let mut log = Vec::with_capacity(num_muts);

    for _ in 0..num_muts {
        if let Some(desc) = apply_one_mutation(&mut doc, &seed.protected_decls, rng) {
            log.push(desc);
        }
    }
    if log.is_empty() {
        log.push("noop".to_string());
    }
    MutatedCase {
        seed_name: seed.name.clone(),
        mutations: log,
        doc,
    }
}

fn mutable_decl_indices(doc: &ExportDoc, protected: &HashSet<usize>) -> Vec<usize> {
    (0..doc.decls.len())
        .filter(|i| !protected.contains(i))
        .collect()
}

fn collect_decl_exprs(doc: &ExportDoc, decl: &DeclRec) -> Vec<u32> {
    let mut q = Vec::new();
    match decl {
        DeclRec::Axiom { ty, .. } | DeclRec::Quot { ty, .. } => q.push(*ty),
        DeclRec::Def { ty, value, .. }
        | DeclRec::Thm { ty, value, .. }
        | DeclRec::Opaque { ty, value, .. } => {
            q.push(*ty);
            q.push(*value);
        }
        DeclRec::Inductive(ind) => {
            for t in &ind.types {
                q.push(t.ty);
            }
            for c in &ind.ctors {
                q.push(c.ty);
            }
            for r in &ind.recs {
                q.push(r.ty);
                for rl in &r.rules {
                    q.push(rl.rhs);
                }
            }
        }
    }
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    while let Some(e) = q.pop() {
        if !seen.insert(e) {
            continue;
        }
        out.push(e);
        if let Some(rec) = doc.exprs.get(&e) {
            match rec {
                ExprRec::App { fn_, arg } => {
                    q.push(*fn_);
                    q.push(*arg);
                }
                ExprRec::Lam { ty, body, .. } | ExprRec::ForallE { ty, body, .. } => {
                    q.push(*ty);
                    q.push(*body);
                }
                ExprRec::LetE {
                    ty, value, body, ..
                } => {
                    q.push(*ty);
                    q.push(*value);
                    q.push(*body);
                }
                ExprRec::Proj { struct_expr, .. } => q.push(*struct_expr),
                ExprRec::MData { expr, .. } => q.push(*expr),
                _ => {}
            }
        }
    }
    out
}

/// Expressions owned ONLY by non-protected declarations (safe to mutate in place without
/// breaking pinned prelude hashes).
fn mutable_expr_ids(doc: &ExportDoc, protected: &HashSet<usize>) -> Vec<u32> {
    let mut prot_exprs = HashSet::new();
    for &i in protected {
        if let Some(d) = doc.decls.get(i) {
            prot_exprs.extend(collect_decl_exprs(doc, d));
        }
    }
    let mut cand = Vec::new();
    let mut seen = HashSet::new();
    for (i, d) in doc.decls.iter().enumerate() {
        if protected.contains(&i) {
            continue;
        }
        for e in collect_decl_exprs(doc, d) {
            if !prot_exprs.contains(&e) && seen.insert(e) {
                cand.push(e);
            }
        }
    }
    cand
}

fn mutable_level_ids(doc: &ExportDoc, protected: &HashSet<usize>) -> Vec<u32> {
    let mut prot_levels = HashSet::new();
    for &i in protected {
        if let Some(d) = doc.decls.get(i) {
            for e in collect_decl_exprs(doc, d) {
                collect_expr_levels(doc, e, &mut prot_levels);
            }
        }
    }
    doc.levels
        .keys()
        .copied()
        .filter(|l| !prot_levels.contains(l))
        .collect()
}

fn collect_expr_levels(doc: &ExportDoc, e: u32, out: &mut HashSet<u32>) {
    let mut stack = Vec::new();
    if let Some(rec) = doc.exprs.get(&e) {
        match rec {
            ExprRec::Sort(u) => stack.push(*u),
            ExprRec::Const { us, .. } => stack.extend(us),
            _ => {}
        }
    }
    while let Some(u) = stack.pop() {
        if u == 0 || !out.insert(u) {
            continue;
        }
        if let Some(l) = doc.levels.get(&u) {
            match l {
                LevelRec::Param(_) => {}
                LevelRec::Succ(a) => stack.push(*a),
                LevelRec::Max(a, b) | LevelRec::IMax(a, b) => {
                    stack.push(*a);
                    stack.push(*b);
                }
            }
        }
    }
}

fn apply_one_mutation(
    doc: &mut ExportDoc,
    protected: &HashSet<usize>,
    rng: &mut Rng,
) -> Option<String> {
    let mdecls = mutable_decl_indices(doc, protected);
    if mdecls.is_empty() {
        return None;
    }

    match rng.gen_range(18) {
        // 0: Universe level record mutation (max<->imax, swap args, succ peel/wrap).
        0 => {
            let mlevels = mutable_level_ids(doc, protected);
            let &lid = rng.choose(&mlevels)?;
            let old = doc.levels.get(&lid)?.clone();
            let (new_l, tag) = match old {
                LevelRec::Max(a, b) => {
                    if rng.gen_bool(1, 2) {
                        (LevelRec::IMax(a, b), "max->imax")
                    } else {
                        (LevelRec::Max(b, a), "max_swap")
                    }
                }
                LevelRec::IMax(a, b) => {
                    if rng.gen_bool(1, 2) {
                        (LevelRec::Max(a, b), "imax->max")
                    } else {
                        (LevelRec::IMax(b, a), "imax_swap")
                    }
                }
                LevelRec::Succ(a) => {
                    if a != 0 && rng.gen_bool(1, 2) {
                        if let Some(inner) = doc.levels.get(&a).cloned() {
                            (inner, "succ_peel")
                        } else {
                            (LevelRec::Succ(0), "succ_zero")
                        }
                    } else {
                        (LevelRec::Max(a, 0), "succ->max0")
                    }
                }
                LevelRec::Param(n) => {
                    if rng.gen_bool(1, 2) {
                        (LevelRec::Succ(0), "param->succ0")
                    } else {
                        // Replace with another name or level param if present.
                        (LevelRec::Param(n), "param_noop")
                    }
                }
            };
            if tag == "param_noop" {
                return None;
            }
            doc.levels.insert(lid, new_l);
            Some(format!("level[{lid}]:{tag}"))
        }

        // 1: Perturb Const universe arguments (drop, duplicate, zero, or swap).
        1 => {
            let mexprs = mutable_expr_ids(doc, protected);
            let consts: Vec<u32> = mexprs
                .into_iter()
                .filter(|e| matches!(doc.exprs.get(e), Some(ExprRec::Const { .. })))
                .collect();
            let &eid = rng.choose(&consts)?;
            let all_levels: Vec<u32> = std::iter::once(0u32)
                .chain(doc.levels.keys().copied())
                .collect();
            let ExprRec::Const { name, mut us } = doc.exprs.get(&eid)?.clone() else {
                return None;
            };
            let op = match rng.gen_range(4) {
                0 if !us.is_empty() => {
                    let pos = rng.gen_range(us.len());
                    let repl = *rng.choose(&all_levels)?;
                    us[pos] = repl;
                    "const_u_replace"
                }
                1 if !us.is_empty() => {
                    us.pop();
                    "const_u_drop"
                }
                2 => {
                    let add = *rng.choose(&all_levels)?;
                    us.push(add);
                    "const_u_push"
                }
                _ if us.len() >= 2 => {
                    us.swap(0, 1);
                    "const_u_swap"
                }
                _ => {
                    let add = *rng.choose(&all_levels)?;
                    us.push(add);
                    "const_u_push"
                }
            };
            doc.exprs.insert(eid, ExprRec::Const { name, us });
            Some(format!("expr[{eid}]:{op}"))
        }

        // 2: Perturb Sort(u) level.
        2 => {
            let mexprs = mutable_expr_ids(doc, protected);
            let sorts: Vec<u32> = mexprs
                .into_iter()
                .filter(|e| matches!(doc.exprs.get(e), Some(ExprRec::Sort(_))))
                .collect();
            let &eid = rng.choose(&sorts)?;
            let all_levels: Vec<u32> = std::iter::once(0u32)
                .chain(doc.levels.keys().copied())
                .collect();
            let new_u = *rng.choose(&all_levels)?;
            doc.exprs.insert(eid, ExprRec::Sort(new_u));
            Some(format!("expr[{eid}]:sort({new_u})"))
        }

        // 3: BVar index shift (±1).
        3 => {
            let mexprs = mutable_expr_ids(doc, protected);
            let bvars: Vec<u32> = mexprs
                .into_iter()
                .filter(|e| matches!(doc.exprs.get(e), Some(ExprRec::BVar(_))))
                .collect();
            let &eid = rng.choose(&bvars)?;
            let ExprRec::BVar(b) = doc.exprs[&eid] else {
                return None;
            };
            let nb = if b == 0 || rng.gen_bool(1, 2) {
                b.saturating_add(1)
            } else {
                b - 1
            };
            doc.exprs.insert(eid, ExprRec::BVar(nb));
            Some(format!("expr[{eid}]:bvar({b}->{nb})"))
        }

        // 4: BinderInfo flip (semantics-preserving in Lean 4 kernel — great P0/P1 detector!).
        4 => {
            let mexprs = mutable_expr_ids(doc, protected);
            let binders: Vec<u32> = mexprs
                .into_iter()
                .filter(|e| {
                    matches!(
                        doc.exprs.get(e),
                        Some(ExprRec::Lam { .. } | ExprRec::ForallE { .. })
                    )
                })
                .collect();
            let &eid = rng.choose(&binders)?;
            let new_bi = *rng.choose(&BinderInfo::all())?;
            match doc.exprs.get_mut(&eid)? {
                ExprRec::Lam { binder_info, .. } | ExprRec::ForallE { binder_info, .. } => {
                    *binder_info = new_bi;
                }
                _ => return None,
            }
            Some(format!("expr[{eid}]:binder_info({})", new_bi.as_str()))
        }

        // 5: Flip Lam <-> ForallE.
        5 => {
            let mexprs = mutable_expr_ids(doc, protected);
            let binders: Vec<u32> = mexprs
                .into_iter()
                .filter(|e| {
                    matches!(
                        doc.exprs.get(e),
                        Some(ExprRec::Lam { .. } | ExprRec::ForallE { .. })
                    )
                })
                .collect();
            let &eid = rng.choose(&binders)?;
            let flipped = match doc.exprs.get(&eid)?.clone() {
                ExprRec::Lam {
                    name,
                    ty,
                    body,
                    binder_info,
                } => ExprRec::ForallE {
                    name,
                    ty,
                    body,
                    binder_info,
                },
                ExprRec::ForallE {
                    name,
                    ty,
                    body,
                    binder_info,
                } => ExprRec::Lam {
                    name,
                    ty,
                    body,
                    binder_info,
                },
                _ => return None,
            };
            doc.exprs.insert(eid, flipped);
            Some(format!("expr[{eid}]:flip_lam_forall"))
        }

        // 6: LetE mutation (flip nondep, or swap value <-> body).
        6 => {
            let mexprs = mutable_expr_ids(doc, protected);
            let lets: Vec<u32> = mexprs
                .into_iter()
                .filter(|e| matches!(doc.exprs.get(e), Some(ExprRec::LetE { .. })))
                .collect();
            if let Some(&eid) = rng.choose(&lets)
                && let Some(ExprRec::LetE {
                    nondep,
                    value,
                    body,
                    ..
                }) = doc.exprs.get_mut(&eid)
            {
                if rng.gen_bool(2, 3) {
                    *nondep = !*nondep;
                    return Some(format!("expr[{eid}]:let_nondep({nondep})"));
                } else {
                    std::mem::swap(value, body);
                    return Some(format!("expr[{eid}]:let_swap_val_body"));
                }
            }
            // If no LetE exists yet, wrap a declaration's value in a benign `MData` instead.
            let &di = rng.choose(&mdecls)?;
            let next_e = doc.exprs.keys().next_back().map_or(0, |k| k + 1);
            match &mut doc.decls[di] {
                DeclRec::Def { value, .. }
                | DeclRec::Thm { value, .. }
                | DeclRec::Opaque { value, .. } => {
                    let old = *value;
                    doc.exprs.insert(
                        next_e,
                        ExprRec::MData {
                            expr: old,
                            data: json!({"fuzz": 1}),
                        },
                    );
                    *value = next_e;
                    Some(format!("decl[{di}]:wrap_mdata"))
                }
                _ => None,
            }
        }

        // 7: Proj mutation (idx ±1, or change struct typeName to another inductive in the doc!).
        7 => {
            let ind_names: Vec<u32> = doc
                .decls
                .iter()
                .filter_map(|d| match d {
                    DeclRec::Inductive(ind) => Some(ind.types.iter().map(|t| t.name)),
                    _ => None,
                })
                .flatten()
                .collect();
            let mexprs = mutable_expr_ids(doc, protected);
            let projs: Vec<u32> = mexprs
                .into_iter()
                .filter(|e| matches!(doc.exprs.get(e), Some(ExprRec::Proj { .. })))
                .collect();
            if let Some(&eid) = rng.choose(&projs)
                && let Some(ExprRec::Proj { type_name, idx, .. }) = doc.exprs.get_mut(&eid)
            {
                if !ind_names.is_empty() && rng.gen_bool(1, 2) {
                    let new_tn = *rng.choose(&ind_names)?;
                    *type_name = new_tn;
                    return Some(format!("expr[{eid}]:proj_type({new_tn})"));
                } else {
                    let old = *idx;
                    *idx = if old == 0 || rng.gen_bool(1, 2) {
                        old + 1
                    } else {
                        old - 1
                    };
                    return Some(format!("expr[{eid}]:proj_idx({old}->{idx})"));
                }
            }
            // Otherwise inject a Proj around a mutable decl's value!
            let &ind_n = rng.choose(&ind_names)?;
            let &di = rng.choose(&mdecls)?;
            let next_e = doc.exprs.keys().next_back().map_or(0, |k| k + 1);
            match &mut doc.decls[di] {
                DeclRec::Def { value, .. } | DeclRec::Thm { value, .. } => {
                    let old = *value;
                    let idx = rng.gen_range(3) as u32;
                    doc.exprs.insert(
                        next_e,
                        ExprRec::Proj {
                            type_name: ind_n,
                            idx,
                            struct_expr: old,
                        },
                    );
                    *value = next_e;
                    Some(format!("decl[{di}]:inject_proj(ind={ind_n},idx={idx})"))
                }
                _ => None,
            }
        }

        // 8: App mutation (swap fn/arg or replace arg with sibling expr).
        8 => {
            let mexprs = mutable_expr_ids(doc, protected);
            let apps: Vec<u32> = mexprs
                .iter()
                .copied()
                .filter(|e| matches!(doc.exprs.get(e), Some(ExprRec::App { .. })))
                .collect();
            let &eid = rng.choose(&apps)?;
            if rng.gen_bool(1, 2) {
                if let Some(ExprRec::App { fn_, arg }) = doc.exprs.get_mut(&eid) {
                    std::mem::swap(fn_, arg);
                    return Some(format!("expr[{eid}]:app_swap_fn_arg"));
                }
            } else {
                // Only pick an earlier expr id to avoid creating cycles!
                let earlier: Vec<u32> = doc.exprs.keys().copied().filter(|&k| k < eid).collect();
                let &new_arg = rng.choose(&earlier)?;
                if let Some(ExprRec::App { arg, .. }) = doc.exprs.get_mut(&eid) {
                    *arg = new_arg;
                    return Some(format!("expr[{eid}]:app_arg({new_arg})"));
                }
            }
            None
        }

        // 9: Declaration kind & reducibility hints mutations (`def` <-> `thm` <-> `opaque`, hints flip).
        9 => {
            let &di = rng.choose(&mdecls)?;
            let old = doc.decls[di].clone();
            match old {
                DeclRec::Def {
                    name,
                    level_params,
                    ty,
                    value,
                    hints,
                    safety,
                    all,
                } => match rng.gen_range(5) {
                    0 => {
                        let new_h = match hints {
                            Hints::Opaque => Hints::Abbrev,
                            Hints::Abbrev => Hints::Regular(0),
                            Hints::Regular(_) => Hints::Opaque,
                        };
                        doc.decls[di] = DeclRec::Def {
                            name,
                            level_params,
                            ty,
                            value,
                            hints: new_h,
                            safety,
                            all,
                        };
                        Some(format!("decl[{di}]:def_hints({new_h:?})"))
                    }
                    1 => {
                        doc.decls[di] = DeclRec::Thm {
                            name,
                            level_params,
                            ty,
                            value,
                            all,
                        };
                        Some(format!("decl[{di}]:def->thm"))
                    }
                    2 => {
                        doc.decls[di] = DeclRec::Opaque {
                            name,
                            level_params,
                            ty,
                            value,
                            is_unsafe: false,
                            all,
                        };
                        Some(format!("decl[{di}]:def->opaque"))
                    }
                    3 => {
                        doc.decls[di] = DeclRec::Axiom {
                            name,
                            level_params,
                            ty,
                            is_unsafe: false,
                        };
                        Some(format!("decl[{di}]:def->axiom"))
                    }
                    _ => {
                        let ns = if rng.gen_bool(1, 2) {
                            Safety::Partial
                        } else {
                            Safety::Unsafe
                        };
                        doc.decls[di] = DeclRec::Def {
                            name,
                            level_params,
                            ty,
                            value,
                            hints,
                            safety: ns,
                            all,
                        };
                        Some(format!("decl[{di}]:def_safety({})", ns.as_str()))
                    }
                },
                DeclRec::Thm {
                    name,
                    level_params,
                    ty,
                    value,
                    all,
                } => {
                    if rng.gen_bool(1, 2) {
                        doc.decls[di] = DeclRec::Def {
                            name,
                            level_params,
                            ty,
                            value,
                            hints: Hints::Regular(1),
                            safety: Safety::Safe,
                            all,
                        };
                        Some(format!("decl[{di}]:thm->def"))
                    } else {
                        doc.decls[di] = DeclRec::Opaque {
                            name,
                            level_params,
                            ty,
                            value,
                            is_unsafe: false,
                            all,
                        };
                        Some(format!("decl[{di}]:thm->opaque"))
                    }
                }
                DeclRec::Opaque {
                    name,
                    level_params,
                    ty,
                    value,
                    all,
                    ..
                } => {
                    doc.decls[di] = DeclRec::Def {
                        name,
                        level_params,
                        ty,
                        value,
                        hints: Hints::Opaque,
                        safety: Safety::Safe,
                        all,
                    };
                    Some(format!("decl[{di}]:opaque->def"))
                }
                _ => None,
            }
        }

        // 10: Inductive / Recursor metadata & rules mutation!
        10 => {
            let ind_decls: Vec<usize> = mdecls
                .iter()
                .copied()
                .filter(|&i| matches!(doc.decls[i], DeclRec::Inductive(_)))
                .collect();
            let &di = rng.choose(&ind_decls)?;
            let DeclRec::Inductive(ind) = &mut doc.decls[di] else {
                return None;
            };
            match rng.gen_range(9) {
                0 if !ind.types.is_empty() => {
                    let ti = rng.gen_range(ind.types.len());
                    let t = &mut ind.types[ti];
                    t.num_params = if t.num_params == 0 || rng.gen_bool(1, 2) {
                        t.num_params + 1
                    } else {
                        t.num_params - 1
                    };
                    Some(format!("ind[{di}]:num_params({})", t.num_params))
                }
                1 if !ind.types.is_empty() => {
                    let ti = rng.gen_range(ind.types.len());
                    let t = &mut ind.types[ti];
                    t.num_indices = if t.num_indices == 0 || rng.gen_bool(1, 2) {
                        t.num_indices + 1
                    } else {
                        t.num_indices - 1
                    };
                    Some(format!("ind[{di}]:num_indices({})", t.num_indices))
                }
                2 if !ind.types.is_empty() => {
                    let ti = rng.gen_range(ind.types.len());
                    let t = &mut ind.types[ti];
                    t.is_rec = !t.is_rec;
                    Some(format!("ind[{di}]:is_rec({})", t.is_rec))
                }
                3 if !ind.types.is_empty() => {
                    let ti = rng.gen_range(ind.types.len());
                    let t = &mut ind.types[ti];
                    t.is_reflexive = !t.is_reflexive;
                    Some(format!("ind[{di}]:is_reflexive({})", t.is_reflexive))
                }
                4 if !ind.types.is_empty() => {
                    let ti = rng.gen_range(ind.types.len());
                    let t = &mut ind.types[ti];
                    t.num_nested = if t.num_nested == 0 { 1 } else { 0 };
                    Some(format!("ind[{di}]:num_nested({})", t.num_nested))
                }
                5 if !ind.recs.is_empty() => {
                    let ri = rng.gen_range(ind.recs.len());
                    let r = &mut ind.recs[ri];
                    r.k = !r.k;
                    Some(format!("ind[{di}]:rec_k({})", r.k))
                }
                6 if !ind.recs.is_empty() => {
                    let ri = rng.gen_range(ind.recs.len());
                    let r = &mut ind.recs[ri];
                    if !r.rules.is_empty() {
                        let rli = rng.gen_range(r.rules.len());
                        let rl = &mut r.rules[rli];
                        rl.nfields = if rl.nfields == 0 || rng.gen_bool(1, 2) {
                            rl.nfields + 1
                        } else {
                            rl.nfields - 1
                        };
                        return Some(format!("ind[{di}]:rule_nfields({})", rl.nfields));
                    }
                    None
                }
                7 if !ind.ctors.is_empty() => {
                    let ci = rng.gen_range(ind.ctors.len());
                    let c = &mut ind.ctors[ci];
                    c.num_fields = if c.num_fields == 0 || rng.gen_bool(1, 2) {
                        c.num_fields + 1
                    } else {
                        c.num_fields - 1
                    };
                    Some(format!("ind[{di}]:ctor_fields({})", c.num_fields))
                }
                _ if !ind.recs.is_empty() => {
                    let ri = rng.gen_range(ind.recs.len());
                    let r = &mut ind.recs[ri];
                    if r.rules.len() >= 2 {
                        let a = rng.gen_range(r.rules.len());
                        let b = (a + 1) % r.rules.len();
                        let tmp = r.rules[a].rhs;
                        r.rules[a].rhs = r.rules[b].rhs;
                        r.rules[b].rhs = tmp;
                        Some(format!("ind[{di}]:swap_rec_rhs({a},{b})"))
                    } else {
                        r.num_minors = r.num_minors.saturating_add(1);
                        Some(format!("ind[{di}]:rec_num_minors({})", r.num_minors))
                    }
                }
                _ => None,
            }
        }

        // 11: Strict positivity attack — inject negative occurrence `(I -> Prop) -> ...` into a ctor type!
        11 => {
            let ind_decls: Vec<usize> = mdecls
                .iter()
                .copied()
                .filter(|&i| matches!(doc.decls[i], DeclRec::Inductive(_)))
                .collect();
            let &di = rng.choose(&ind_decls)?;
            let mut b = ExportBuilder::from_doc(doc.clone());
            let DeclRec::Inductive(ind) = &b.doc.decls[di] else {
                return None;
            };
            if ind.types.is_empty() || ind.ctors.is_empty() {
                return None;
            }
            let ind_t = ind.types[0].clone();
            let cidx = rng.gen_range(ind.ctors.len());
            let old_ctor = ind.ctors[cidx].clone();
            if ind_t.num_params != 0 || ind_t.num_indices != 0 {
                return None;
            }
            // Build `(I -> Prop) -> I` or `(I -> I) -> I`.
            let us: Vec<u32> = ind_t
                .level_params
                .iter()
                .map(|&n| b.level_param(n))
                .collect();
            let ind_c = b.cnst_id(ind_t.name, us);
            let target = if rng.gen_bool(1, 2) { b.sort(0) } else { ind_c };
            let x_n = b.name("neg_x");
            let f_n = b.name("neg_f");
            let neg_arg = b.forall_e(x_n, ind_c, target, BinderInfo::Default);
            let bad_ctor_ty = b.forall_e(f_n, neg_arg, ind_c, BinderInfo::Default);
            if let DeclRec::Inductive(ind_mut) = &mut b.doc.decls[di] {
                ind_mut.ctors[cidx].ty = bad_ctor_ty;
                ind_mut.ctors[cidx].num_fields = 1;
                ind_mut.types[0].is_rec = true;
            }
            *doc = b.finish();
            Some(format!("ind[{di}]:neg_positivity(ctor={})", old_ctor.cidx))
        }

        // 12: Quotient mutation (kind flip, drop Quot, tamper levelParams/type).
        12 => {
            let quot_decls: Vec<usize> = mdecls
                .iter()
                .copied()
                .filter(|&i| matches!(doc.decls[i], DeclRec::Quot { .. }))
                .collect();
            let &di = rng.choose(&quot_decls)?;
            match rng.gen_range(3) {
                0 => {
                    if let DeclRec::Quot { kind, .. } = &mut doc.decls[di] {
                        let kinds = [
                            QuotKind::Type,
                            QuotKind::Ctor,
                            QuotKind::Lift,
                            QuotKind::Ind,
                        ];
                        *kind = *rng.choose(&kinds)?;
                        return Some(format!("quot[{di}]:kind({})", kind.as_str()));
                    }
                    None
                }
                1 => {
                    if let DeclRec::Quot { level_params, .. } = &mut doc.decls[di] {
                        if level_params.len() >= 2 {
                            level_params.swap(0, 1);
                            return Some(format!("quot[{di}]:swap_level_params"));
                        } else if !level_params.is_empty() {
                            level_params.pop();
                            return Some(format!("quot[{di}]:drop_level_param"));
                        }
                    }
                    None
                }
                _ => {
                    doc.decls.remove(di);
                    Some(format!("quot[{di}]:remove"))
                }
            }
        }

        // 13: Declaration levelParams tampering.
        13 => {
            let &di = rng.choose(&mdecls)?;
            let lp = match &mut doc.decls[di] {
                DeclRec::Axiom { level_params, .. }
                | DeclRec::Def { level_params, .. }
                | DeclRec::Thm { level_params, .. }
                | DeclRec::Opaque { level_params, .. }
                | DeclRec::Quot { level_params, .. } => level_params,
                DeclRec::Inductive(ind) => &mut ind.types.first_mut()?.level_params,
            };
            if lp.len() >= 2 && rng.gen_bool(1, 2) {
                lp.swap(0, 1);
                Some(format!("decl[{di}]:swap_lparams"))
            } else if !lp.is_empty() && rng.gen_bool(1, 2) {
                lp.pop();
                Some(format!("decl[{di}]:drop_lparam"))
            } else if let Some(&first) = lp.first() {
                lp.push(first);
                Some(format!("decl[{di}]:dup_lparam"))
            } else {
                let extra = *doc.names.keys().next()?;
                lp.push(extra);
                Some(format!("decl[{di}]:add_lparam({extra})"))
            }
        }

        // 14: Forge False / swap type or value between two mutable decls!
        14 => {
            let &di = rng.choose(&mdecls)?;
            if rng.gen_bool(1, 2) {
                // Replace a theorem/def type with `∀ P : Prop, P` (False) while keeping its proof!
                let mut b = ExportBuilder::from_doc(doc.clone());
                let prop = b.sort(0);
                let bv0 = b.bvar(0);
                let p_n = b.name("FalseP");
                let false_ty = b.forall_e(p_n, prop, bv0, BinderInfo::Default);
                match &mut b.doc.decls[di] {
                    DeclRec::Thm { ty, .. } | DeclRec::Def { ty, .. } => {
                        *ty = false_ty;
                        *doc = b.finish();
                        Some(format!("decl[{di}]:forge_false_type"))
                    }
                    _ => None,
                }
            } else {
                // Swap value of `di` with another mutable decl's value (or const).
                let &dj = rng.choose(&mdecls)?;
                if di == dj {
                    return None;
                }
                let src_val = match &doc.decls[dj] {
                    DeclRec::Def { value, .. }
                    | DeclRec::Thm { value, .. }
                    | DeclRec::Opaque { value, .. } => *value,
                    _ => return None,
                };
                match &mut doc.decls[di] {
                    DeclRec::Def { value, .. }
                    | DeclRec::Thm { value, .. }
                    | DeclRec::Opaque { value, .. } => {
                        *value = src_val;
                        Some(format!("decl[{di}]:steal_value_from({dj})"))
                    }
                    _ => None,
                }
            }
        }

        // 15: Nat literal perturbation.
        15 => {
            let mexprs = mutable_expr_ids(doc, protected);
            let nats: Vec<u32> = mexprs
                .into_iter()
                .filter(|e| matches!(doc.exprs.get(e), Some(ExprRec::NatVal(_))))
                .collect();
            let &eid = rng.choose(&nats)?;
            let repl = match rng.gen_range(6) {
                0 => "0".to_string(),
                1 => "1".to_string(),
                2 => "18446744073709551615".to_string(),
                3 => "18446744073709551616".to_string(),
                4 => "36893488147419103233".to_string(),
                _ => rng.gen_range_u64(0, 1000).to_string(),
            };
            doc.exprs.insert(eid, ExprRec::NatVal(repl.clone()));
            Some(format!("expr[{eid}]:nat_lit({repl})"))
        }

        // 16: Semantics-preserving eta/zeta wrapper (catches completeness bugs / optimizer divergence!).
        16 => {
            let &di = rng.choose(&mdecls)?;
            let mut b = ExportBuilder::from_doc(doc.clone());
            match b.doc.decls[di].clone() {
                DeclRec::Def { ty, value, .. } | DeclRec::Thm { ty, value, .. } => {
                    let x_n = b.name("z_wrap");
                    let bv0 = b.bvar(0);
                    let wrapped = if rng.gen_bool(1, 2) {
                        // `let z_wrap : ty := value in z_wrap`
                        b.let_e(x_n, ty, value, bv0, rng.gen_bool(1, 2))
                    } else {
                        // `(fun z_wrap : ty => z_wrap) value`
                        let id_lam = b.lam(x_n, ty, bv0, BinderInfo::Default);
                        b.app(id_lam, value)
                    };
                    match &mut b.doc.decls[di] {
                        DeclRec::Def { value: v, .. } | DeclRec::Thm { value: v, .. } => {
                            *v = wrapped;
                        }
                        _ => unreachable!(),
                    }
                    *doc = b.finish();
                    Some(format!("decl[{di}]:wrap_let_or_beta"))
                }
                _ => None,
            }
        }

        // 17: Prefix truncation or deleting a non-protected declaration.
        _ => {
            let &di = rng.choose(&mdecls)?;
            if rng.gen_bool(1, 2) && di + 1 < doc.decls.len() {
                doc.decls.truncate(di + 1);
                Some(format!("doc:truncate_after({di})"))
            } else {
                doc.decls.remove(di);
                Some(format!("decl[{di}]:delete"))
            }
        }
    }
}
