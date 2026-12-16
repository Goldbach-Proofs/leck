//! Layer 1: Targeted well-typed generator exercising `compute.rs`, `gc.rs`, `digits.rs`,
//! `bits.rs`, `List`/`ite` shortcuts, `Check::separated`, 8-binder `jump` + `capture_mask`,
//! and open/closed arithmetic conversion.
use crate::ndjson::{
    BinderInfo, CtorDecl, DeclRec, ExportBuilder, ExportDoc, Hints, InductType, InductiveDecl,
    RecDecl, RecRule,
};
use crate::rng::Rng;
use std::collections::HashMap;

/// Built-in minimal Lean 4.36.0 prelude fixture (exact pinned `Nat`, `Eq`, `PUnit`, `PProd`, `Nat.add`).
const EMBEDDED_OPEN_ARITH: &str =
    include_str!("../../../kernel/src/input/fixtures/open-arithmetic.ndjson");

/// Standard Lean 4.36.0 prelude constants recognized for Layer 1 generation.
pub const FULL_PRELUDE_ROOTS: &[&str] = &[
    "Eq",
    "Bool",
    "Nat",
    "PUnit",
    "PProd",
    "Prod",
    "List",
    "Option",
    "Decidable",
    "ite",
    "dite",
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.pow",
    "Nat.div",
    "Nat.mod",
    "Nat.gcd",
    "Nat.beq",
    "Nat.ble",
    "Nat.land",
    "Nat.lor",
    "Nat.xor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
    "Nat.log2",
    "List.length",
    "List.get",
    "List.get?Internal",
    "List.getLast?",
    "String",
];

#[derive(Debug, Clone)]
pub struct PreludeCapabilities {
    pub doc: ExportDoc,
    pub names: HashMap<String, u32>,
    pub has_list: bool,
    pub has_list_length: bool,
    pub has_list_get_internal: bool,
    pub has_list_get_last: bool,
    pub has_ite: bool,
    pub has_pprod: bool,
}

impl PreludeCapabilities {
    pub fn from_doc(doc: ExportDoc) -> Result<Self, String> {
        let names = doc.name_index();
        for req in ["Nat", "Nat.zero", "Nat.succ", "Nat.rec", "Eq", "Eq.refl"] {
            if !names.contains_key(req) {
                return Err(format!("prelude missing required constant `{req}`"));
            }
        }
        let has = |s: &str| names.contains_key(s);
        Ok(Self {
            has_list: has("List") && has("List.nil") && has("List.cons"),
            has_list_length: has("List.length"),
            has_list_get_internal: has("List.get?Internal") && has("Option"),
            has_list_get_last: has("List.getLast?") && has("Option"),
            has_ite: has("ite")
                && has("Decidable")
                && has("Decidable.isTrue")
                && has("Decidable.isFalse"),
            has_pprod: has("PProd") && has("PProd.mk"),
            doc,
            names,
        })
    }

    /// Build the default self-contained prelude from the repository's Lean 4.36.0 fixture.
    pub fn default_embedded() -> Result<Self, String> {
        let mut doc = ExportDoc::from_ndjson(EMBEDDED_OPEN_ARITH)?;
        // Drop the trailing fixture theorem `s` so we keep only the clean prelude declarations.
        if let Some(last) = doc.decls.last()
            && doc.name_string(last.primary_name()) == "s"
        {
            doc.decls.pop();
        }
        doc = doc.compact();
        Self::from_doc(doc)
    }
}

#[derive(Debug, Clone)]
pub struct GeneratedCase {
    pub family: &'static str,
    #[cfg_attr(not(test), allow(dead_code))]
    pub expect_accept: bool,
    pub summary: String,
    pub doc: ExportDoc,
}

/// Generate one Layer 1 testcase targeting `compute.rs`, `gc.rs`, `sharing.rs`, `answers.rs`,
/// `indexed.rs`, `digits.rs`, `bits.rs`, `capture.rs`, shortcuts, `Check::separated`, and open
/// recursors/casts/projections.
pub fn generate_case(prelude: &PreludeCapabilities, rng: &mut Rng, case_id: u64) -> GeneratedCase {
    let family_pick = rng.gen_range(14);
    match family_pick {
        0 => gen_deep_binders_and_closures(prelude, rng, case_id),
        1 => gen_nat_rec_pair_gc_churn(prelude, rng, case_id),
        2 => gen_big_arithmetic_and_bits(prelude, rng, case_id),
        3 => gen_list_and_ite_shortcuts(prelude, rng, case_id),
        4 => gen_separated_data_and_prop(prelude, rng, case_id),
        5 => gen_let_shadowing_and_hints(prelude, rng, case_id),
        6 => gen_open_arithmetic_and_partial(prelude, rng, case_id),
        7 => gen_shared_closure_multi_callers(prelude, rng, case_id),
        8 => gen_deep_binder_capture_high(prelude, rng, case_id),
        9 => gen_limb_identities_and_open_recursor(prelude, rng, case_id),
        10 => gen_indexed_calls_across_gc(prelude, rng, case_id),
        11 => gen_sharing_multi_arity_and_nested_index(prelude, rng, case_id),
        12 => gen_log2_mod_pow2_shifted_mul_and_answers(prelude, rng, case_id),
        _ => gen_cast_ctor_and_open_unused_local(prelude, rng, case_id),
    }
}

/// Helper to build `Eq.{1} ty lhs rhs` and `Eq.refl.{1} ty lhs`.
fn mk_eq_and_refl(b: &mut ExportBuilder, level: u32, ty: u32, lhs: u32, rhs: u32) -> (u32, u32) {
    let eq_c = b.cnst("Eq", vec![level]);
    let eq_ty = b.app_many(eq_c, &[ty, lhs, rhs]);
    let refl_c = b.cnst("Eq.refl", vec![level]);
    let refl_val = b.app_many(refl_c, &[ty, lhs]);
    (eq_ty, refl_val)
}

fn nat_expr(b: &mut ExportBuilder) -> u32 {
    b.cnst("Nat", vec![])
}

fn nat_add_expr(b: &mut ExportBuilder, x: u32, y: u32) -> u32 {
    let f = b.cnst("Nat.add", vec![]);
    b.app_many(f, &[x, y])
}

fn nat_succ_expr(b: &mut ExportBuilder, x: u32) -> u32 {
    let f = b.cnst("Nat.succ", vec![]);
    b.app(f, x)
}

fn random_small_nat(rng: &mut Rng) -> u64 {
    match rng.gen_range(6) {
        0 => 0,
        1 => 1,
        2 => 2,
        3 => rng.gen_range_u64(3, 17),
        4 => rng.gen_range_u64(17, 128),
        _ => rng.gen_range_u64(128, 4096),
    }
}

fn random_interesting_nat_str(rng: &mut Rng, allow_huge: bool) -> (String, Option<u64>) {
    match rng.gen_range(if allow_huge { 12 } else { 7 }) {
        0 => ("0".into(), Some(0)),
        1 => ("1".into(), Some(1)),
        2 => ("2".into(), Some(2)),
        3 => ("63".into(), Some(63)),
        4 => ("64".into(), Some(64)),
        5 => ("65".into(), Some(65)),
        6 => {
            let v = rng.gen_range_u64(3, 257);
            (v.to_string(), Some(v))
        }
        7 => ("4294967295".into(), Some(u32::MAX as u64)),
        8 => ("4294967296".into(), Some(1u64 << 32)),
        9 => ("18446744073709551615".into(), Some(u64::MAX)),
        10 => ("18446744073709551616".into(), None), // 2^64
        _ => (
            // 2^65 + random small offset (lean-0017 neighborhood)
            format!("3689348814741910323{}", rng.gen_range(10)),
            None,
        ),
    }
}

/// Build a closed Nat expression whose value is known (`u64`) when using only `add` + literals,
/// so we can construct exact true and off-by-one false goals without duplicating identical syntax.
fn build_eval_nat_tree(
    b: &mut ExportBuilder,
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    depth: usize,
) -> (u32, u64) {
    if depth == 0 || rng.gen_bool(1, 4) {
        let v = random_small_nat(rng);
        let expr = if v <= 4 && rng.gen_bool(1, 3) {
            let mut cur = b.cnst("Nat.zero", vec![]);
            for _ in 0..v {
                cur = nat_succ_expr(b, cur);
            }
            cur
        } else {
            b.nat_lit(v.to_string())
        };
        return (expr, v);
    }
    let (e1, v1) = build_eval_nat_tree(b, prelude, rng, depth - 1);
    let (e2, v2) = build_eval_nat_tree(b, prelude, rng, depth - 1);
    let has_sub = prelude.names.contains_key("Nat.sub");
    let has_mul = prelude.names.contains_key("Nat.mul");
    let has_div = prelude.names.contains_key("Nat.div");
    let has_mod = prelude.names.contains_key("Nat.mod");
    let has_xor = prelude.names.contains_key("Nat.xor");
    let has_land = prelude.names.contains_key("Nat.land");
    let has_lor = prelude.names.contains_key("Nat.lor");
    let has_shl = prelude.names.contains_key("Nat.shiftLeft");
    let has_shr = prelude.names.contains_key("Nat.shiftRight");

    let choice = rng.gen_range(10);
    match choice {
        0 | 1 => {
            if let Some(sum) = v1.checked_add(v2) {
                return (nat_add_expr(b, e1, e2), sum);
            }
        }
        2 if has_sub => {
            let f = b.cnst("Nat.sub", vec![]);
            return (b.app_many(f, &[e1, e2]), v1.saturating_sub(v2));
        }
        3 if has_mul && v1 < 10_000 && v2 < 10_000 => {
            let f = b.cnst("Nat.mul", vec![]);
            return (b.app_many(f, &[e1, e2]), v1 * v2);
        }
        4 if has_div => {
            let f = b.cnst("Nat.div", vec![]);
            let res = v1.checked_div(v2).unwrap_or(0);
            return (b.app_many(f, &[e1, e2]), res);
        }
        5 if has_mod => {
            let f = b.cnst("Nat.mod", vec![]);
            let res = v1.checked_rem(v2).unwrap_or(v1);
            return (b.app_many(f, &[e1, e2]), res);
        }
        6 if has_xor => {
            let f = b.cnst("Nat.xor", vec![]);
            return (b.app_many(f, &[e1, e2]), v1 ^ v2);
        }
        7 if has_land => {
            let f = b.cnst("Nat.land", vec![]);
            return (b.app_many(f, &[e1, e2]), v1 & v2);
        }
        8 if has_lor => {
            let f = b.cnst("Nat.lor", vec![]);
            return (b.app_many(f, &[e1, e2]), v1 | v2);
        }
        9 if has_shl && has_shr => {
            let s = rng.gen_range_u64(0, 12);
            let s_e = b.nat_lit(s.to_string());
            if rng.gen_bool(1, 2) && v1 < (1u64 << 48) {
                let f = b.cnst("Nat.shiftLeft", vec![]);
                return (b.app_many(f, &[e1, s_e]), v1 << s);
            } else {
                let f = b.cnst("Nat.shiftRight", vec![]);
                return (b.app_many(f, &[e1, s_e]), v1 >> s);
            }
        }
        _ => {}
    }
    let val = v1.saturating_add(v2);
    if v1.checked_add(v2).is_some() {
        (nat_add_expr(b, e1, e2), val)
    } else {
        let e = b.nat_lit("1");
        (nat_add_expr(b, e1, e), v1.saturating_add(1))
    }
}

/// Family 0: >8-binder lambdas, partial application, sparse `capture_mask`, `RUN=8` batching.
fn gen_deep_binders_and_closures(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);
    let arity = rng.gen_range(9) + 9; // 9..=17 binders (exceeds 8-binder jump & RUN=8)

    // Pick concrete Nat arguments and subset of binders that are actually read in the body.
    let mut arg_exprs = Vec::with_capacity(arity);
    let mut arg_vals = Vec::with_capacity(arity);
    for _ in 0..arity {
        let (e, v) = build_eval_nat_tree(&mut b, prelude, rng, 2);
        arg_exprs.push(e);
        arg_vals.push(v);
    }

    // Build body reading a sparse subset of binders (including outermost & innermost).
    let mut body = b.nat_lit("0");
    let mut expected: u64 = 0;
    let mut used_any = false;
    for (idx, &val) in arg_vals.iter().enumerate() {
        let force = idx == 0 || idx == arity - 1 || idx == 8;
        if force || rng.gen_bool(1, 2) {
            used_any = true;
            // de Bruijn index for parameter `idx` (0-indexed from outermost) is `arity - 1 - idx`.
            let bv = b.bvar((arity - 1 - idx) as u32);
            body = nat_add_expr(&mut b, body, bv);
            expected = expected.wrapping_add(val);
        }
    }
    if !used_any {
        let bv = b.bvar(0);
        body = nat_add_expr(&mut b, body, bv);
        expected = arg_vals[arity - 1];
    }

    // Optionally wrap the body in a `let` that shadows binders and captures outer slots.
    if rng.gen_bool(2, 3) {
        let bonus = rng.gen_range_u64(1, 20);
        let bonus_e = b.nat_lit(bonus.to_string());
        // Shift: inside `let z := body + bonus in z + bvar(arity)` (outermost param shifted by +1).
        let outer_shifted = b.bvar(arity as u32);
        let z = b.bvar(0);
        let let_val = nat_add_expr(&mut b, body, bonus_e);
        let let_body = nat_add_expr(&mut b, z, outer_shifted);
        let lname = b.name("z");
        let nondep = rng.gen_bool(1, 2);
        body = b.let_e(lname, nat, let_val, let_body, nondep);
        expected = expected.wrapping_add(bonus).wrapping_add(arg_vals[0]);
    }

    // Wrap in `arity` lambdas (defining a top-level `def` + applying partially in two stages).
    let mut lam_expr = body;
    let mut fn_ty = nat;
    for i in (0..arity).rev() {
        let bname = b.name(&format!("x{i}"));
        let bi = BinderInfo::Default;
        lam_expr = b.lam(bname, nat, lam_expr, bi);
        fn_ty = b.forall_e(bname, nat, fn_ty, bi);
    }

    let fn_name = b.name(&format!("Fuzz.deepLam_{case_id}"));
    let hint = match rng.gen_range(3) {
        0 => Hints::Abbrev,
        1 => Hints::Regular(1),
        _ => Hints::Regular(5),
    };
    b.add_def(fn_name, vec![], fn_ty, lam_expr, hint);

    // Split application into a partial-application `def` (captures partial closure) + final call.
    let split = rng.gen_range(arity - 2) + 1;
    let mut partial_ty = nat;
    for i in (split..arity).rev() {
        let bname = b.name(&format!("p{i}"));
        partial_ty = b.forall_e(bname, nat, partial_ty, BinderInfo::Default);
    }
    let fn_ref = b.cnst_id(fn_name, vec![]);
    let partial_val = b.app_many(fn_ref, &arg_exprs[..split]);
    let partial_name = b.name(&format!("Fuzz.partial_{case_id}"));
    b.add_def(
        partial_name,
        vec![],
        partial_ty,
        partial_val,
        Hints::Regular(2),
    );

    let partial_ref = b.cnst_id(partial_name, vec![]);
    let lhs = b.app_many(partial_ref, &arg_exprs[split..]);

    let expect_accept = rng.gen_bool(3, 4);
    let rhs_val = if expect_accept {
        expected
    } else {
        expected.wrapping_add(1)
    };
    let rhs = b.nat_lit(rhs_val.to_string());
    let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
    let thm_name = b.name(&format!("Fuzz.thm_{case_id}"));
    b.add_thm(thm_name, vec![], eq_ty, refl_val);

    GeneratedCase {
        family: "deep_binders_closures",
        expect_accept,
        summary: format!("arity={arity}, split={split}, expect_accept={expect_accept}"),
        doc: b.finish(),
    }
}

/// Family 1: `Nat.rec` + `PProd Nat Nat` + `Proj` heap churn (hammers `gc.rs` copying GC,
/// `Cell::Proj` collapse, `captured` roots, `calls` cache, and `frames`).
fn gen_nat_rec_pair_gc_churn(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);

    // Build `PProd.{1, 1} Nat Nat` (available in both embedded and full prelude).
    let (pair_ty, pair_mk, pair_ind_name) = if prelude.has_pprod {
        let pp = b.cnst("PProd", vec![l1, l1]);
        let ty = b.app_many(pp, &[nat, nat]);
        let mk = b.cnst("PProd.mk", vec![l1, l1]);
        let mk_nat = b.app_many(mk, &[nat, nat]);
        let ind_n = b.name("PProd");
        (ty, mk_nat, ind_n)
    } else {
        // Fallback: define our own 2-field NatPair inductive.
        let ind_n = b.name(&format!("FuzzPair_{case_id}"));
        let mk_n = b.name(&format!("FuzzPair_{case_id}.mk"));
        let rec_n = b.name(&format!("FuzzPair_{case_id}.rec"));
        let s1 = b.sort(l1);
        let ind_c = b.cnst_id(ind_n, vec![]);
        let a_n = b.name("a");
        let b_n = b.name("b");
        let mk_ty_1 = b.forall_e(b_n, nat, ind_c, BinderInfo::Default);
        let mk_ty = b.forall_e(a_n, nat, mk_ty_1, BinderInfo::Default);
        let u_n = b.name("u");
        let u_l = b.level_param(u_n);
        let su = b.sort(u_l);
        let m_n = b.name("motive");
        let t_n = b.name("t");
        let m_ty = b.forall_e(t_n, ind_c, su, BinderInfo::Default);
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let mk_c = b.cnst_id(mk_n, vec![]);
        let mk_ab = b.app_many(mk_c, &[bv1, bv0]);
        let m_mk = b.app(bv2, mk_ab);
        let minor1 = b.forall_e(b_n, nat, m_mk, BinderInfo::Default);
        let minor_ty = b.forall_e(a_n, nat, minor1, BinderInfo::Default);
        let m_t = b.app(bv2, bv0);
        let rec_t = b.forall_e(t_n, ind_c, m_t, BinderInfo::Default);
        let rec_m = b.forall_e(mk_n, minor_ty, rec_t, BinderInfo::Default);
        let rec_ty = b.forall_e(m_n, m_ty, rec_m, BinderInfo::Implicit);
        // rhs: fun motive mk a b => mk a b
        let bv3 = b.bvar(3);
        let rhs_app = b.app_many(bv2, &[bv1, bv0]);
        let rhs3 = b.lam(b_n, nat, rhs_app, BinderInfo::Default);
        let rhs2 = b.lam(a_n, nat, rhs3, BinderInfo::Default);
        let rhs1 = b.lam(mk_n, minor_ty, rhs2, BinderInfo::Default);
        let rhs0 = b.lam(m_n, m_ty, rhs1, BinderInfo::Implicit);
        let _ = bv3;
        b.doc.decls.push(DeclRec::Inductive(InductiveDecl {
            types: vec![InductType {
                name: ind_n,
                level_params: vec![],
                ty: s1,
                num_params: 0,
                num_indices: 0,
                all: vec![ind_n],
                ctors: vec![mk_n],
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            ctors: vec![CtorDecl {
                name: mk_n,
                level_params: vec![],
                ty: mk_ty,
                induct: ind_n,
                cidx: 0,
                num_params: 0,
                num_fields: 2,
                is_unsafe: false,
            }],
            recs: vec![RecDecl {
                name: rec_n,
                level_params: vec![u_n],
                ty: rec_ty,
                all: vec![ind_n],
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: vec![RecRule {
                    ctor: mk_n,
                    nfields: 2,
                    rhs: rhs0,
                }],
                k: false,
                is_unsafe: false,
            }],
        }));
        (ind_c, mk_c, ind_n)
    };

    // Define `step (k : Nat) (ih : Pair) : Pair := (ih.2, ih.1 + ih.2 + c)`
    // or `(ih.1 + c1, ih.2 + ih.1 + c2)` via `Nat.rec`.
    let a0 = rng.gen_range_u64(0, 5);
    let b0 = rng.gen_range_u64(1, 5);
    let c0 = rng.gen_range_u64(0, 4);
    let linear_mode = rng.gen_bool(1, 2);
    // Keep unshared `compute=off` reduction fast while still triggering frequent low-threshold GCs.
    let steps = if linear_mode {
        rng.gen_range(5) + 4 // 4..=8
    } else {
        rng.gen_range(6) + 4 // 4..=9
    };

    // Compute exact expected pair in Rust.
    let mut ea = a0;
    let mut eb = b0;
    for k in 0..steps as u64 {
        if linear_mode {
            let na = eb;
            let nb = ea + eb + c0;
            ea = na;
            eb = nb;
        } else {
            let na = ea + k + c0;
            let nb = eb + ea + 1;
            ea = na;
            eb = nb;
        }
    }

    let a0_e = b.nat_lit(a0.to_string());
    let b0_e = b.nat_lit(b0.to_string());
    let c0_e = b.nat_lit(c0.to_string());
    let init_pair = b.app_many(pair_mk, &[a0_e, b0_e]);

    let n_name = b.name("n");
    let ih_name = b.name("ih");
    let k_name = b.name("k");
    let motive = b.lam(n_name, nat, pair_ty, BinderInfo::Default);

    // Inside step: bvar(1) = k : Nat, bvar(0) = ih : Pair
    let bv_ih = b.bvar(0);
    let bv_k = b.bvar(1);
    let p0 = b.proj(pair_ind_name, 0, bv_ih);
    let p1 = b.proj(pair_ind_name, 1, bv_ih);
    let next_pair = if linear_mode {
        let s1 = nat_add_expr(&mut b, p0, p1);
        let s2 = nat_add_expr(&mut b, s1, c0_e);
        b.app_many(pair_mk, &[p1, s2])
    } else {
        let s1 = nat_add_expr(&mut b, p0, bv_k);
        let na = nat_add_expr(&mut b, s1, c0_e);
        let one = b.nat_lit("1");
        let t1 = nat_add_expr(&mut b, p1, p0);
        let nb = nat_add_expr(&mut b, t1, one);
        b.app_many(pair_mk, &[na, nb])
    };
    let step_inner = b.lam(ih_name, pair_ty, next_pair, BinderInfo::Default);
    let step_lam = b.lam(k_name, nat, step_inner, BinderInfo::Default);

    let nat_rec = b.cnst("Nat.rec", vec![l1]);
    let steps_e = b.nat_lit(steps.to_string());
    let rec_app = b.app_many(nat_rec, &[motive, init_pair, step_lam, steps_e]);

    let run_name = b.name(&format!("Fuzz.pairLoop_{case_id}"));
    b.add_def(run_name, vec![], pair_ty, rec_app, Hints::Regular(1));

    let run_ref = b.cnst_id(run_name, vec![]);
    let pick_field = if rng.gen_bool(1, 2) { 0u32 } else { 1u32 };
    let lhs = b.proj(pair_ind_name, pick_field, run_ref);
    let true_val = if pick_field == 0 { ea } else { eb };

    let expect_accept = rng.gen_bool(3, 4);
    let rhs_val = if expect_accept {
        true_val
    } else {
        true_val.wrapping_add(1)
    };
    let rhs = b.nat_lit(rhs_val.to_string());
    let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
    let thm_name = b.name(&format!("Fuzz.pairThm_{case_id}"));
    b.add_thm(thm_name, vec![], eq_ty, refl_val);

    GeneratedCase {
        family: "nat_rec_pair_gc_churn",
        expect_accept,
        summary: format!(
            "steps={steps}, linear={linear_mode}, field={pick_field}, expect_accept={expect_accept}"
        ),
        doc: b.finish(),
    }
}

/// Family 2: All available `Nat` primitives, `>2048`-bit lazy `bits.rs` (`Power`/`Ones`/`Inverted`/`Shifted`),
/// and `digits.rs` algebraic identities (e.g. `(a + b) - b = a`, `(x << k) >> k = x`, `x ^ y ^ y = x`,
/// `(2^k - 1) & m = m`, `div * b + mod = a`, plus false off-by-one equations).
fn gen_big_arithmetic_and_bits(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);
    let has = |s: &str| prelude.names.contains_key(s);
    let expect_accept = rng.gen_bool(3, 4);

    let (lhs, rhs, desc) = if has("Nat.shiftLeft")
        && has("Nat.shiftRight")
        && has("Nat.sub")
        && has("Nat.land")
        && has("Nat.lor")
        && has("Nat.xor")
        && has("Nat.div")
        && has("Nat.mod")
        && has("Nat.mul")
        && has("Nat.pow")
        && has("Nat.gcd")
    {
        match rng.gen_range(6) {
            0 => {
                // Large Power / Ones / Inverted / Shifted: `((1 << k) - 1) & ((1 << k) - 1 ^ m) ^ m == (1 << k) - 1`
                let k = match rng.gen_range(5) {
                    0 => 64u32,
                    1 => 65,
                    2 => 128,
                    3 => 2048,
                    _ => 2053 + rng.gen_range(64) as u32,
                };
                let (m_str, _) = random_interesting_nat_str(rng, true);
                let one = b.nat_lit("1");
                let ke = b.nat_lit(k.to_string());
                let shl = b.cnst("Nat.shiftLeft", vec![]);
                let sub = b.cnst("Nat.sub", vec![]);
                let land = b.cnst("Nat.land", vec![]);
                let xor = b.cnst("Nat.xor", vec![]);
                let pow2 = b.app_many(shl, &[one, ke]);
                let ones = b.app_many(sub, &[pow2, one]);
                let m = b.nat_lit(m_str);
                let masked = b.app_many(land, &[ones, m]);
                let inv = b.app_many(xor, &[ones, masked]);
                let lhs = b.app_many(xor, &[inv, masked]);
                let rhs = if expect_accept {
                    ones
                } else {
                    b.app_many(sub, &[ones, one])
                };
                (lhs, rhs, format!("bits_ones_xor k={k}"))
            }
            1 => {
                // `(x << k) >> k == x` across 64/128/2048-bit boundaries
                let k = match rng.gen_range(4) {
                    0 => 63u32,
                    1 => 64,
                    2 => 129,
                    _ => 2050 + rng.gen_range(128) as u32,
                };
                let (x_str, _) = random_interesting_nat_str(rng, true);
                let x = b.nat_lit(x_str);
                let ke = b.nat_lit(k.to_string());
                let shl = b.cnst("Nat.shiftLeft", vec![]);
                let shr = b.cnst("Nat.shiftRight", vec![]);
                let shifted = b.app_many(shl, &[x, ke]);
                let lhs = b.app_many(shr, &[shifted, ke]);
                let rhs = if expect_accept {
                    x
                } else {
                    nat_succ_expr(&mut b, x)
                };
                (lhs, rhs, format!("shl_shr_roundtrip k={k}"))
            }
            2 => {
                // Euclidean division identity on big ints: `(a / d) * d + (a % d) == a`
                let shift_a = match rng.gen_range(4) {
                    0 => 65u32,
                    1 => 130,
                    2 => 260,
                    _ => 2060,
                };
                let shift_d = rng.gen_range(shift_a as usize / 2 + 1) as u32;
                let one = b.nat_lit("1");
                let shl = b.cnst("Nat.shiftLeft", vec![]);
                let sa = b.nat_lit(shift_a.to_string());
                let sd = b.nat_lit(shift_d.to_string());
                let off_a = b.nat_lit(rng.gen_range_u64(1, 999).to_string());
                let off_d = b.nat_lit(rng.gen_range_u64(1, 999).to_string());
                let a_base = b.app_many(shl, &[one, sa]);
                let a = nat_add_expr(&mut b, a_base, off_a);
                let d_base = b.app_many(shl, &[one, sd]);
                let d = nat_add_expr(&mut b, d_base, off_d);
                let div = b.cnst("Nat.div", vec![]);
                let rmod = b.cnst("Nat.mod", vec![]);
                let mul = b.cnst("Nat.mul", vec![]);
                let q = b.app_many(div, &[a, d]);
                let rem = b.app_many(rmod, &[a, d]);
                let qd = b.app_many(mul, &[q, d]);
                let lhs = nat_add_expr(&mut b, qd, rem);
                let rhs = if expect_accept {
                    a
                } else {
                    nat_succ_expr(&mut b, a)
                };
                (
                    lhs,
                    rhs,
                    format!("euclid_big shift_a={shift_a} shift_d={shift_d}"),
                )
            }
            3 => {
                // `Nat.pow` vs `Nat.shiftLeft`: `2^k == 1 << k` and `(a*b)^2 == a^2 * b^2`
                let k = match rng.gen_range(4) {
                    0 => 0u32,
                    1 => 64,
                    2 => 129,
                    _ => 513,
                };
                let one = b.nat_lit("1");
                let two = b.nat_lit("2");
                let ke = b.nat_lit(k.to_string());
                let pow = b.cnst("Nat.pow", vec![]);
                let shl = b.cnst("Nat.shiftLeft", vec![]);
                let lhs = b.app_many(pow, &[two, ke]);
                let base_rhs = b.app_many(shl, &[one, ke]);
                let rhs = if expect_accept {
                    base_rhs
                } else {
                    nat_succ_expr(&mut b, base_rhs)
                };
                (lhs, rhs, format!("pow_eq_shl k={k}"))
            }
            4 => {
                // `Nat.gcd` symmetry & distributivity: `gcd (k*a) (k*b) == k * gcd a b`
                let (k_str, _) = random_interesting_nat_str(rng, true);
                let (a_str, _) = random_interesting_nat_str(rng, false);
                let (b_str, _) = random_interesting_nat_str(rng, false);
                let k = b.nat_lit(k_str);
                let a = b.nat_lit(a_str);
                let bv = b.nat_lit(b_str);
                let mul = b.cnst("Nat.mul", vec![]);
                let gcd = b.cnst("Nat.gcd", vec![]);
                let ka = b.app_many(mul, &[k, a]);
                let kb = b.app_many(mul, &[k, bv]);
                let lhs = b.app_many(gcd, &[ka, kb]);
                let gab = b.app_many(gcd, &[a, bv]);
                let kgab = b.app_many(mul, &[k, gab]);
                let rhs = if expect_accept {
                    kgab
                } else {
                    nat_succ_expr(&mut b, kgab)
                };
                (lhs, rhs, "gcd_mul_distrib".into())
            }
            _ => {
                // De Morgan / bitwise identity on big integers: `(a | b) ^ (a & b) == a ^ b`
                let sh = 64 + rng.gen_range(2050) as u32;
                let sh_e = b.nat_lit(sh.to_string());
                let (a0, _) = random_interesting_nat_str(rng, true);
                let (b0, _) = random_interesting_nat_str(rng, true);
                let a0e = b.nat_lit(a0);
                let b0e = b.nat_lit(b0);
                let shl = b.cnst("Nat.shiftLeft", vec![]);
                let lor = b.cnst("Nat.lor", vec![]);
                let land = b.cnst("Nat.land", vec![]);
                let xor = b.cnst("Nat.xor", vec![]);
                let a_sh = b.app_many(shl, &[a0e, sh_e]);
                let a = nat_add_expr(&mut b, a_sh, b0e);
                let b_sh = b.app_many(shl, &[b0e, sh_e]);
                let bv = nat_add_expr(&mut b, b_sh, a0e);
                let or_ab = b.app_many(lor, &[a, bv]);
                let and_ab = b.app_many(land, &[a, bv]);
                let lhs = b.app_many(xor, &[or_ab, and_ab]);
                let xor_ab = b.app_many(xor, &[a, bv]);
                let rhs = if expect_accept {
                    xor_ab
                } else {
                    nat_succ_expr(&mut b, xor_ab)
                };
                (lhs, rhs, format!("bitwise_xor_decomp sh={sh}"))
            }
        }
    } else {
        // Fallback for minimal prelude (only `Nat.add` + literals): big literal addition commutativity/associativity.
        let (a_s, _) = random_interesting_nat_str(rng, true);
        let (b_s, _) = random_interesting_nat_str(rng, true);
        let (c_s, _) = random_interesting_nat_str(rng, true);
        let a = b.nat_lit(a_s);
        let bv = b.nat_lit(b_s);
        let c = b.nat_lit(c_s);
        let ab = nat_add_expr(&mut b, a, bv);
        let lhs = nat_add_expr(&mut b, ab, c);
        let bc = nat_add_expr(&mut b, bv, c);
        let abc = nat_add_expr(&mut b, a, bc);
        let rhs = if expect_accept {
            abc
        } else {
            nat_succ_expr(&mut b, abc)
        };
        (lhs, rhs, "big_add_assoc".into())
    };

    let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
    let thm_name = b.name(&format!("Fuzz.arith_{case_id}"));
    b.add_thm(thm_name, vec![], eq_ty, refl_val);

    GeneratedCase {
        family: "big_arithmetic_bits",
        expect_accept,
        summary: format!("{desc}, expect_accept={expect_accept}"),
        doc: b.finish(),
    }
}

/// Family 3: `List.length` / `List.get?Internal` / `List.getLast?` + `ite` shortcuts (when full prelude present),
/// plus a custom `Nat.rec`-built list to verify shortcut soundness & GC survival.
fn gen_list_and_ite_shortcuts(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    if !(prelude.has_list && prelude.has_list_length) {
        // Fall back to GC-churning pair loop when running with minimal embedded prelude.
        return gen_nat_rec_pair_gc_churn(prelude, rng, case_id);
    }

    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);
    let list_c = b.cnst("List", vec![0]);
    let list_nat = b.app(list_c, nat);
    let nil_c = b.cnst("List.nil", vec![0]);
    let nil_nat = b.app(nil_c, nat);
    let cons_c = b.cnst("List.cons", vec![0]);
    let cons_nat = b.app(cons_c, nat);

    let len = rng.gen_range(20) + 4; // 4..=23 elements
    let mut elems = Vec::with_capacity(len);
    for _ in 0..len {
        elems.push(random_small_nat(rng));
    }

    // Build list either directly or via `Nat.rec` (to stress lazy evaluation + GC inside `List.length`/`List.get?Internal`).
    let mut list_expr = nil_nat;
    let use_rec_list = rng.gen_bool(1, 2);
    let effective_len: usize;
    let mut effective_elems: Vec<u64> = Vec::new();
    if use_rec_list {
        // Build `[n-1, n-2, ..., 0]` of length `len` via `Nat.rec`.
        let n_name = b.name("n");
        let k_name = b.name("k");
        let ih_name = b.name("ih");
        let motive = b.lam(n_name, nat, list_nat, BinderInfo::Default);
        let bv_k = b.bvar(1);
        let bv_ih = b.bvar(0);
        let step_body = b.app_many(cons_nat, &[bv_k, bv_ih]);
        let step1 = b.lam(ih_name, list_nat, step_body, BinderInfo::Default);
        let step = b.lam(k_name, nat, step1, BinderInfo::Default);
        let nat_rec = b.cnst("Nat.rec", vec![l1]);
        let len_e = b.nat_lit(len.to_string());
        list_expr = b.app_many(nat_rec, &[motive, nil_nat, step, len_e]);
        effective_len = len;
        for i in (0..len).rev() {
            effective_elems.push(i as u64);
        }
    } else {
        for &v in elems.iter().rev() {
            let ve = b.nat_lit(v.to_string());
            list_expr = b.app_many(cons_nat, &[ve, list_expr]);
        }
        effective_len = len;
        effective_elems = elems;
    }

    let expect_accept = rng.gen_bool(3, 4);
    let pick = rng.gen_range(4);

    if pick == 0 || !prelude.has_list_get_internal {
        // Test `List.length` shortcut.
        let len_c = b.cnst("List.length", vec![0]);
        let lhs = b.app_many(len_c, &[nat, list_expr]);
        let rhs_v = if expect_accept {
            effective_len as u64
        } else {
            effective_len as u64 + 1
        };
        let rhs = b.nat_lit(rhs_v.to_string());
        let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
        let thm = b.name(&format!("Fuzz.listLen_{case_id}"));
        b.add_thm(thm, vec![], eq_ty, refl_val);
        return GeneratedCase {
            family: "list_ite_shortcuts",
            expect_accept,
            summary: format!(
                "List.length len={effective_len}, rec={use_rec_list}, accept={expect_accept}"
            ),
            doc: b.finish(),
        };
    }

    if pick == 1 && prelude.has_list_get_internal {
        // Test `List.get?Internal` shortcut (in-bounds and out-of-bounds).
        let opt_c = b.cnst("Option", vec![0]);
        let opt_nat = b.app(opt_c, nat);
        let some_c = b.cnst("Option.some", vec![0]);
        let none_c = b.cnst("Option.none", vec![0]);
        let get_c = b.cnst("List.get?Internal", vec![0]);
        let idx = if rng.gen_bool(3, 4) {
            rng.gen_range(effective_len)
        } else {
            effective_len + rng.gen_range(3)
        };
        let idx_e = b.nat_lit(idx.to_string());
        let lhs = b.app_many(get_c, &[nat, list_expr, idx_e]);
        let true_rhs = if idx < effective_len {
            let ve = b.nat_lit(effective_elems[idx].to_string());
            b.app_many(some_c, &[nat, ve])
        } else {
            b.app(none_c, nat)
        };
        let rhs = if expect_accept {
            true_rhs
        } else if idx < effective_len {
            let ve = b.nat_lit((effective_elems[idx] + 1).to_string());
            b.app_many(some_c, &[nat, ve])
        } else {
            let zero = b.nat_lit("0");
            b.app_many(some_c, &[nat, zero])
        };
        let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, opt_nat, lhs, rhs);
        let thm = b.name(&format!("Fuzz.listGet_{case_id}"));
        b.add_thm(thm, vec![], eq_ty, refl_val);
        return GeneratedCase {
            family: "list_ite_shortcuts",
            expect_accept,
            summary: format!("List.get?Internal idx={idx}/{effective_len}, accept={expect_accept}"),
            doc: b.finish(),
        };
    }

    if pick == 2 && prelude.has_list_get_last {
        let opt_c = b.cnst("Option", vec![0]);
        let opt_nat = b.app(opt_c, nat);
        let some_c = b.cnst("Option.some", vec![0]);
        let last_c = b.cnst("List.getLast?", vec![0]);
        let lhs = b.app_many(last_c, &[nat, list_expr]);
        let last_val = *effective_elems.last().unwrap_or(&0);
        let shown = if expect_accept {
            last_val
        } else {
            last_val + 1
        };
        let ve = b.nat_lit(shown.to_string());
        let rhs = b.app_many(some_c, &[nat, ve]);
        let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, opt_nat, lhs, rhs);
        let thm = b.name(&format!("Fuzz.listLast_{case_id}"));
        b.add_thm(thm, vec![], eq_ty, refl_val);
        return GeneratedCase {
            family: "list_ite_shortcuts",
            expect_accept,
            summary: format!("List.getLast? len={effective_len}, accept={expect_accept}"),
            doc: b.finish(),
        };
    }

    // `ite` demand-driven branch test (dead branch has an axiom/stuck value!).
    if prelude.has_ite {
        let stuck_n = b.name(&format!("Fuzz.stuckNat_{case_id}"));
        b.add_axiom(stuck_n, vec![], nat);
        let stuck = b.cnst_id(stuck_n, vec![]);
        let p_n = b.name(&format!("Fuzz.P_{case_id}"));
        let prop = b.sort(0);
        b.add_axiom(p_n, vec![], prop);
        let p_c = b.cnst_id(p_n, vec![]);
        let take_true = rng.gen_bool(1, 2);
        let dec = if take_true {
            let hp_n = b.name(&format!("Fuzz.hp_{case_id}"));
            b.add_axiom(hp_n, vec![], p_c);
            let hp = b.cnst_id(hp_n, vec![]);
            let is_true = b.cnst("Decidable.isTrue", vec![]);
            b.app_many(is_true, &[p_c, hp])
        } else {
            let not_p_n = b.name(&format!("Fuzz.hnp_{case_id}"));
            // `P -> ∀ Q : Prop, Q` or just axiom `Not P`? Note `Decidable.isFalse` expects `Not p`!
            // If `Not` is in prelude, use `Not p`. Otherwise fall back to `isTrue`.
            if prelude.names.contains_key("Not") {
                let not_c = b.cnst("Not", vec![]);
                let np = b.app(not_c, p_c);
                b.add_axiom(not_p_n, vec![], np);
                let hnp = b.cnst_id(not_p_n, vec![]);
                let is_false = b.cnst("Decidable.isFalse", vec![]);
                b.app_many(is_false, &[p_c, hnp])
            } else {
                let hp_n = b.name(&format!("Fuzz.hp_{case_id}"));
                b.add_axiom(hp_n, vec![], p_c);
                let hp = b.cnst_id(hp_n, vec![]);
                let is_true = b.cnst("Decidable.isTrue", vec![]);
                b.app_many(is_true, &[p_c, hp])
            }
        };
        let actual_take_true = take_true || !prelude.names.contains_key("Not");
        let len_c = b.cnst("List.length", vec![0]);
        let computed = b.app_many(len_c, &[nat, list_expr]);
        let (t_branch, e_branch) = if actual_take_true {
            (computed, stuck)
        } else {
            (stuck, computed)
        };
        let ite_c = b.cnst("ite", vec![l1]);
        let lhs = b.app_many(ite_c, &[nat, p_c, dec, t_branch, e_branch]);
        let rhs_v = if expect_accept {
            effective_len as u64
        } else {
            effective_len as u64 + 1
        };
        let rhs = b.nat_lit(rhs_v.to_string());
        let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
        let thm = b.name(&format!("Fuzz.ite_{case_id}"));
        b.add_thm(thm, vec![], eq_ty, refl_val);
        return GeneratedCase {
            family: "list_ite_shortcuts",
            expect_accept,
            summary: format!("ite branch={actual_take_true} (dead=axiom), accept={expect_accept}"),
            doc: b.finish(),
        };
    }

    // Fallback if none of the optional branches triggered.
    let len_c = b.cnst("List.length", vec![0]);
    let lhs = b.app_many(len_c, &[nat, list_expr]);
    let rhs_v = if expect_accept {
        effective_len as u64
    } else {
        effective_len as u64 + 1
    };
    let rhs = b.nat_lit(rhs_v.to_string());
    let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
    let thm = b.name(&format!("Fuzz.listFallback_{case_id}"));
    b.add_thm(thm, vec![], eq_ty, refl_val);
    GeneratedCase {
        family: "list_ite_shortcuts",
        expect_accept,
        summary: format!("List.length fallback accept={expect_accept}"),
        doc: b.finish(),
    }
}

/// Family 4: Observational separation (`Check::separated`) on nested `PProd`s + `Prop` field irrelevance.
fn gen_separated_data_and_prop(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);

    if !prelude.has_pprod {
        return gen_deep_binders_and_closures(prelude, rng, case_id);
    }

    // Build nested `PProd Nat (PProd Nat Nat)` where two values either agree or differ deep in a field.
    let pp = b.cnst("PProd", vec![l1, l1]);
    let inner_ty = b.app_many(pp, &[nat, nat]);
    let outer_ty = b.app_many(pp, &[nat, inner_ty]);
    let mk = b.cnst("PProd.mk", vec![l1, l1]);

    let (e1, v1) = build_eval_nat_tree(&mut b, prelude, rng, 2);
    let (e2, v2) = build_eval_nat_tree(&mut b, prelude, rng, 2);
    let (e3, v3) = build_eval_nat_tree(&mut b, prelude, rng, 2);

    let lhs_inner = b.app_many(mk, &[nat, nat, e2, e3]);
    let lhs = b.app_many(mk, &[nat, inner_ty, e1, lhs_inner]);

    let expect_accept = rng.gen_bool(1, 2);
    let diff_slot = rng.gen_range(3);
    let r1 = b.nat_lit(
        if !expect_accept && diff_slot == 0 {
            v1 + 1
        } else {
            v1
        }
        .to_string(),
    );
    let r2 = b.nat_lit(
        if !expect_accept && diff_slot == 1 {
            v2 + 1
        } else {
            v2
        }
        .to_string(),
    );
    let r3 = b.nat_lit(
        if !expect_accept && diff_slot == 2 {
            v3 + 1
        } else {
            v3
        }
        .to_string(),
    );
    let rhs_inner = b.app_many(mk, &[nat, nat, r2, r3]);
    let rhs = b.app_many(mk, &[nat, inner_ty, r1, rhs_inner]);

    // Wrap lhs/rhs in `def`s so syntactic equality fails and `equality.rs` must invoke `separated`/WHNF!
    let l_name = b.name(&format!("Fuzz.sepL_{case_id}"));
    let r_name = b.name(&format!("Fuzz.sepR_{case_id}"));
    b.add_def(l_name, vec![], outer_ty, lhs, Hints::Regular(1));
    b.add_def(r_name, vec![], outer_ty, rhs, Hints::Regular(1));
    let l_ref = b.cnst_id(l_name, vec![]);
    let r_ref = b.cnst_id(r_name, vec![]);

    let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, outer_ty, l_ref, r_ref);
    let thm = b.name(&format!("Fuzz.sepThm_{case_id}"));
    b.add_thm(thm, vec![], eq_ty, refl_val);

    GeneratedCase {
        family: "separated_data",
        expect_accept,
        summary: format!("nested PProd diff_slot={diff_slot}, accept={expect_accept}"),
        doc: b.finish(),
    }
}

/// Family 5: `let` shadowing, `nondep` mix, colliding binder names, and `Opaque`/`Abbrev`/`Regular` hint chains.
fn gen_let_shadowing_and_hints(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);

    // Build a chain of `k` colliding `let x : Nat := ...` bindings where each reads previous `x`s.
    let depth = rng.gen_range(10) + 4; // 4..=13
    let x_name = b.name("x");
    let mut vals: Vec<u64> = Vec::new();
    let (base_e, base_v) = build_eval_nat_tree(&mut b, prelude, rng, 1);
    vals.push(base_v);

    // Build bottom-up by collecting `(val_expr, nondep)` specs first.
    let mut layers: Vec<(u32, bool)> = vec![(base_e, rng.gen_bool(1, 2))];
    for i in 1..depth {
        let pick_prev = rng.gen_range(i);
        let bvar_idx = (i - 1 - pick_prev) as u32;
        let prev_ref = b.bvar(bvar_idx);
        let k = rng.gen_range_u64(1, 15);
        let ke = b.nat_lit(k.to_string());
        let val_e = nat_add_expr(&mut b, prev_ref, ke);
        let v = vals[pick_prev].wrapping_add(k);
        vals.push(v);
        layers.push((val_e, rng.gen_bool(1, 2)));
    }

    // Innermost body sums the top two and the bottom-most binding.
    let b0 = b.bvar(0);
    let b_last = b.bvar((depth - 1) as u32);
    let mut body = nat_add_expr(&mut b, b0, b_last);
    let expected = vals[depth - 1].wrapping_add(vals[0]);

    for (val_e, nondep) in layers.into_iter().rev() {
        body = b.let_e(x_name, nat, val_e, body, nondep);
    }

    // Also place inside a `def` with random height hint (never `Opaque` for the computed lhs).
    let d_name = b.name(&format!("Fuzz.letChain_{case_id}"));
    let hint = match rng.gen_range(3) {
        0 => Hints::Abbrev,
        1 => Hints::Regular(0),
        _ => Hints::Regular(42),
    };
    b.add_def(d_name, vec![], nat, body, hint);
    let lhs = b.cnst_id(d_name, vec![]);

    let expect_accept = rng.gen_bool(3, 4);
    let rhs_v = if expect_accept {
        expected
    } else {
        expected.wrapping_add(1)
    };
    let rhs = b.nat_lit(rhs_v.to_string());
    let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
    let thm = b.name(&format!("Fuzz.letThm_{case_id}"));
    b.add_thm(thm, vec![], eq_ty, refl_val);

    GeneratedCase {
        family: "let_shadowing_hints",
        expect_accept,
        summary: format!("depth={depth}, expect_accept={expect_accept}"),
        doc: b.finish(),
    }
}

/// Family 6: Open terms mixed with closed scalar subterms (`∀ x : Nat, add x (closed) = add x (closed2)`),
/// testing `equality.rs`'s single/dual-side `compute` + `reduce_nat` interaction.
fn gen_open_arithmetic_and_partial(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);
    let x_name = b.name("x");

    // Keep the closed second operand bounded so unfolding `Nat.add x k` in an open binder
    // stays fast (no spurious multi-second unary-peeling timeouts on huge `k`).
    let a = rng.gen_range_u64(0, 24);
    let c = rng.gen_range_u64(0, 24);
    let ae = b.nat_lit(a.to_string());
    let ce = b.nat_lit(c.to_string());
    let c_expr = nat_add_expr(&mut b, ae, ce);
    let c_val = a + c;
    let expect_accept = rng.gen_bool(3, 4);
    let rhs_val = if expect_accept { c_val } else { c_val + 1 };
    let c2_expr = b.nat_lit(rhs_val.to_string());

    let bv0 = b.bvar(0);
    // `fun (x : Nat) => Nat.add x c_expr` vs `fun (x : Nat) => Nat.add x c2_expr`
    // (open in `x`, closed in the second argument!).
    let lhs_body = nat_add_expr(&mut b, bv0, c_expr);
    let rhs_body = nat_add_expr(&mut b, bv0, c2_expr);
    let lhs = b.lam(x_name, nat, lhs_body, BinderInfo::Default);
    let rhs = b.lam(x_name, nat, rhs_body, BinderInfo::Default);
    let fn_ty = b.forall_e(x_name, nat, nat, BinderInfo::Default);

    let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, fn_ty, lhs, rhs);
    let thm = b.name(&format!("Fuzz.openArith_{case_id}"));
    b.add_thm(thm, vec![], eq_ty, refl_val);

    GeneratedCase {
        family: "open_arithmetic",
        expect_accept,
        summary: format!("open lambda add x {c_val}, accept={expect_accept}"),
        doc: b.finish(),
    }
}

/// Family 7: Shared scalar closures called with multiple distinct caller arguments (via both
/// `Cell::App` and `Cell::Proj` on `PProd`), targeting `70a1e19` (`Spine::mark`/`bind` + weak GC)
/// and `1b5eea6` (shared applications & projections).
fn gen_shared_closure_multi_callers(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);
    let x_n = b.name("x");
    let nat_to_nat = b.forall_e(x_n, nat, nat, BinderInfo::Default);

    let seed0 = rng.gen_range_u64(1, 20);
    let steps = rng.gen_range(7) + 4; // 4..=10
    let i1 = rng.gen_range_u64(0, 30);
    let i2 = rng.gen_range_u64(1, 30);
    let i3 = rng.gen_range_u64(2, 30);
    let via_proj = prelude.has_pprod && rng.gen_bool(1, 2);

    // Build `makeFn (seed : Nat) : Nat -> Nat :=
    //   let table := Nat.rec (fun _ => Nat) seed (fun k ih => ih + k + 1) steps
    //   fun idx => (table + seed) + idx`
    let n_n = b.name("n");
    let k_n = b.name("k");
    let ih_n = b.name("ih");
    let seed_n = b.name("seed");
    let table_n = b.name("table");
    let idx_n = b.name("idx");

    let motive = b.lam(n_n, nat, nat, BinderInfo::Default);
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);
    let bv2 = b.bvar(2);
    let one = b.nat_lit("1");
    let ih_plus_k = nat_add_expr(&mut b, bv0, bv1);
    let step_body = nat_add_expr(&mut b, ih_plus_k, one);
    let step1 = b.lam(ih_n, nat, step_body, BinderInfo::Default);
    let step = b.lam(k_n, nat, step1, BinderInfo::Default);
    let nat_rec = b.cnst("Nat.rec", vec![l1]);
    let steps_e = b.nat_lit(steps.to_string());
    let table_expr = b.app_many(nat_rec, &[motive, bv0, step, steps_e]);

    // Inside `fun idx => (table + seed) + idx`: idx=bvar 0, table=bvar 1, seed=bvar 2
    let tbl_plus_seed = nat_add_expr(&mut b, bv1, bv2);
    let ret_body = nat_add_expr(&mut b, tbl_plus_seed, bv0);
    let inner_lam = b.lam(idx_n, nat, ret_body, BinderInfo::Default);
    let let_body = b.let_e(table_n, nat, table_expr, inner_lam, false);
    let make_fn_val = b.lam(seed_n, nat, let_body, BinderInfo::Default);
    let make_fn_ty = b.forall_e(seed_n, nat, nat_to_nat, BinderInfo::Default);

    let make_fn_name = b.name(&format!("Fuzz.makeFn_{case_id}"));
    b.add_def(
        make_fn_name,
        vec![],
        make_fn_ty,
        make_fn_val,
        Hints::Regular(1),
    );

    let make_fn_c = b.cnst_id(make_fn_name, vec![]);
    let seed0_e = b.nat_lit(seed0.to_string());
    let applied = b.app(make_fn_c, seed0_e);

    let shared_fn = if via_proj {
        let pp = b.cnst("PProd", vec![l1, l1]);
        let box_ty = b.app_many(pp, &[nat_to_nat, nat]);
        let pp_mk = b.cnst("PProd.mk", vec![l1, l1]);
        let box_val = b.app_many(pp_mk, &[nat_to_nat, nat, applied, seed0_e]);
        let box_name = b.name(&format!("Fuzz.fnBox_{case_id}"));
        b.add_def(box_name, vec![], box_ty, box_val, Hints::Regular(2));
        let box_c = b.cnst_id(box_name, vec![]);
        let pprod_n = b.name("PProd");
        b.proj(pprod_n, 0, box_c)
    } else {
        applied
    };

    // `let f : Nat -> Nat := shared_fn in (f i1 + f i2) + f i3`
    let f_n = b.name("f");
    let e_i1 = b.nat_lit(i1.to_string());
    let e_i2 = b.nat_lit(i2.to_string());
    let e_i3 = b.nat_lit(i3.to_string());
    let c1 = b.app(bv0, e_i1);
    let c2 = b.app(bv0, e_i2);
    let c3 = b.app(bv0, e_i3);
    let s12 = nat_add_expr(&mut b, c1, c2);
    let s123 = nat_add_expr(&mut b, s12, c3);
    let lhs = b.let_e(f_n, nat_to_nat, shared_fn, s123, false);

    let table_val = seed0 + (steps as u64) * ((steps as u64) + 1) / 2;
    let expected = 3 * (table_val + seed0) + i1 + i2 + i3;
    let expect_accept = rng.gen_bool(3, 4);
    let rhs_val = if expect_accept {
        expected
    } else {
        expected + 1
    };
    let rhs = b.nat_lit(rhs_val.to_string());

    let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
    let thm = b.name(&format!("Fuzz.sharedClosure_{case_id}"));
    b.add_thm(thm, vec![], eq_ty, refl_val);

    GeneratedCase {
        family: "shared_closure_multi_callers",
        expect_accept,
        summary: format!(
            "steps={steps}, via_proj={via_proj}, callers=({i1},{i2},{i3}), accept={expect_accept}"
        ),
        doc: b.finish(),
    }
}

/// Family 8: Deep binders (`35..=70`, crossing 32- and 64-bit `Word` boundaries in `capture.rs`)
/// with an inner closure capturing sparse distant slots and compared across differing unused slots,
/// targeting `6479139`.
fn gen_deep_binder_capture_high(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);

    let depth = rng.gen_range(36) + 35; // 35..=70 outer binders (hits HIGH + word boundaries 32 & 64!)
    let mut vals_a = Vec::with_capacity(depth);
    let mut vals_b = Vec::with_capacity(depth);
    for _ in 0..depth {
        let v = rng.gen_range_u64(0, 20);
        vals_a.push(v);
        vals_b.push(v);
    }

    // Pick sparse slots spanning word boundaries (outermost 0, around depth-32, around depth-64, innermost).
    let mut observed = vec![0usize, depth - 1];
    for boundary in [31usize, 32, 33, 63, 64] {
        if boundary < depth {
            let slot_idx = depth - boundary;
            if !observed.contains(&slot_idx) {
                observed.push(slot_idx);
            }
        }
    }
    observed.sort_unstable();

    // Mutate UNOBSERVED slots in `vals_b` so the two captured closures must STILL be defeq!
    for (i, val) in vals_b.iter_mut().enumerate() {
        if !observed.contains(&i) {
            *val = val.wrapping_add(7);
        }
    }

    // Inside `fun (y : Nat) => y + sum_{k in observed} x_k`, `y` is bvar 0 and `x_k` is bvar(depth - k).
    let mut inner_body = b.bvar(0);
    for &k in &observed {
        let bv = b.bvar((depth - k) as u32);
        inner_body = nat_add_expr(&mut b, inner_body, bv);
    }
    let y_n = b.name("y");
    let inner_lam = b.lam(y_n, nat, inner_body, BinderInfo::Default);
    let nat_to_nat = b.forall_e(y_n, nat, nat, BinderInfo::Default);

    // Wrap in `depth` outer lambdas -> `def deepCap : Nat -> ... -> (Nat -> Nat)`
    let mut outer_val = inner_lam;
    let mut outer_ty = nat_to_nat;
    for i in (0..depth).rev() {
        let xn = b.name(&format!("d{i}"));
        outer_val = b.lam(xn, nat, outer_val, BinderInfo::Default);
        outer_ty = b.forall_e(xn, nat, outer_ty, BinderInfo::Default);
    }
    let cap_name = b.name(&format!("Fuzz.deepCap_{case_id}"));
    b.add_def(cap_name, vec![], outer_ty, outer_val, Hints::Regular(1));
    let cap_c = b.cnst_id(cap_name, vec![]);

    let expect_accept = rng.gen_bool(3, 4);
    if !expect_accept {
        // Flip an OBSERVED distant slot so the two closures genuinely differ!
        vals_b[0] += 1;
    }

    let args_a: Vec<u32> = vals_a.iter().map(|v| b.nat_lit(v.to_string())).collect();
    let args_b: Vec<u32> = vals_b.iter().map(|v| b.nat_lit(v.to_string())).collect();
    let lhs = b.app_many(cap_c, &args_a);
    let rhs = b.app_many(cap_c, &args_b);

    // Compare the closures directly (exercises `capture.rs` on `Nat -> Nat`) OR apply both to `y0`!
    let compare_closures = rng.gen_bool(1, 2);
    let (eq_ty, refl_val) = if compare_closures {
        mk_eq_and_refl(&mut b, l1, nat_to_nat, lhs, rhs)
    } else {
        let y0 = b.nat_lit(rng.gen_range_u64(1, 15).to_string());
        let la = b.app(lhs, y0);
        let rb = b.app(rhs, y0);
        mk_eq_and_refl(&mut b, l1, nat, la, rb)
    };
    let thm = b.name(&format!("Fuzz.deepCapThm_{case_id}"));
    b.add_thm(thm, vec![], eq_ty, refl_val);

    GeneratedCase {
        family: "deep_binder_capture_high",
        expect_accept,
        summary: format!(
            "depth={depth}, closures={compare_closures}, observed={}, accept={expect_accept}",
            observed.len()
        ),
        doc: b.finish(),
    }
}

/// Family 9: Targets `9fd45db` (`repeated_bit`, `shifted_quotient`, `folded_rem`, `shifted_or`,
/// `masked_shift`) and `5c90f64` (open `Nat.rec` argument congruence + iota fallback).
fn gen_limb_identities_and_open_recursor(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);
    let has = |s: &str| prelude.names.contains_key(s);
    let expect_accept = rng.gen_bool(3, 4);

    let has_full_arith = has("Nat.shiftLeft")
        && has("Nat.shiftRight")
        && has("Nat.sub")
        && has("Nat.div")
        && has("Nat.mod")
        && has("Nat.mul")
        && has("Nat.land")
        && has("Nat.lor");

    let pick = if has_full_arith { rng.gen_range(4) } else { 3 };
    match pick {
        0 => {
            // `repeated_bit` in `bits.rs`: `(2^n - 1) / (2^k - 1) == 2^n / (2^k - 1)` for `k >= 4096`.
            let k = match rng.gen_range(3) {
                0 => 4096u32,
                1 => 4097,
                _ => 4123,
            };
            let n = match rng.gen_range(5) {
                0 => k - 1,
                1 => k,
                2 => k + 17,
                3 => k * 2 + 5,
                _ => k * 3 - 1,
            };
            let one = b.nat_lit("1");
            let ke = b.nat_lit(k.to_string());
            let ne = b.nat_lit(n.to_string());
            let shl = b.cnst("Nat.shiftLeft", vec![]);
            let sub = b.cnst("Nat.sub", vec![]);
            let div = b.cnst("Nat.div", vec![]);
            let pow_k = b.app_many(shl, &[one, ke]);
            let ones_k = b.app_many(sub, &[pow_k, one]);
            let pow_n = b.app_many(shl, &[one, ne]);
            let ones_n = b.app_many(sub, &[pow_n, one]);
            let lhs = b.app_many(div, &[ones_n, ones_k]);
            let base_rhs = b.app_many(div, &[pow_n, ones_k]);
            let rhs = if expect_accept {
                base_rhs
            } else {
                nat_succ_expr(&mut b, base_rhs)
            };
            let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
            let thm = b.name(&format!("Fuzz.repBit_{case_id}"));
            b.add_thm(thm, vec![], eq_ty, refl_val);
            GeneratedCase {
                family: "limb_identities_open_rec",
                expect_accept,
                summary: format!("repeated_bit n={n} k={k}, accept={expect_accept}"),
                doc: b.finish(),
            }
        }
        1 => {
            // `shifted_quotient` & `folded_rem` in `arithmetic.rs`:
            // `(x / m) * m + (x % m) == x` for `x = c << shift` (`>= 32` limbs) and `m | (2^64 - 1)`.
            let shift = match rng.gen_range(3) {
                0 => 2048u32,
                1 => 2112,
                _ => 4096,
            };
            let m_str = match rng.gen_range(5) {
                0 => "3",
                1 => "5",
                2 => "255",
                3 => "65535",
                _ => "18446744073709551615",
            };
            let c = rng.gen_range_u64(1, 100_000);
            let ce = b.nat_lit(c.to_string());
            let se = b.nat_lit(shift.to_string());
            let me = b.nat_lit(m_str);
            let shl = b.cnst("Nat.shiftLeft", vec![]);
            let div = b.cnst("Nat.div", vec![]);
            let rmod = b.cnst("Nat.mod", vec![]);
            let mul = b.cnst("Nat.mul", vec![]);
            let x = b.app_many(shl, &[ce, se]);
            let q = b.app_many(div, &[x, me]);
            let r = b.app_many(rmod, &[x, me]);
            let qm = b.app_many(mul, &[q, me]);
            let lhs = nat_add_expr(&mut b, qm, r);
            let rhs = if expect_accept {
                x
            } else {
                nat_succ_expr(&mut b, x)
            };
            let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
            let thm = b.name(&format!("Fuzz.shiftQuot_{case_id}"));
            b.add_thm(thm, vec![], eq_ty, refl_val);
            GeneratedCase {
                family: "limb_identities_open_rec",
                expect_accept,
                summary: format!(
                    "shifted_quot_rem shift={shift} m={m_str}, accept={expect_accept}"
                ),
                doc: b.finish(),
            }
        }
        2 => {
            // `shifted_or` (`digits.rs`) + `masked_shift` (`primitive.rs`):
            // `(((x >> s) | (y >> t)) & mask) == (((x >> s) & mask) | ((y >> t) & mask))`
            let shifts = [0u32, 1, 17, 63, 64, 65, 131];
            let s = shifts[rng.gen_range(shifts.len())];
            let t = shifts[rng.gen_range(shifts.len())];
            let a_v = rng.gen_range_u64(1, 1_000_000);
            let b_v = rng.gen_range_u64(1, 1_000_000);
            let one = b.nat_lit("1");
            let shl = b.cnst("Nat.shiftLeft", vec![]);
            let shr = b.cnst("Nat.shiftRight", vec![]);
            let sub = b.cnst("Nat.sub", vec![]);
            let land = b.cnst("Nat.land", vec![]);
            let lor = b.cnst("Nat.lor", vec![]);
            let k2050 = b.nat_lit("2050");
            let k300 = b.nat_lit("300");
            let ae = b.nat_lit(a_v.to_string());
            let be = b.nat_lit(b_v.to_string());
            let x_hi = b.app_many(shl, &[ae, k2050]);
            let x = nat_add_expr(&mut b, x_hi, be);
            let y_hi = b.app_many(shl, &[be, k2050]);
            let y = nat_add_expr(&mut b, y_hi, ae);
            let mask_hi = b.app_many(shl, &[one, k300]);
            let mask = b.app_many(sub, &[mask_hi, one]);
            let se = b.nat_lit(s.to_string());
            let te = b.nat_lit(t.to_string());
            let xs = b.app_many(shr, &[x, se]);
            let yt = b.app_many(shr, &[y, te]);
            let or_xy = b.app_many(lor, &[xs, yt]);
            let lhs = b.app_many(land, &[or_xy, mask]);
            let xm = b.app_many(land, &[xs, mask]);
            let ym = b.app_many(land, &[yt, mask]);
            let base_rhs = b.app_many(lor, &[xm, ym]);
            let rhs = if expect_accept {
                base_rhs
            } else {
                nat_succ_expr(&mut b, base_rhs)
            };
            let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
            let thm = b.name(&format!("Fuzz.shiftOrMask_{case_id}"));
            b.add_thm(thm, vec![], eq_ty, refl_val);
            GeneratedCase {
                family: "limb_identities_open_rec",
                expect_accept,
                summary: format!("shifted_or_masked s={s} t={t}, accept={expect_accept}"),
                doc: b.finish(),
            }
        }
        _ => {
            // `5c90f64`: open `Nat.rec` argument congruence + iota fallback.
            let x_n = b.name("x");
            let y_n = b.name("y");
            let f_n = b.name("f");
            let nat_to_nat = b.forall_e(x_n, nat, nat, BinderInfo::Default);
            let fn_ty = b.forall_e(f_n, nat_to_nat, nat, BinderInfo::Default);
            let motive = b.lam(x_n, nat, nat, BinderInfo::Default);
            let z0 = rng.gen_range_u64(0, 10);
            let z0_e = b.nat_lit(z0.to_string());
            let step1 = b.lam(y_n, nat, z0_e, BinderInfo::Default);
            let step = b.lam(x_n, nat, step1, BinderInfo::Default);
            let nat_rec = b.cnst("Nat.rec", vec![l1]);
            let a = rng.gen_range_u64(1, 15);
            let c = rng.gen_range_u64(1, 15);
            let ae = b.nat_lit(a.to_string());
            let ce = b.nat_lit(c.to_string());
            let sum_e = nat_add_expr(&mut b, ae, ce);
            let rhs_arg_val = if expect_accept { a + c } else { a + c + 1 };
            let rhs_arg = b.nat_lit(rhs_arg_val.to_string());
            let bv0 = b.bvar(0);
            let f_l = b.app(bv0, sum_e);
            let f_r = b.app(bv0, rhs_arg);
            let rec_l = b.app_many(nat_rec, &[motive, z0_e, step, f_l]);
            let rec_r = b.app_many(nat_rec, &[motive, z0_e, step, f_r]);
            let lhs = b.lam(f_n, nat_to_nat, rec_l, BinderInfo::Default);
            let rhs = b.lam(f_n, nat_to_nat, rec_r, BinderInfo::Default);
            let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, fn_ty, lhs, rhs);
            let thm = b.name(&format!("Fuzz.openRec_{case_id}"));
            b.add_thm(thm, vec![], eq_ty, refl_val);
            GeneratedCase {
                family: "limb_identities_open_rec",
                expect_accept,
                summary: format!("open_nat_rec a={a} c={c}, accept={expect_accept}"),
                doc: b.finish(),
            }
        }
    }
}

/// Family 10: Targets `8591756` (`compute/indexed.rs` + two-phase `gc.rs` tracing):
/// repeated monomorphic 3-arg calls `f x y i` with surviving heap inputs (`PProd` or `Cell::Big`)
/// across multiple GCs, direct `NUM` vs suspended binary-op `ready_index` (`myOp k j`), swapped
/// inputs `f y x i`, distinct functions `f2`, tail-call `self.update` reuse, and forced thunks.
fn gen_indexed_calls_across_gc(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);
    let has = |s: &str| prelude.names.contains_key(s);
    let expect_accept = rng.gen_bool(3, 4);

    // Helper: `Nat.rec.{1} (fun _ => Nat) 1 (fun k ih => (ih + k) + 1) steps`
    // Evaluates to `1 + steps * (steps + 1) / 2` while allocating enough thunks to trigger GC.
    let mk_churn = |b: &mut ExportBuilder, steps: u64| -> (u32, u64) {
        let n_n = b.name("n");
        let k_n = b.name("k");
        let ih_n = b.name("ih");
        let motive = b.lam(n_n, nat, nat, BinderInfo::Default);
        let one = b.nat_lit("1");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let ih_k = nat_add_expr(b, bv0, bv1);
        let step_body = nat_add_expr(b, ih_k, one);
        let step1 = b.lam(ih_n, nat, step_body, BinderInfo::Default);
        let step = b.lam(k_n, nat, step1, BinderInfo::Default);
        let nat_rec = b.cnst("Nat.rec", vec![l1]);
        let steps_e = b.nat_lit(steps.to_string());
        let expr = b.app_many(nat_rec, &[motive, one, step, steps_e]);
        (expr, 1 + steps * (steps + 1) / 2)
    };

    // Pick a binary primitive wrapper `Fuzz.idxOp_{case_id} : Nat -> Nat -> Nat` to populate
    // `self.operations` and exercise `ready_index` on suspended `Cell::Thunk(myOp k j, env)`.
    let idx = rng.gen_range_u64(1, 12);
    let full_ops = has("Nat.sub")
        && has("Nat.div")
        && has("Nat.mod")
        && has("Nat.shiftRight")
        && has("Nat.xor");
    let op_pick = if full_ops { rng.gen_range(6) } else { 0 };
    let (op_const_name, k_val, j_val, ke_val, je_val, edge_res, warm_k, warm_j, warm_res): (
        &str,
        u64,
        u64,
        u64,
        u64,
        u64,
        u64,
        u64,
        u64,
    ) = match op_pick {
        1 => {
            let j = rng.gen_range_u64(1, 16);
            ("Nat.sub", idx + j, j, 2, 7, 0, 7, 2, 5)
        }
        2 => {
            let j = rng.gen_range_u64(2, 8);
            let rem = rng.gen_range_u64(0, j);
            ("Nat.div", idx * j + rem, j, 9, 0, 0, 7, 2, 3)
        }
        3 => {
            let j = idx + 1 + rng.gen_range_u64(0, 7);
            let q = rng.gen_range_u64(1, 5);
            ("Nat.mod", q * j + idx, j, idx, 0, idx, 7, 2, 1)
        }
        4 => {
            let j = rng.gen_range_u64(1, 4);
            let low = rng.gen_range_u64(0, 1u64 << j);
            ("Nat.shiftRight", (idx << j) + low, j, 15, 70, 0, 12, 1, 6)
        }
        5 => {
            let j = rng.gen_range_u64(1, 16);
            ("Nat.xor", idx ^ j, j, idx, 0, idx, 7, 2, 5)
        }
        _ => {
            let j = rng.gen_range_u64(0, idx + 1);
            ("Nat.add", idx - j, j, 1, 2, 3, 7, 2, 9)
        }
    };

    let a_n = b.name("a");
    let b_n = b.name("b");
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);
    let bv2 = b.bvar(2);
    let op_c = b.cnst(op_const_name, vec![]);
    let op_body = b.app_many(op_c, &[bv1, bv0]);
    let op_lam1 = b.lam(b_n, nat, op_body, BinderInfo::Default);
    let op_val = b.lam(a_n, nat, op_lam1, BinderInfo::Default);
    let nat_to_nat = b.forall_e(b_n, nat, nat, BinderInfo::Default);
    let bin_ty = b.forall_e(a_n, nat, nat_to_nat, BinderInfo::Default);
    let idx_op_name = b.name(&format!("Fuzz.idxOp_{case_id}"));
    b.add_def(idx_op_name, vec![], bin_ty, op_val, Hints::Regular(1));
    let idx_op_c = b.cnst_id(idx_op_name, vec![]);

    let use_big = has("Nat.shiftLeft")
        && has("Nat.shiftRight")
        && has("Nat.land")
        && has("Nat.sub")
        && (!prelude.has_pprod || rng.gen_bool(2, 5));

    if use_big {
        // Sub-mode B: `Cell::Big` (> 2^64) inputs and `Cell::Big` cached results across GCs.
        let a = rng.gen_range_u64(1, 25);
        let mut bv_hi = rng.gen_range_u64(1, 25);
        if bv_hi == a {
            bv_hi += 1;
        }
        let x_lo = rng.gen_range_u64(1, 80);
        let y_lo = rng.gen_range_u64(1, 80);

        let shl = b.cnst("Nat.shiftLeft", vec![]);
        let shr = b.cnst("Nat.shiftRight", vec![]);
        let land = b.cnst("Nat.land", vec![]);
        let k70 = b.nat_lit("70");
        let one = b.nat_lit("1");
        let (cw5_e, cw5_v) = mk_churn(&mut b, 5);

        // `fBig (x y i : Nat) : Nat := (((x + x) + y) + ((i + 1) << 70)) + churn(5)`
        let x_n = b.name("x");
        let y_n = b.name("y");
        let i_n = b.name("i");
        let xx = nat_add_expr(&mut b, bv2, bv2);
        let xxy = nat_add_expr(&mut b, xx, bv1);
        let i_p1 = nat_add_expr(&mut b, bv0, one);
        let i_hi = b.app_many(shl, &[i_p1, k70]);
        let s1 = nat_add_expr(&mut b, xxy, i_hi);
        let f_body = nat_add_expr(&mut b, s1, cw5_e);
        let f_l2 = b.lam(i_n, nat, f_body, BinderInfo::Default);
        let f_l1 = b.lam(y_n, nat, f_l2, BinderInfo::Default);
        let f_val = b.lam(x_n, nat, f_l1, BinderInfo::Default);
        let f_ty = b.forall_e(x_n, nat, bin_ty, BinderInfo::Default);
        let f_name = b.name(&format!("Fuzz.idxBigF_{case_id}"));
        b.add_def(f_name, vec![], f_ty, f_val, Hints::Regular(2));
        let f_c = b.cnst_id(f_name, vec![]);

        let ae = b.nat_lit(a.to_string());
        let be = b.nat_lit(bv_hi.to_string());
        let x_lo_e = b.nat_lit(x_lo.to_string());
        let y_lo_e = b.nat_lit(y_lo.to_string());
        let x_hi = b.app_many(shl, &[ae, k70]);
        let y_hi = b.app_many(shl, &[be, k70]);
        let x_init = nat_add_expr(&mut b, x_hi, x_lo_e);
        let y_init = nat_add_expr(&mut b, y_hi, y_lo_e);

        // Bind `x, y, k, j` -> inside body: j=0, k=1, y=2, x=3.
        // Force `x` and `y` to `Cell::Big` BEFORE `churn(10)` (GC #1) so both enter `t1` as
        // surviving `Cell::Big` heap cells (`< survivors`), get relocated by `t2` (GC #2) along
        // with `f_big`'s cached `Cell::Big` result, and get a true cross-GC hit in `t3`!
        let bv3 = b.bvar(3);
        let wk = b.nat_lit(warm_k.to_string());
        let wj = b.nat_lit(warm_j.to_string());
        let warm_op = b.app_many(idx_op_c, &[wk, wj]);
        let x_bit = b.app_many(land, &[bv3, one]);
        let y_bit = b.app_many(land, &[bv2, one]);
        let force_xy = nat_add_expr(&mut b, x_bit, y_bit);
        let warm_and_force = nat_add_expr(&mut b, warm_op, force_xy);
        let (c10_e, c10_v) = mk_churn(&mut b, 10);
        let t0 = nat_add_expr(&mut b, warm_and_force, c10_e);
        let idx_e = b.nat_lit(idx.to_string());
        let idx1_e = b.nat_lit((idx + 1).to_string());
        let t1 = b.app_many(f_c, &[bv3, bv2, idx_e]);
        let (c8_e, c8_v) = mk_churn(&mut b, 8);
        let susp_idx = b.app_many(idx_op_c, &[bv1, bv0]);
        let t3 = b.app_many(f_c, &[bv3, bv2, susp_idx]);
        let t4 = b.app_many(f_c, &[bv2, bv3, idx_e]);
        let t5 = b.app_many(f_c, &[bv3, bv2, idx1_e]);
        let t6 = b.app_many(f_c, &[bv3, bv2, susp_idx]);

        let sum01 = nat_add_expr(&mut b, t0, t1);
        let sum02 = nat_add_expr(&mut b, sum01, c8_e);
        let sum03 = nat_add_expr(&mut b, sum02, t3);
        let sum04 = nat_add_expr(&mut b, sum03, t4);
        let sum05 = nat_add_expr(&mut b, sum04, t5);
        let total = nat_add_expr(&mut b, sum05, t6);

        let k255 = b.nat_lit("255");
        let tot_n = b.name("tot");
        let hi_part = b.app_many(shr, &[bv0, k70]);
        let lo_part = b.app_many(land, &[bv0, k255]);
        let obs = nat_add_expr(&mut b, hi_part, lo_part);
        let body = b.let_e(tot_n, nat, total, obs, false);

        let k_n = b.name("k");
        let j_n = b.name("j");
        let k_lit = b.nat_lit(k_val.to_string());
        let j_lit = b.nat_lit(j_val.to_string());
        let e1 = b.let_e(j_n, nat, j_lit, body, false);
        let e2 = b.let_e(k_n, nat, k_lit, e1, false);
        let e3 = b.let_e(y_n, nat, y_init, e2, false);
        let lhs = b.let_e(x_n, nat, x_init, e3, false);

        let hi_expected = 9 * a + 6 * bv_hi + 5 * idx + 6;
        let force_v = (x_lo & 1) + (y_lo & 1);
        let lo_sum = (warm_res + force_v + c10_v)
            + c8_v
            + 4 * (2 * x_lo + y_lo + cw5_v)
            + (2 * y_lo + x_lo + cw5_v);
        let expected = hi_expected + (lo_sum & 255);
        let rhs_val = if expect_accept {
            expected
        } else {
            expected + 1
        };
        let rhs = b.nat_lit(rhs_val.to_string());
        let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
        let thm = b.name(&format!("Fuzz.indexedBig_{case_id}"));
        b.add_thm(thm, vec![], eq_ty, refl_val);

        return GeneratedCase {
            family: "indexed_calls_gc",
            expect_accept,
            summary: format!("big op={op_const_name} idx={idx}, accept={expect_accept}"),
            doc: b.finish(),
        };
    }

    // Sub-mode A: `PProd Nat Nat` surviving heap cells (works in both embedded and full preludes).
    let pp = b.cnst("PProd", vec![l1, l1]);
    let pair_ty = b.app_many(pp, &[nat, nat]);
    let pp_mk = b.cnst("PProd.mk", vec![l1, l1]);
    let pprod_n = b.name("PProd");

    let x1_raw = rng.gen_range_u64(1, 20);
    let x2_raw = rng.gen_range_u64(1, 20);
    let mut y1 = rng.gen_range_u64(1, 20);
    if y1 == x1_raw {
        y1 += 1;
    }
    let y2 = rng.gen_range_u64(1, 20);
    let work = rng.gen_range_u64(4, 9);
    let via_thunk = rng.gen_bool(1, 2);

    let x_n = b.name("x");
    let y_n = b.name("y");
    let i_n = b.name("i");
    let p_to_nat = b.forall_e(i_n, nat, nat, BinderInfo::Default);
    let pp_to_nat = b.forall_e(y_n, pair_ty, p_to_nat, BinderInfo::Default);
    let f_ty = b.forall_e(x_n, pair_ty, pp_to_nat, BinderInfo::Default);

    // `f1 x y i := ((x.1 + 2*x.2) + (4*y.1 + y.2 + i)) + churn(work)`
    let x1_p = b.proj(pprod_n, 0, bv2);
    let x2_p = b.proj(pprod_n, 1, bv2);
    let y1_p = b.proj(pprod_n, 0, bv1);
    let y2_p = b.proj(pprod_n, 1, bv1);
    let x2_2 = nat_add_expr(&mut b, x2_p, x2_p);
    let x_part = nat_add_expr(&mut b, x1_p, x2_2);
    let y1_2 = nat_add_expr(&mut b, y1_p, y1_p);
    let y1_4 = nat_add_expr(&mut b, y1_2, y1_2);
    let y2_i = nat_add_expr(&mut b, y2_p, bv0);
    let y_part = nat_add_expr(&mut b, y1_4, y2_i);
    let xy_part = nat_add_expr(&mut b, x_part, y_part);
    let (cw_e, cw_v) = mk_churn(&mut b, work);
    let f1_body = nat_add_expr(&mut b, xy_part, cw_e);
    let f1_l2 = b.lam(i_n, nat, f1_body, BinderInfo::Default);
    let f1_l1 = b.lam(y_n, pair_ty, f1_l2, BinderInfo::Default);
    let f1_val = b.lam(x_n, pair_ty, f1_l1, BinderInfo::Default);
    let f1_name = b.name(&format!("Fuzz.idxF1_{case_id}"));
    b.add_def(f1_name, vec![], f_ty, f1_val, Hints::Regular(2));
    let f1_c = b.cnst_id(f1_name, vec![]);

    // `f2 x y i := (2*x.1 + x.2) + (y.1 + 3*y.2 + i + 1)` (distinct monomorphic function!)
    let x1_2 = nat_add_expr(&mut b, x1_p, x1_p);
    let f2_x = nat_add_expr(&mut b, x1_2, x2_p);
    let y2_2 = nat_add_expr(&mut b, y2_p, y2_p);
    let y2_3 = nat_add_expr(&mut b, y2_2, y2_p);
    let one = b.nat_lit("1");
    let i_p1 = nat_add_expr(&mut b, bv0, one);
    let y2_3_i1 = nat_add_expr(&mut b, y2_3, i_p1);
    let f2_y = nat_add_expr(&mut b, y1_p, y2_3_i1);
    let f2_body = nat_add_expr(&mut b, f2_x, f2_y);
    let f2_l2 = b.lam(i_n, nat, f2_body, BinderInfo::Default);
    let f2_l1 = b.lam(y_n, pair_ty, f2_l2, BinderInfo::Default);
    let f2_val = b.lam(x_n, pair_ty, f2_l1, BinderInfo::Default);
    let f2_name = b.name(&format!("Fuzz.idxF2_{case_id}"));
    b.add_def(f2_name, vec![], f_ty, f2_val, Hints::Regular(2));
    let f2_c = b.cnst_id(f2_name, vec![]);

    // `g x y i := f1 x y i` (tail-call wrapper exercising `self.update` reuse!)
    let g_body = b.app_many(f1_c, &[bv2, bv1, bv0]);
    let g_l2 = b.lam(i_n, nat, g_body, BinderInfo::Default);
    let g_l1 = b.lam(y_n, pair_ty, g_l2, BinderInfo::Default);
    let g_val = b.lam(x_n, pair_ty, g_l1, BinderInfo::Default);
    let g_name = b.name(&format!("Fuzz.idxTailG_{case_id}"));
    b.add_def(g_name, vec![], f_ty, g_val, Hints::Regular(3));
    let g_c = b.cnst_id(g_name, vec![]);

    let (x_init, x1, x2) = if via_thunk {
        let (c3_e, c3_v) = mk_churn(&mut b, 3);
        let mk_fst = nat_add_expr(&mut b, bv1, c3_e);
        let mk_snd = nat_add_expr(&mut b, bv0, one);
        let mk_body = b.app_many(pp_mk, &[nat, nat, mk_fst, mk_snd]);
        let mk_l1 = b.lam(b_n, nat, mk_body, BinderInfo::Default);
        let mk_val = b.lam(a_n, nat, mk_l1, BinderInfo::Default);
        let nat_to_pair = b.forall_e(b_n, nat, pair_ty, BinderInfo::Default);
        let mk_ty = b.forall_e(a_n, nat, nat_to_pair, BinderInfo::Default);
        let mk_name = b.name(&format!("Fuzz.mkPair_{case_id}"));
        b.add_def(mk_name, vec![], mk_ty, mk_val, Hints::Regular(1));
        let mk_c = b.cnst_id(mk_name, vec![]);
        let e_x1 = b.nat_lit(x1_raw.to_string());
        let e_x2 = b.nat_lit(x2_raw.to_string());
        (b.app_many(mk_c, &[e_x1, e_x2]), x1_raw + c3_v, x2_raw + 1)
    } else {
        let e_x1 = b.nat_lit(x1_raw.to_string());
        let e_x2 = b.nat_lit(x2_raw.to_string());
        (b.app_many(pp_mk, &[nat, nat, e_x1, e_x2]), x1_raw, x2_raw)
    };
    let e_y1 = b.nat_lit(y1.to_string());
    let e_y2 = b.nat_lit(y2.to_string());
    let y_init = b.app_many(pp_mk, &[nat, nat, e_y1, e_y2]);

    // Inside 6 nested `let`s (`x, y, k, j, ke, je`):
    // je=0, ke=1, j=2, k=3, y=4, x=5.
    let bv3 = b.bvar(3);
    let bv4 = b.bvar(4);
    let bv5 = b.bvar(5);

    let wk = b.nat_lit(warm_k.to_string());
    let wj = b.nat_lit(warm_j.to_string());
    let warm_op = b.app_many(idx_op_c, &[wk, wj]);
    let (c10_e, c10_v) = mk_churn(&mut b, 10);
    // When `!via_thunk`, force `x.1 + y.1` BEFORE GC #1 (`c10_e`) so `x` and `y` enter `t1`
    // already as surviving `Cell::Data` cells and `t3` hits their cross-GC relocated entry.
    // When `via_thunk`, leave `x` unforced before `t1` so `t1` forces `Thunk -> Alias`, GC #2
    // drops the old key, `t3` caches the new `Cell::Data` key, `c6_e` triggers GC #3, and `t7`
    // gets a cross-GC tail-call cache hit!
    let (t0, t0_v) = if via_thunk {
        (nat_add_expr(&mut b, warm_op, c10_e), warm_res + c10_v)
    } else {
        let fx = b.proj(pprod_n, 0, bv5);
        let fy = b.proj(pprod_n, 0, bv4);
        let fxy = nat_add_expr(&mut b, fx, fy);
        let wf = nat_add_expr(&mut b, warm_op, fxy);
        (nat_add_expr(&mut b, wf, c10_e), warm_res + x1 + y1 + c10_v)
    };

    let idx_e = b.nat_lit(idx.to_string());
    let idx1_e = b.nat_lit((idx + 1).to_string());
    let t1 = b.app_many(f1_c, &[bv5, bv4, idx_e]);
    let (c8_e, c8_v) = mk_churn(&mut b, 8);
    let susp_idx = b.app_many(idx_op_c, &[bv3, bv2]);
    let t3 = b.app_many(f1_c, &[bv5, bv4, susp_idx]);
    let t4 = b.app_many(f1_c, &[bv4, bv5, idx_e]);
    let t5 = b.app_many(f1_c, &[bv5, bv4, idx1_e]);
    let t6 = b.app_many(f2_c, &[bv5, bv4, idx_e]);
    let (c6_e, c6_v) = mk_churn(&mut b, 6);
    let t7 = b.app_many(g_c, &[bv5, bv4, susp_idx]);
    let susp_edge = b.app_many(idx_op_c, &[bv1, bv0]);
    let t8 = b.app_many(f1_c, &[bv5, bv4, susp_edge]);

    let s1 = nat_add_expr(&mut b, t0, t1);
    let s2 = nat_add_expr(&mut b, s1, c8_e);
    let s3 = nat_add_expr(&mut b, s2, t3);
    let s4 = nat_add_expr(&mut b, s3, t4);
    let s5 = nat_add_expr(&mut b, s4, t5);
    let s6 = nat_add_expr(&mut b, s5, t6);
    let s6b = nat_add_expr(&mut b, s6, c6_e);
    let s7 = nat_add_expr(&mut b, s6b, t7);
    let body = nat_add_expr(&mut b, s7, t8);

    let k_n = b.name("k");
    let j_n = b.name("j");
    let ke_n = b.name("ke");
    let je_n = b.name("je");
    let k_lit = b.nat_lit(k_val.to_string());
    let j_lit = b.nat_lit(j_val.to_string());
    let ke_lit = b.nat_lit(ke_val.to_string());
    let je_lit = b.nat_lit(je_val.to_string());

    let e0 = b.let_e(je_n, nat, je_lit, body, false);
    let e1 = b.let_e(ke_n, nat, ke_lit, e0, false);
    let e2 = b.let_e(j_n, nat, j_lit, e1, false);
    let e3 = b.let_e(k_n, nat, k_lit, e2, false);
    let e4 = b.let_e(y_n, pair_ty, y_init, e3, false);
    let lhs = b.let_e(x_n, pair_ty, x_init, e4, false);

    let f1_eval = |a1: u64, a2: u64, b1: u64, b2: u64, iv: u64| -> u64 {
        a1 + 2 * a2 + 4 * b1 + b2 + iv + cw_v
    };
    let f2_eval =
        |a1: u64, a2: u64, b1: u64, b2: u64, iv: u64| -> u64 { 2 * a1 + a2 + b1 + 3 * b2 + iv + 1 };

    let expected = t0_v
        + f1_eval(x1, x2, y1, y2, idx)
        + c8_v
        + f1_eval(x1, x2, y1, y2, idx)
        + f1_eval(y1, y2, x1, x2, idx)
        + f1_eval(x1, x2, y1, y2, idx + 1)
        + f2_eval(x1, x2, y1, y2, idx)
        + c6_v
        + f1_eval(x1, x2, y1, y2, idx)
        + f1_eval(x1, x2, y1, y2, edge_res);

    let rhs_val = if expect_accept {
        expected
    } else {
        expected + 1
    };
    let rhs = b.nat_lit(rhs_val.to_string());
    let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
    let thm = b.name(&format!("Fuzz.indexedPair_{case_id}"));
    b.add_thm(thm, vec![], eq_ty, refl_val);

    GeneratedCase {
        family: "indexed_calls_gc",
        expect_accept,
        summary: format!(
            "pair op={op_const_name} thunk={via_thunk} idx={idx}, accept={expect_accept}"
        ),
        doc: b.finish(),
    }
}

/// Family 11: Targets `dc0494a`, `9679a83`, `0eade28`, `aad8d3c` (`compute/sharing.rs`
/// generational body-and-bindings sharing across `RUN = 8` lambda batch boundaries & `HIGH`
/// distant slots `>= 14`, depth-2 nested `ready_index`, mutated unused slots, and cross-GC
/// relocation of `aged` entries).
fn gen_sharing_multi_arity_and_nested_index(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);
    let has = |s: &str| prelude.names.contains_key(s);
    let expect_accept = rng.gen_bool(3, 4);

    let pp = b.cnst("PProd", vec![l1, l1]);
    let pair_ty = b.app_many(pp, &[nat, nat]);
    let pp_mk = b.cnst("PProd.mk", vec![l1, l1]);
    let pprod_n = b.name("PProd");

    let mk_churn = |b: &mut ExportBuilder, steps: u64| -> (u32, u64) {
        let n_n = b.name("n");
        let k_n = b.name("k");
        let ih_n = b.name("ih");
        let motive = b.lam(n_n, nat, nat, BinderInfo::Default);
        let one = b.nat_lit("1");
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let ih_k = nat_add_expr(b, bv0, bv1);
        let step_body = nat_add_expr(b, ih_k, one);
        let step1 = b.lam(ih_n, nat, step_body, BinderInfo::Default);
        let step = b.lam(k_n, nat, step1, BinderInfo::Default);
        let nat_rec = b.cnst("Nat.rec", vec![l1]);
        let steps_e = b.nat_lit(steps.to_string());
        let expr = b.app_many(nat_rec, &[motive, one, step, steps_e]);
        (expr, 1 + steps * (steps + 1) / 2)
    };

    // Arity 10 crosses `RUN = 8` once; arity 18 crosses `RUN = 8` twice AND sets `HIGH` (>= 14)!
    let arity: usize = if rng.gen_bool(1, 2) { 18 } else { 10 };
    let work = rng.gen_range_u64(4, 8);
    let a0_v = rng.gen_range_u64(1, 20);
    let x1 = rng.gen_range_u64(1, 20);
    let x2 = rng.gen_range_u64(1, 20);
    let mut y1 = rng.gen_range_u64(1, 20);
    if y1 == x1 {
        y1 += 1;
    }
    let y2 = rng.gen_range_u64(1, 20);

    // Inside `shareMany`:
    //   param 0 (`a0 : Nat`)         -> bvar(arity - 1)
    //   param 1 (`x  : Pair`)        -> bvar(arity - 2)
    //   params 2..arity-2 (`Nat`)    -> UNUSED!
    //   param arity-2 (`y : Pair`)   -> bvar(1)
    //   param arity-1 (`idx : Nat`)  -> bvar(0)
    let bv_a0 = b.bvar((arity - 1) as u32);
    let bv_x = b.bvar((arity - 2) as u32);
    let bv_y = b.bvar(1);
    let bv_i = b.bvar(0);

    let x1_p = b.proj(pprod_n, 0, bv_x);
    let x2_p = b.proj(pprod_n, 1, bv_x);
    let y1_p = b.proj(pprod_n, 0, bv_y);
    let y2_p = b.proj(pprod_n, 1, bv_y);

    let a0_x1 = nat_add_expr(&mut b, bv_a0, x1_p);
    let x2_2 = nat_add_expr(&mut b, x2_p, x2_p);
    let y1_2 = nat_add_expr(&mut b, y1_p, y1_p);
    let y1_4 = nat_add_expr(&mut b, y1_2, y1_2);
    let mid = nat_add_expr(&mut b, x2_2, y1_4);
    let left_s = nat_add_expr(&mut b, a0_x1, mid);
    let i_2 = nat_add_expr(&mut b, bv_i, bv_i);
    let i_3 = nat_add_expr(&mut b, i_2, bv_i);
    let y2_i3 = nat_add_expr(&mut b, y2_p, i_3);
    let (cw_e, cw_v) = mk_churn(&mut b, work);
    let right_s = nat_add_expr(&mut b, y2_i3, cw_e);
    let mut fn_val = nat_add_expr(&mut b, left_s, right_s);
    let mut fn_ty = nat;
    for pos in (0..arity).rev() {
        let pty = if pos == 1 || pos == arity - 2 {
            pair_ty
        } else {
            nat
        };
        let pn = b.name(&format!("p{pos}"));
        fn_val = b.lam(pn, pty, fn_val, BinderInfo::Default);
        fn_ty = b.forall_e(pn, pty, fn_ty, BinderInfo::Default);
    }
    let fn_name = b.name(&format!("Fuzz.shareMany_{case_id}"));
    b.add_def(fn_name, vec![], fn_ty, fn_val, Hints::Regular(2));
    let fn_c = b.cnst_id(fn_name, vec![]);

    // Two binary wrappers for depth-2 nested `ready_index`: `shOp1 n (shOp2 2 i) == idx`.
    let a_n = b.name("a");
    let b_n = b.name("b");
    let nat_to_nat = b.forall_e(b_n, nat, nat, BinderInfo::Default);
    let bin_ty = b.forall_e(a_n, nat, nat_to_nat, BinderInfo::Default);
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);
    let use_sub_mul = has("Nat.sub") && has("Nat.mul");
    let (op1_str, op2_str) = if use_sub_mul {
        ("Nat.sub", "Nat.mul")
    } else {
        ("Nat.add", "Nat.add")
    };
    let op1_c = b.cnst(op1_str, vec![]);
    let op1_body = b.app_many(op1_c, &[bv1, bv0]);
    let op1_l1 = b.lam(b_n, nat, op1_body, BinderInfo::Default);
    let op1_val = b.lam(a_n, nat, op1_l1, BinderInfo::Default);
    let op1_name = b.name(&format!("Fuzz.shOp1_{case_id}"));
    b.add_def(op1_name, vec![], bin_ty, op1_val, Hints::Regular(1));
    let sh_op1 = b.cnst_id(op1_name, vec![]);

    let op2_c = b.cnst(op2_str, vec![]);
    let op2_body = b.app_many(op2_c, &[bv1, bv0]);
    let op2_l1 = b.lam(b_n, nat, op2_body, BinderInfo::Default);
    let op2_val = b.lam(a_n, nat, op2_l1, BinderInfo::Default);
    let op2_name = b.name(&format!("Fuzz.shOp2_{case_id}"));
    b.add_def(op2_name, vec![], bin_ty, op2_val, Hints::Regular(1));
    let sh_op2 = b.cnst_id(op2_name, vec![]);

    let i_inner = rng.gen_range_u64(1, 6);
    let (n_outer, idx, warm_v) = if use_sub_mul {
        let idx0 = rng.gen_range_u64(1, 10);
        (idx0 + 2 * i_inner, idx0, 5 + 6)
    } else {
        let n0 = rng.gen_range_u64(1, 6);
        (n0, n0 + 2 * i_inner, 9 + 5)
    };

    // Nested `let`s: `x, y, n_outer, i_inner, k_mid` -> inside body:
    //   k_mid=0, i_inner=1, n_outer=2, y=3, x=4.
    let bv2 = b.bvar(2);
    let bv3 = b.bvar(3);
    let bv4 = b.bvar(4);

    let mk_call =
        |b: &mut ExportBuilder, v0: u64, xe: u32, ye: u32, ie: u32, unused_base: u64| -> u32 {
            let mut args = Vec::with_capacity(arity);
            args.push(b.nat_lit(v0.to_string()));
            args.push(xe);
            for u in 2..(arity - 2) {
                args.push(b.nat_lit((unused_base + u as u64).to_string()));
            }
            args.push(ye);
            args.push(ie);
            b.app_many(fn_c, &args)
        };

    let l7 = b.nat_lit("7");
    let l2 = b.nat_lit("2");
    let l3 = b.nat_lit("3");
    let w1 = b.app_many(sh_op1, &[l7, l2]);
    let w2 = b.app_many(sh_op2, &[l2, l3]);
    let warm_ops = nat_add_expr(&mut b, w1, w2);
    let fx = b.proj(pprod_n, 0, bv4);
    let fy = b.proj(pprod_n, 0, bv3);
    let fxy = nat_add_expr(&mut b, fx, fy);
    let wf = nat_add_expr(&mut b, warm_ops, fxy);
    let (c10_e, c10_v) = mk_churn(&mut b, 10);
    let t0 = nat_add_expr(&mut b, wf, c10_e);

    let idx_e = b.nat_lit(idx.to_string());
    let idx1_e = b.nat_lit((idx + 1).to_string());
    let nested_idx = b.app_many(sh_op1, &[bv2, bv0]);

    let t1 = mk_call(&mut b, a0_v, bv4, bv3, idx_e, 1);
    let (c8_e, c8_v) = mk_churn(&mut b, 8);
    // Different unused slots + depth-2 nested suspended index -> hits relocated `sharing.aged`!
    let t3 = mk_call(&mut b, a0_v, bv4, bv3, nested_idx, 90);
    // Changed distant `HIGH` slot `a0` -> MUST miss!
    let t4 = mk_call(&mut b, a0_v + 1, bv4, bv3, idx_e, 1);
    // Swapped `x` and `y` -> MUST miss!
    let t5 = mk_call(&mut b, a0_v, bv3, bv4, idx_e, 1);
    // Changed `idx` -> MUST miss!
    let t6 = mk_call(&mut b, a0_v, bv4, bv3, idx1_e, 1);

    let s1 = nat_add_expr(&mut b, t0, t1);
    let s2 = nat_add_expr(&mut b, s1, c8_e);
    let s3 = nat_add_expr(&mut b, s2, t3);
    let s4 = nat_add_expr(&mut b, s3, t4);
    let s5 = nat_add_expr(&mut b, s4, t5);
    let body = nat_add_expr(&mut b, s5, t6);

    // `let k_mid := shOp2 2 i_inner` (or `shOp2 i_inner i_inner` when using `Nat.add`):
    // inside `k_mid`'s RHS, `i_inner` is `bvar 0`!
    let k_mid_rhs = if use_sub_mul {
        b.app_many(sh_op2, &[l2, bv0])
    } else {
        b.app_many(sh_op2, &[bv0, bv0])
    };
    let k_mid_n = b.name("k_mid");
    let i_in_n = b.name("i_in");
    let n_out_n = b.name("n_out");
    let x_n = b.name("x");
    let y_n = b.name("y");

    let e0 = b.let_e(k_mid_n, nat, k_mid_rhs, body, false);
    let i_in_lit = b.nat_lit(i_inner.to_string());
    let e1 = b.let_e(i_in_n, nat, i_in_lit, e0, false);
    let n_out_lit = b.nat_lit(n_outer.to_string());
    let e2 = b.let_e(n_out_n, nat, n_out_lit, e1, false);
    let ey1 = b.nat_lit(y1.to_string());
    let ey2 = b.nat_lit(y2.to_string());
    let y_init = b.app_many(pp_mk, &[nat, nat, ey1, ey2]);
    let e3 = b.let_e(y_n, pair_ty, y_init, e2, false);
    let ex1 = b.nat_lit(x1.to_string());
    let ex2 = b.nat_lit(x2.to_string());
    let x_init = b.app_many(pp_mk, &[nat, nat, ex1, ex2]);
    let lhs = b.let_e(x_n, pair_ty, x_init, e3, false);

    let eval_many = |v0: u64, a1: u64, a2: u64, b1: u64, b2: u64, iv: u64| -> u64 {
        v0 + a1 + 2 * a2 + 4 * b1 + b2 + 3 * iv + cw_v
    };
    let expected = (warm_v + x1 + y1 + c10_v)
        + eval_many(a0_v, x1, x2, y1, y2, idx)
        + c8_v
        + eval_many(a0_v, x1, x2, y1, y2, idx)
        + eval_many(a0_v + 1, x1, x2, y1, y2, idx)
        + eval_many(a0_v, y1, y2, x1, x2, idx)
        + eval_many(a0_v, x1, x2, y1, y2, idx + 1);

    let rhs_val = if expect_accept {
        expected
    } else {
        expected + 1
    };
    let rhs = b.nat_lit(rhs_val.to_string());
    let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
    let thm = b.name(&format!("Fuzz.shareManyThm_{case_id}"));
    b.add_thm(thm, vec![], eq_ty, refl_val);

    GeneratedCase {
        family: "sharing_multi_arity_nested_index",
        expect_accept,
        summary: format!("arity={arity} sub_mul={use_sub_mul} idx={idx}, accept={expect_accept}"),
        doc: b.finish(),
    }
}

/// Family 12: Targets `dcca4a3` (`Nat.log2`), `499ccf0` (`mod 2^k` bit windows on `Big` &
/// `Cell::Inverted`), `182e0be` (shifted `times_word`), and `3abb8b1` (`compute/answers.rs`
/// branch-after-wide-force answer reuse + `ca1089f` nullary-flag tables).
fn gen_log2_mod_pow2_shifted_mul_and_answers(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);
    let has = |s: &str| prelude.names.contains_key(s);
    let expect_accept = rng.gen_bool(3, 4);

    let has_bits = has("Nat.shiftLeft")
        && has("Nat.shiftRight")
        && has("Nat.sub")
        && has("Nat.mod")
        && has("Nat.land")
        && has("Nat.xor")
        && has("Nat.mul");
    let has_log2 = has("Nat.log2") && has_bits;
    let has_answers = prelude.has_ite
        && has_bits
        && has("Nat.beq")
        && has("Bool")
        && has("Bool.true")
        && has("Bool.false");

    let mut choices = Vec::new();
    if has_log2 {
        choices.push(0usize);
    }
    if has_bits {
        choices.push(1);
        choices.push(2);
    }
    if has_answers {
        choices.push(3);
    }
    if choices.is_empty() {
        // Minimal embedded prelude fallback: exercise `Nat.rec` + `Nat.add`.
        let k = rng.gen_range_u64(1, 40);
        let ke = b.nat_lit(k.to_string());
        let lhs = nat_add_expr(&mut b, ke, ke);
        let rhs_v = if expect_accept { 2 * k } else { 2 * k + 1 };
        let rhs = b.nat_lit(rhs_v.to_string());
        let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
        let thm = b.name(&format!("Fuzz.bitsFallback_{case_id}"));
        b.add_thm(thm, vec![], eq_ty, refl_val);
        return GeneratedCase {
            family: "log2_mod_pow2_mul_answers",
            expect_accept,
            summary: format!("fallback k={k}, accept={expect_accept}"),
            doc: b.finish(),
        };
    }

    let pick = choices[rng.gen_range(choices.len())];
    match pick {
        0 => {
            // `dcca4a3`: `Nat.log2` on small boundaries, shifted `Big`, `Power`, `Ones`, `Inverted`.
            let log2 = b.cnst("Nat.log2", vec![]);
            let shl = b.cnst("Nat.shiftLeft", vec![]);
            let shr = b.cnst("Nat.shiftRight", vec![]);
            let sub = b.cnst("Nat.sub", vec![]);
            let xor = b.cnst("Nat.xor", vec![]);
            let one = b.nat_lit("1");

            let sub_pick = rng.gen_range(4);
            let (lhs, expected, tag): (u32, u64, String) = match sub_pick {
                0 => {
                    // Boundary small/medium naturals `0, 1, 2, 3, 2^k - 1, 2^k, 2^k + 1`.
                    let bits = [0u32, 1, 2, 30, 31, 63, 64, 65, 127, 128, 257];
                    let k = bits[rng.gen_range(bits.len())];
                    let delta = rng.gen_range(3); // 0: -1, 1: exact, 2: +1
                    let ke = b.nat_lit(k.to_string());
                    let p = b.app_many(shl, &[one, ke]);
                    let (arg, ans) = match delta {
                        0 if k > 0 => (b.app_many(sub, &[p, one]), u64::from(k - 1)),
                        0 => (b.nat_lit("0"), 0),
                        1 => (p, u64::from(k)),
                        _ => (nat_add_expr(&mut b, p, one), u64::from(k)),
                    };
                    (
                        b.app(log2, arg),
                        ans,
                        format!("log2_boundary k={k} d={delta}"),
                    )
                }
                1 => {
                    // `Cell::Power(4096)` & `Cell::Ones(4096)` (large compact representations!).
                    let k = if rng.gen_bool(1, 2) { 4096u32 } else { 4123 };
                    let ke = b.nat_lit(k.to_string());
                    let pow = b.app_many(shl, &[one, ke]);
                    let ones = b.app_many(sub, &[pow, one]);
                    let l1_e = b.app(log2, pow);
                    let l2_e = b.app(log2, ones);
                    (
                        nat_add_expr(&mut b, l1_e, l2_e),
                        u64::from(k) + u64::from(k - 1),
                        format!("log2_power_ones k={k}"),
                    )
                }
                2 => {
                    // `Cell::Inverted` and `Cell::Shifted(Inverted)`!
                    // `((2^4096 - 1) ^ (2^4096 - 1)) = 0 -> log2 = 0`,
                    // `(((2^4096 - 1) ^ ((2^4096 - 1) >> 200)) >> s)` has top bit at `4095 - s`!
                    let s = [0u32, 1, 63, 64, 131][rng.gen_range(5)];
                    let k4096 = b.nat_lit("4096");
                    let k200 = b.nat_lit("200");
                    let se = b.nat_lit(s.to_string());
                    let pow = b.app_many(shl, &[one, k4096]);
                    let ones = b.app_many(sub, &[pow, one]);
                    let zero_inv = b.app_many(xor, &[ones, ones]);
                    let lo_part = b.app_many(shr, &[ones, k200]);
                    let inv = b.app_many(xor, &[ones, lo_part]);
                    let sh_inv = b.app_many(shr, &[inv, se]);
                    let l_zero = b.app(log2, zero_inv);
                    let l_inv = b.app(log2, sh_inv);
                    (
                        nat_add_expr(&mut b, l_zero, l_inv),
                        u64::from(4095 - s),
                        format!("log2_inverted s={s}"),
                    )
                }
                _ => {
                    // `Cell::Shifted(Big, s)` with top bit shifted across word boundary.
                    let shift = [1u32, 31, 63, 64, 65, 191][rng.gen_range(6)];
                    let base_k = 300u32 + rng.gen_range(120) as u32;
                    let ke = b.nat_lit(base_k.to_string());
                    let se = b.nat_lit(shift.to_string());
                    let p = b.app_many(shl, &[one, ke]);
                    let extra = b.nat_lit(rng.gen_range_u64(1, 5000).to_string());
                    let big = nat_add_expr(&mut b, p, extra);
                    let shifted = b.app_many(shr, &[big, se]);
                    (
                        b.app(log2, shifted),
                        u64::from(base_k - shift),
                        format!("log2_shifted k={base_k} s={shift}"),
                    )
                }
            };

            let rhs_v = if expect_accept {
                expected
            } else {
                expected + 1
            };
            let rhs = b.nat_lit(rhs_v.to_string());
            let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
            let thm = b.name(&format!("Fuzz.log2_{case_id}"));
            b.add_thm(thm, vec![], eq_ty, refl_val);
            GeneratedCase {
                family: "log2_mod_pow2_mul_answers",
                expect_accept,
                summary: format!("{tag}, accept={expect_accept}"),
                doc: b.finish(),
            }
        }
        1 => {
            // `499ccf0`: `(val >> s) % 2^k == (val >> s) & (2^k - 1)` on both dense `Big` and
            // `Cell::Inverted`, plus non-power-of-two `2^k + 1` and `% 0` boundary checks!
            let shl = b.cnst("Nat.shiftLeft", vec![]);
            let shr = b.cnst("Nat.shiftRight", vec![]);
            let sub = b.cnst("Nat.sub", vec![]);
            let rmod = b.cnst("Nat.mod", vec![]);
            let land = b.cnst("Nat.land", vec![]);
            let xor = b.cnst("Nat.xor", vec![]);
            let one = b.nat_lit("1");

            let shifts = [0u32, 1, 63, 64, 65, 131, 2050];
            let ks = [0u32, 1, 31, 63, 64, 65, 128, 129, 4096];
            let s = shifts[rng.gen_range(shifts.len())];
            let k = ks[rng.gen_range(ks.len())];
            let inverted = rng.gen_bool(1, 2);

            let k4096 = b.nat_lit("4096");
            let k2050 = b.nat_lit("2050");
            let seed_a = b.nat_lit(rng.gen_range_u64(1, 1_000_000).to_string());
            let seed_b = b.nat_lit(rng.gen_range_u64(1, 1_000_000).to_string());
            let pow4096 = b.app_many(shl, &[one, k4096]);
            let ones4096 = b.app_many(sub, &[pow4096, one]);
            let big_hi = b.app_many(shl, &[seed_a, k2050]);
            let base_big = nat_add_expr(&mut b, big_hi, seed_b);
            let val = if inverted {
                b.app_many(xor, &[ones4096, base_big])
            } else {
                nat_add_expr(&mut b, pow4096, base_big)
            };

            let se = b.nat_lit(s.to_string());
            let ke = b.nat_lit(k.to_string());
            let shifted = b.app_many(shr, &[val, se]);
            let pow_k = b.app_many(shl, &[one, ke]);
            let mask_k = b.app_many(sub, &[pow_k, one]);
            let lhs = b.app_many(rmod, &[shifted, pow_k]);
            let base_rhs = b.app_many(land, &[shifted, mask_k]);
            let rhs = if expect_accept {
                base_rhs
            } else {
                nat_succ_expr(&mut b, base_rhs)
            };
            let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
            let thm = b.name(&format!("Fuzz.modPow2_{case_id}"));
            b.add_thm(thm, vec![], eq_ty, refl_val);
            GeneratedCase {
                family: "log2_mod_pow2_mul_answers",
                expect_accept,
                summary: format!("mod_pow2 inv={inverted} s={s} k={k}, accept={expect_accept}"),
                doc: b.finish(),
            }
        }
        2 => {
            // `182e0be`: shifted single-word multiplication `(x >> s) * w == w * (x >> s)`
            // with `bit_len(x >> s) >= 2048` and boundary `Word` factors (up to `u64::MAX`)!
            let shl = b.cnst("Nat.shiftLeft", vec![]);
            let shr = b.cnst("Nat.shiftRight", vec![]);
            let mul = b.cnst("Nat.mul", vec![]);
            let shifts = [0u32, 1, 63, 64, 65, 131];
            let s = shifts[rng.gen_range(shifts.len())];
            let factors = ["2", "3", "65537", "4294967295", "18446744073709551615"];
            let f_str = factors[rng.gen_range(factors.len())];
            let a_v = rng.gen_range_u64(1, 100_000);
            let b_v = rng.gen_range_u64(1, 100_000);
            let k2200 = b.nat_lit("2200");
            let ae = b.nat_lit(a_v.to_string());
            let be = b.nat_lit(b_v.to_string());
            let fe = b.nat_lit(f_str);
            let se = b.nat_lit(s.to_string());
            let x_hi = b.app_many(shl, &[ae, k2200]);
            let x = nat_add_expr(&mut b, x_hi, be);
            let xs = b.app_many(shr, &[x, se]);
            // Compare `(xs * f)` vs `(f * xs)` AND also verify distributive `(xs * (f - 1)) + xs`!
            let lhs = b.app_many(mul, &[xs, fe]);
            let base_rhs = if rng.gen_bool(1, 2) {
                b.app_many(mul, &[fe, xs])
            } else {
                let sub = b.cnst("Nat.sub", vec![]);
                let one = b.nat_lit("1");
                let fm1 = b.app_many(sub, &[fe, one]);
                let p = b.app_many(mul, &[xs, fm1]);
                nat_add_expr(&mut b, p, xs)
            };
            let rhs = if expect_accept {
                base_rhs
            } else {
                nat_succ_expr(&mut b, base_rhs)
            };
            let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
            let thm = b.name(&format!("Fuzz.shiftMul_{case_id}"));
            b.add_thm(thm, vec![], eq_ty, refl_val);
            GeneratedCase {
                family: "log2_mod_pow2_mul_answers",
                expect_accept,
                summary: format!("shifted_mul s={s} w={f_str}, accept={expect_accept}"),
                doc: b.finish(),
            }
        }
        _ => {
            // `3abb8b1` (`compute/answers.rs`) + `ca1089f` (nullary-flag table):
            // Monomorphic `fAns (x y : Nat) : Nat :=
            //   ite (Nat.beq y 0) (x + 1) (((y % 256) + ((y >> 512) % 256)) + x + churn(4))`
            // Called with a >=64-byte wide `y`, then GC, then reconstructed identical wide `y'`
            // (`((y << 129) >> 129) % 2^2048`) to trigger `branch_answer()`, plus different `x`,
            // flipped high bit `y + 2^512`, and `y = 0`!
            let shl = b.cnst("Nat.shiftLeft", vec![]);
            let shr = b.cnst("Nat.shiftRight", vec![]);
            let rmod = b.cnst("Nat.mod", vec![]);
            let beq = b.cnst("Nat.beq", vec![]);
            let ite = b.cnst("ite", vec![l1]);
            let bool_ty = b.cnst("Bool", vec![]);
            let b_true = b.cnst("Bool.true", vec![]);
            let b_false = b.cnst("Bool.false", vec![]);
            let eq_c = b.cnst("Eq", vec![l1]);
            let dec_t = b.cnst("Decidable.isTrue", vec![]);
            let dec_f = b.cnst("Decidable.isFalse", vec![]);
            let eq_refl = b.cnst("Eq.refl", vec![l1]);

            // Build `decEqTrue (c : Bool) : Decidable (Eq Bool c Bool.true)` via `Bool.rec`
            // (using `Bool.rec` so it needs NO `instDecidableEqBool` in prelude!).
            let has_bool_rec = has("Bool.rec") && has("False");
            if !has_bool_rec {
                // Fallback if `Bool.rec`/`False` missing: test simple `mod 2^k`.
                let one = b.nat_lit("1");
                let k100 = b.nat_lit("100");
                let p = b.app_many(shl, &[one, k100]);
                let lhs = b.app_many(rmod, &[p, p]);
                let rhs = b.nat_lit(if expect_accept { "0" } else { "1" });
                let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
                let thm = b.name(&format!("Fuzz.ansFallback_{case_id}"));
                b.add_thm(thm, vec![], eq_ty, refl_val);
                return GeneratedCase {
                    family: "log2_mod_pow2_mul_answers",
                    expect_accept,
                    summary: format!("answers_fallback accept={expect_accept}"),
                    doc: b.finish(),
                };
            }

            let c_n = b.name("c");
            let h_n = b.name("h");
            let bv0 = b.bvar(0);
            let bv1 = b.bvar(1);
            let dec_ty_c = b.cnst("Decidable", vec![]);
            let eq_c_true = b.app_many(eq_c, &[bool_ty, bv0, b_true]);
            let dec_motive_body = b.app(dec_ty_c, eq_c_true);
            let dec_motive = b.lam(c_n, bool_ty, dec_motive_body, BinderInfo::Default);
            // Proof of `Eq Bool Bool.false Bool.true -> False`:
            // `Bool.rec.{0} (fun b => Bool.rec.{1} (fun _ => Prop) False True b)`?
            // Simpler: `fun (h : Eq Bool Bool.false Bool.true) =>
            //   Eq.rec.{0, 1} Bool Bool.false (fun b _ => Bool.rec.{1} (fun _ => Prop) PUnit False b) PUnit.unit Bool.true h`?
            // Wait: `PUnit : Sort 1` is `Type`, not `Prop`! Use `Eq Nat 0 0` (True in Prop) vs `False`!
            let prop = b.sort(0);
            let false_c = b.cnst("False", vec![]);
            let zero = b.nat_lit("0");
            let true_prop = b.app_many(eq_c, &[nat, zero, zero]);
            let true_proof = b.app_many(eq_refl, &[nat, zero]);
            let bool_rec1 = b.cnst("Bool.rec", vec![l1]);
            let b_motive_prop = b.lam(c_n, bool_ty, prop, BinderInfo::Default);
            let eq_f_t = b.app_many(eq_c, &[bool_ty, b_false, b_true]);
            let eq_t_t = b.app_many(eq_c, &[bool_ty, b_true, b_true]);
            let eq_rec_01 = b.cnst("Eq.rec", vec![0, l1]);
            // `fun (b : Bool) (_ : Eq Bool Bool.false b) => Bool.rec.{1} (fun _ => Prop) (0=0) False b`
            let b_is_false_prop = b.app_many(bool_rec1, &[b_motive_prop, true_prop, false_c, bv1]);
            let eq_f_bv0 = b.app_many(eq_c, &[bool_ty, b_false, bv0]);
            let eq_motive_inner = b.lam(h_n, eq_f_bv0, b_is_false_prop, BinderInfo::Default);
            let eq_motive = b.lam(c_n, bool_ty, eq_motive_inner, BinderInfo::Default);
            let absurd_body = b.app_many(
                eq_rec_01,
                &[bool_ty, b_false, eq_motive, true_proof, b_true, bv0],
            );
            let not_f_eq_t = b.lam(h_n, eq_f_t, absurd_body, BinderInfo::Default);
            let false_dec = b.app_many(dec_f, &[eq_f_t, not_f_eq_t]);
            let refl_true = b.app_many(eq_refl, &[bool_ty, b_true]);
            let true_dec = b.app_many(dec_t, &[eq_t_t, refl_true]);
            let dec_body = b.app_many(bool_rec1, &[dec_motive, false_dec, true_dec, bv0]);
            let dec_val = b.lam(c_n, bool_ty, dec_body, BinderInfo::Default);
            let dec_fn_ty = b.forall_e(c_n, bool_ty, dec_motive_body, BinderInfo::Default);
            let dec_name = b.name(&format!("Fuzz.decTrue_{case_id}"));
            b.add_def(dec_name, vec![], dec_fn_ty, dec_val, Hints::Regular(1));
            let dec_c = b.cnst_id(dec_name, vec![]);

            // Churn helper inside `fAns`
            let n_n = b.name("n");
            let k_n = b.name("k");
            let ih_n = b.name("ih");
            let one = b.nat_lit("1");
            let motive = b.lam(n_n, nat, nat, BinderInfo::Default);
            let ih_k = nat_add_expr(&mut b, bv0, bv1);
            let step_body = nat_add_expr(&mut b, ih_k, one);
            let step1 = b.lam(ih_n, nat, step_body, BinderInfo::Default);
            let step = b.lam(k_n, nat, step1, BinderInfo::Default);
            let nat_rec = b.cnst("Nat.rec", vec![l1]);
            let k4 = b.nat_lit("4");
            let cw4_e = b.app_many(nat_rec, &[motive, one, step, k4]);
            let cw4_v: u64 = 1 + 4 * 5 / 2;

            // `fAns (x y : Nat) : Nat :=
            //   ite (Nat.beq y 0 = Bool.true) (x + 1) (((y % 256) + ((y >> 512) % 256)) + x + churn(4))`
            let x_n = b.name("x");
            let y_n = b.name("y");
            let k256 = b.nat_lit("256");
            let k512 = b.nat_lit("512");
            let cond_b = b.app_many(beq, &[bv0, zero]);
            let cond_prop = b.app_many(eq_c, &[bool_ty, cond_b, b_true]);
            let cond_dec = b.app(dec_c, cond_b);
            let yes_br = nat_add_expr(&mut b, bv1, one);
            let y_lo_m = b.app_many(rmod, &[bv0, k256]);
            let y_hi_sh = b.app_many(shr, &[bv0, k512]);
            let y_hi_m = b.app_many(rmod, &[y_hi_sh, k256]);
            let y_obs = nat_add_expr(&mut b, y_lo_m, y_hi_m);
            let y_obs_x = nat_add_expr(&mut b, y_obs, bv1);
            let no_br = nat_add_expr(&mut b, y_obs_x, cw4_e);
            let f_body = b.app_many(ite, &[nat, cond_prop, cond_dec, yes_br, no_br]);
            let f_l1 = b.lam(y_n, nat, f_body, BinderInfo::Default);
            let f_val = b.lam(x_n, nat, f_l1, BinderInfo::Default);
            let nat_to_nat = b.forall_e(y_n, nat, nat, BinderInfo::Default);
            let f_ty = b.forall_e(x_n, nat, nat_to_nat, BinderInfo::Default);
            let f_name = b.name(&format!("Fuzz.ansFn_{case_id}"));
            b.add_def(f_name, vec![], f_ty, f_val, Hints::Regular(2));
            let f_c = b.cnst_id(f_name, vec![]);

            // Wide `y = (a << 1024) + (mid << 512) + lo` (>= 128 bytes, inside `ready_words` 64..128KiB!)
            let x0 = rng.gen_range_u64(1, 20);
            let a_hi = rng.gen_range_u64(1, 50);
            let mid_v = rng.gen_range_u64(1, 200);
            let lo_v = rng.gen_range_u64(1, 200);
            let k1024 = b.nat_lit("1024");
            let k129 = b.nat_lit("129");
            let k2048 = b.nat_lit("2048");
            let ae = b.nat_lit(a_hi.to_string());
            let me = b.nat_lit(mid_v.to_string());
            let loe = b.nat_lit(lo_v.to_string());
            let p1024 = b.app_many(shl, &[ae, k1024]);
            let p512 = b.app_many(shl, &[me, k512]);
            let p_hi = nat_add_expr(&mut b, p1024, p512);
            let y_wide = nat_add_expr(&mut b, p_hi, loe);

            // Reconstructed equal wide value (distinct heap cell after GC, exercises `branch_answer`!)
            let y_pad = b.app_many(shl, &[bv0, k129]);
            let y_unpad = b.app_many(shr, &[y_pad, k129]);
            let pow2048 = b.app_many(shl, &[one, k2048]);
            let y_eq = b.app_many(rmod, &[y_unpad, pow2048]);
            // Different high bit `y + 2^512` (changes `(y >> 512) % 256` -> MUST MISS!)
            let delta512 = b.app_many(shl, &[one, k512]);
            let y_diff = nat_add_expr(&mut b, bv0, delta512);

            let x0_e = b.nat_lit(x0.to_string());
            let x1_e = b.nat_lit((x0 + 1).to_string());
            let k10 = b.nat_lit("10");
            let c10_e = b.app_many(nat_rec, &[motive, one, step, k10]);
            let c10_v: u64 = 1 + 10 * 11 / 2;

            let t1 = b.app_many(f_c, &[x0_e, bv0]);
            let t2 = b.app_many(f_c, &[x0_e, y_eq]); // HIT in `answers.rs`!
            let t3 = b.app_many(f_c, &[x1_e, bv0]); // Different `x` -> MISS!
            let t4 = b.app_many(f_c, &[x0_e, y_diff]); // Flipped bit 512 -> MISS!
            let t5 = b.app_many(f_c, &[x0_e, zero]); // `y == 0` true branch!

            let s1 = nat_add_expr(&mut b, t1, c10_e);
            let s2 = nat_add_expr(&mut b, s1, t2);
            let s3 = nat_add_expr(&mut b, s2, t3);
            let s4 = nat_add_expr(&mut b, s3, t4);
            let body = nat_add_expr(&mut b, s4, t5);
            let lhs = b.let_e(y_n, nat, y_wide, body, false);

            let ans_same = (lo_v % 256) + (mid_v % 256) + x0 + cw4_v;
            let ans_x1 = (lo_v % 256) + (mid_v % 256) + (x0 + 1) + cw4_v;
            let ans_diff = (lo_v % 256) + ((mid_v + 1) % 256) + x0 + cw4_v;
            let ans_zero = x0 + 1;
            let expected = ans_same + c10_v + ans_same + ans_x1 + ans_diff + ans_zero;
            let rhs_v = if expect_accept {
                expected
            } else {
                expected + 1
            };
            let rhs = b.nat_lit(rhs_v.to_string());
            let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, lhs, rhs);
            let thm = b.name(&format!("Fuzz.answers_{case_id}"));
            b.add_thm(thm, vec![], eq_ty, refl_val);
            GeneratedCase {
                family: "log2_mod_pow2_mul_answers",
                expect_accept,
                summary: format!("branch_answers x0={x0} mid={mid_v}, accept={expect_accept}"),
                doc: b.finish(),
            }
        }
    }
}

/// Family 13: Targets `7dbc9fb` (reconstructed 0-param constructor & closed inductive casts in
/// `Eq.rec`), `b7c0522` (open arithmetic with unused free local variable probed against a literal),
/// `da40a09` (projection wrapper congruence), and `bbcbd3f` (open `Nat.rec` fold comparison).
fn gen_cast_ctor_and_open_unused_local(
    prelude: &PreludeCapabilities,
    rng: &mut Rng,
    case_id: u64,
) -> GeneratedCase {
    let mut b = ExportBuilder::from_doc(prelude.doc.clone());
    let l1 = b.level_succ(0);
    let nat = nat_expr(&mut b);
    let expect_accept = rng.gen_bool(3, 4);

    let pick = rng.gen_range(3);
    match pick {
        0 => {
            // `7dbc9fb`: 0-param inductive `PairN` reconstructed across an `Eq.rec` cast!
            let type0 = b.sort(l1);
            let pair_n = b.name(&format!("Fuzz.PairN_{case_id}"));
            let mk_n = b.name(&format!("Fuzz.PairN_{case_id}.mk"));
            let rec_n = b.name(&format!("Fuzz.PairN_{case_id}.rec"));
            let pair_c = b.cnst_id(pair_n, vec![]);
            let a_n = b.name("a");
            let b_n = b.name("b");
            let p_n = b.name("p");
            let m_n = b.name("m");
            let f_n = b.name("f");
            let u_n = b.name("u");
            let u_lv = b.level_param(u_n);
            let sort_u = b.sort(u_lv);

            // `mk : Nat -> Nat -> PairN`
            let mk_t1 = b.forall_e(b_n, nat, pair_c, BinderInfo::Default);
            let mk_ty = b.forall_e(a_n, nat, mk_t1, BinderInfo::Default);

            // `rec.{u} : (m : PairN -> Sort u) -> ((a b : Nat) -> m (mk a b)) -> (p : PairN) -> m p`
            let mk_c = b.cnst_id(mk_n, vec![]);
            let bv0 = b.bvar(0);
            let bv1 = b.bvar(1);
            let bv2 = b.bvar(2);
            let m_ty = b.forall_e(p_n, pair_c, sort_u, BinderInfo::Default);
            let mk_ab = b.app_many(mk_c, &[bv1, bv0]);
            let m_mk_ab = b.app(bv2, mk_ab);
            let minor_t1 = b.forall_e(b_n, nat, m_mk_ab, BinderInfo::Default);
            let minor_ty = b.forall_e(a_n, nat, minor_t1, BinderInfo::Default);
            let m_p = b.app(bv2, bv0);
            let rec_t2 = b.forall_e(p_n, pair_c, m_p, BinderInfo::Default);
            let rec_t1 = b.forall_e(f_n, minor_ty, rec_t2, BinderInfo::Default);
            let rec_ty = b.forall_e(m_n, m_ty, rec_t1, BinderInfo::Implicit);

            // Recursor rule RHS: `fun (m : ...) (f : ...) (a : Nat) (b : Nat) => f a b`
            let f_ab = b.app_many(bv2, &[bv1, bv0]);
            let r3 = b.lam(b_n, nat, f_ab, BinderInfo::Default);
            let r2 = b.lam(a_n, nat, r3, BinderInfo::Default);
            let r1 = b.lam(f_n, minor_ty, r2, BinderInfo::Default);
            let r_rhs = b.lam(m_n, m_ty, r1, BinderInfo::Implicit);

            b.add_inductive(InductiveDecl {
                types: vec![InductType {
                    name: pair_n,
                    level_params: vec![],
                    ty: type0,
                    num_params: 0,
                    num_indices: 0,
                    all: vec![pair_n],
                    ctors: vec![mk_n],
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }],
                ctors: vec![CtorDecl {
                    name: mk_n,
                    level_params: vec![],
                    ty: mk_ty,
                    induct: pair_n,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 2,
                    is_unsafe: false,
                }],
                recs: vec![RecDecl {
                    name: rec_n,
                    level_params: vec![u_n],
                    ty: rec_ty,
                    all: vec![pair_n],
                    num_params: 0,
                    num_indices: 0,
                    num_motives: 1,
                    num_minors: 1,
                    rules: vec![RecRule {
                        ctor: mk_n,
                        nfields: 2,
                        rhs: r_rhs,
                    }],
                    k: false,
                    is_unsafe: false,
                }],
            });

            // `rebuild (p : PairN) : PairN := PairN.rec.{1} (fun _ => PairN) (fun a b => mk a b) p`
            let rec_1 = b.cnst_id(rec_n, vec![l1]);
            let mot_p = b.lam(p_n, pair_c, pair_c, BinderInfo::Default);
            let id_mk = b.app_many(mk_c, &[bv1, bv0]);
            let id_minor1 = b.lam(b_n, nat, id_mk, BinderInfo::Default);
            let id_minor = b.lam(a_n, nat, id_minor1, BinderInfo::Default);
            let reb_body = b.app_many(rec_1, &[mot_p, id_minor, bv0]);
            let reb_val = b.lam(p_n, pair_c, reb_body, BinderInfo::Default);
            let reb_ty = b.forall_e(p_n, pair_c, pair_c, BinderInfo::Default);
            let reb_name = b.name(&format!("Fuzz.rebuild_{case_id}"));
            b.add_def(reb_name, vec![], reb_ty, reb_val, Hints::Regular(1));
            let reb_c = b.cnst_id(reb_name, vec![]);

            let n1 = rng.gen_range_u64(1, 30);
            let mut n2 = rng.gen_range_u64(1, 30);
            if n2 == n1 {
                n2 += 1;
            }
            let e1 = b.nat_lit(n1.to_string());
            let e2 = b.nat_lit(n2.to_string());
            let val_a = b.app_many(mk_c, &[e1, e2]);
            let val_b = b.app(reb_c, val_a);

            // Cast `42 : Nat` along `Eq.refl PairN val_a : Eq PairN val_a val_b` via `Eq.rec.{1, 1}`!
            let eq_c = b.cnst("Eq", vec![l1]);
            let eq_refl = b.cnst("Eq.refl", vec![l1]);
            let eq_rec = b.cnst("Eq.rec", vec![l1, l1]);
            let h_n = b.name("h");
            let eq_a_p = b.app_many(eq_c, &[pair_c, val_a, bv0]);
            let cast_mot1 = b.lam(h_n, eq_a_p, nat, BinderInfo::Default);
            let cast_mot = b.lam(p_n, pair_c, cast_mot1, BinderInfo::Default);
            let k42 = b.nat_lit("42");
            let pf = b.app_many(eq_refl, &[pair_c, val_a]);
            let cast_val = b.app_many(eq_rec, &[pair_c, val_a, cast_mot, k42, val_b, pf]);

            let rhs_v = if expect_accept { 42u64 } else { 43 };
            let rhs = b.nat_lit(rhs_v.to_string());
            let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat, cast_val, rhs);
            let thm = b.name(&format!("Fuzz.castCtor_{case_id}"));
            b.add_thm(thm, vec![], eq_ty, refl_val);
            GeneratedCase {
                family: "cast_ctor_open_unused_local",
                expect_accept,
                summary: format!("cast_ctor n1={n1} n2={n2}, accept={expect_accept}"),
                doc: b.finish(),
            }
        }
        1 => {
            // `b7c0522`: open arithmetic where `x : Nat` sits in an unused `PProd` field,
            // compared against a concrete literal `Small(k1 + k2)` (plus negative probe that
            // actually projects the `x` field and MUST be rejected!).
            let pp_mk = b.cnst("PProd.mk", vec![l1, l1]);
            let pprod_n = b.name("PProd");
            let x_n = b.name("x");
            let bv0 = b.bvar(0);

            let k1 = rng.gen_range_u64(1, 50);
            let k2 = rng.gen_range_u64(1, 50);
            let e1 = b.nat_lit(k1.to_string());
            let e2 = b.nat_lit(k2.to_string());
            let pair = b.app_many(pp_mk, &[nat, nat, e1, bv0]);
            let use_unused_local = expect_accept || rng.gen_bool(1, 2);
            let field_idx = if use_unused_local { 0 } else { 1 };
            let proj = b.proj(pprod_n, field_idx, pair);
            let lhs_body = nat_add_expr(&mut b, proj, e2);
            let rhs_val = if !expect_accept && use_unused_local {
                k1 + k2 + 1
            } else {
                k1 + k2
            };
            let rhs_body = b.nat_lit(rhs_val.to_string());
            let lhs = b.lam(x_n, nat, lhs_body, BinderInfo::Default);
            let rhs = b.lam(x_n, nat, rhs_body, BinderInfo::Default);
            let fn_ty = b.forall_e(x_n, nat, nat, BinderInfo::Default);
            let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, fn_ty, lhs, rhs);
            let thm = b.name(&format!("Fuzz.openUnused_{case_id}"));
            b.add_thm(thm, vec![], eq_ty, refl_val);
            GeneratedCase {
                family: "cast_ctor_open_unused_local",
                expect_accept,
                summary: format!(
                    "open_unused_local field={field_idx} k1={k1} k2={k2}, accept={expect_accept}"
                ),
                doc: b.finish(),
            }
        }
        _ => {
            // `da40a09` + `bbcbd3f`: nested projection wrapper congruence + open `Nat.rec` fold
            // comparison under an open lambda!
            let pp_mk = b.cnst("PProd.mk", vec![l1, l1]);
            let pprod_n = b.name("PProd");
            let x_n = b.name("x");
            let y_n = b.name("y");
            let z_n = b.name("z");
            let bv0 = b.bvar(0);
            let bv1 = b.bvar(1);
            let nat_to_nat = b.forall_e(x_n, nat, nat, BinderInfo::Default);

            // Two identity wrappers `wrap1`, `wrap2 : Nat -> Nat`
            let id_lam = b.lam(x_n, nat, bv0, BinderInfo::Default);
            let w1_n = b.name(&format!("Fuzz.wrap1_{case_id}"));
            let w2_n = b.name(&format!("Fuzz.wrap2_{case_id}"));
            b.add_def(w1_n, vec![], nat_to_nat, id_lam, Hints::Regular(1));
            b.add_def(w2_n, vec![], nat_to_nat, id_lam, Hints::Regular(2));
            let w1_c = b.cnst_id(w1_n, vec![]);
            let w2_c = b.cnst_id(w2_n, vec![]);

            // `Nat.rec` fold with open base `x`, count `c`, let-wrapped step vs plain step,
            // wrapped inside `PProd.mk` and projected through `wrap2 (wrap1 (PProd.fst ...))`!
            let c = rng.gen_range_u64(4, 16);
            let ce = b.nat_lit(c.to_string());
            let ce_let = b.let_e(z_n, nat, ce, bv0, false);
            let motive = b.lam(y_n, nat, nat, BinderInfo::Default);
            let add_01 = nat_add_expr(&mut b, bv0, bv1);
            let step_plain1 = b.lam(y_n, nat, add_01, BinderInfo::Default);
            let step_plain = b.lam(x_n, nat, step_plain1, BinderInfo::Default);
            let bv2 = b.bvar(2);
            let add_02 = nat_add_expr(&mut b, bv0, bv2);
            let step_let_body = b.let_e(z_n, nat, bv0, add_02, false);
            let step_let1 = b.lam(y_n, nat, step_let_body, BinderInfo::Default);
            let step_let = b.lam(x_n, nat, step_let1, BinderInfo::Default);
            let step_bad1 = b.lam(y_n, nat, bv0, BinderInfo::Default);
            let step_bad = b.lam(x_n, nat, step_bad1, BinderInfo::Default);
            let nat_rec = b.cnst("Nat.rec", vec![l1]);
            let fold_l = b.app_many(nat_rec, &[motive, bv0, step_plain, ce]);
            let fold_r = b.app_many(
                nat_rec,
                &[
                    motive,
                    bv0,
                    if expect_accept { step_let } else { step_bad },
                    ce_let,
                ],
            );
            let pair_l = b.app_many(pp_mk, &[nat, nat, fold_l, bv0]);
            let pair_r = b.app_many(pp_mk, &[nat, nat, fold_r, bv0]);
            let proj_l = b.proj(pprod_n, 0, pair_l);
            let proj_r = b.proj(pprod_n, 0, pair_r);
            let w1_proj_l = b.app(w1_c, proj_l);
            let w_proj_l = b.app(w2_c, w1_proj_l);

            let lhs = b.lam(x_n, nat, w_proj_l, BinderInfo::Default);
            let rhs = b.lam(x_n, nat, proj_r, BinderInfo::Default);
            let (eq_ty, refl_val) = mk_eq_and_refl(&mut b, l1, nat_to_nat, lhs, rhs);
            let thm = b.name(&format!("Fuzz.wrapFold_{case_id}"));
            b.add_thm(thm, vec![], eq_ty, refl_val);
            GeneratedCase {
                family: "cast_ctor_open_unused_local",
                expect_accept,
                summary: format!("wrap_proj_fold c={c}, accept={expect_accept}"),
                doc: b.finish(),
            }
        }
    }
}
