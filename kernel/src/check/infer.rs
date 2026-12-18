use super::*;

impl Check<'_> {
    pub(super) fn declaration(&mut self, d: Decl) -> R<()> {
        // Disjoint declarations can use the same canonical universe variables.
        // Keep the source names for structural rules that mention them directly.
        let ctx = if matches!(d.kind, Kind::Quot(..)) {
            self.fresh(d).1
        } else if d.params == 0 {
            0
        } else {
            let mut xs: SmallVec<[U; 4]> = SmallVec::new();
            for i in 1..=self.p.lists.get(d.params).len() {
                xs.push(self.h.levels.param(i as u32))
            }
            let args = self.h.levels.lists.intern(&xs);
            self.root(d.params, args)
        };
        let ty = self.eval(d.ty, ctx)?;
        let level = self.sort(ty)?;
        match d.kind {
            Kind::Axiom => {}
            Kind::Thm(e) | Kind::Def { rhs: e, .. } | Kind::Opaque(e) => {
                if matches!(d.kind, Kind::Thm(_)) {
                    require!(level == 0, "theorem type is not a proposition")
                }
                let rhs = self.eval(e, ctx)?;
                self.check(rhs, ty)?;
            }
            Kind::Quot(k) => self.quotient(d, k, ty)?,
            _ => invalid!("orphaned structural declaration"),
        }
        Ok(())
    }
    pub(super) fn sort(&mut self, t: V) -> R<U> {
        let ty = self.infer(t)?;
        if let Sort(l) = self.node(ty) {
            return Ok(l);
        }
        let w = self.whnf(ty)?;
        match self.node(w) {
            Sort(l) => Ok(l),
            _ => invalid!(
                "expected a type, got {} : {}",
                self.describe(t, 4),
                self.describe(w, 4)
            ),
        }
    }
    // During conversion the compared terms are already well typed. In
    // particular, don't recursively type-check the discarded arguments of
    // a redex merely to tell if its result is a proof. This cache never
    // supplies the type checker with evidence of well-typedness.
    pub(super) fn known_type(&mut self, v: V) -> R<V> {
        let ty = self.h.memo[v as usize].ty;
        if ty != 0 {
            return Ok(ty & !ABS);
        }
        self.start()?;
        let t = match self.node(v) {
            Local(_, ty) | LetDef(ty, _) => ty,
            Sort(l) => {
                let up = self.h.levels.succ(l);
                self.v(Sort(up))
            }
            Const(n, us) => self.const_type(n, us)?,
            App(..) => self.infer_app::<false>(v)?,
            Pi(d, s) => {
                let x = self.eigen(d, self.top(v));
                let b = self.inst(s, x)?;
                let u = self.known_sort(d)?;
                let w = self.known_sort(b)?;
                let level = self.h.levels.imax(u, w);
                self.v(Sort(level))
            }
            Lam(d, s) => {
                let x = self.eigen(d, self.top(v));
                let b = self.inst(s, x)?;
                let ty = self.known_type(b)?;
                self.abstract_pi(x, ty)
            }
            Let(def, s) => {
                let b = self.inst(s, self.let_def(def).1)?;
                self.known_type(b)?
            }
            Proj(n, i, x) => self.project_type(n, i, x, true)?,
            Small(_) | Big(_) => self.v(Const(self.prim.nat, 0)),
            Str(_) => self.v(Const(self.prim.string, 0)),
        };
        self.depth -= 1;
        // The high bit marks a type computed only for conversion purposes.
        // It can never bypass checking any part of a declaration.
        self.h.memo[v as usize].ty = t | ABS;
        Ok(t)
    }
    fn known_sort(&mut self, v: V) -> R<U> {
        let t = self.known_type(v)?;
        if let Sort(l) = self.node(t) {
            return Ok(l);
        }
        let t = self.whnf(t)?;
        let Sort(l) = self.node(t) else {
            invalid!("expected a sort")
        };
        Ok(l)
    }
    pub(super) fn prop(&mut self, t: V) -> R<bool> {
        // A stuck non-sort is not evidence for a data type (lean-0008).
        // Levels::max/imax fold every level normalizing to zero to ID 0.
        Ok(self.known_sort(t)? == 0)
    }
    pub(super) fn check(&mut self, v: V, t: V) -> R<()> {
        let known = self.h.memo[v as usize].ty;
        if t == known {
            return Ok(());
        }
        if !matches!(known, 1..ABS) {
            if matches!(self.node(v), Lam(..) | Let(..))
                && let Some(&prev) = self.h.checked_binders.get(&v)
            {
                if self.eq(prev, t)? {
                    return Ok(());
                }
                if self.trace {
                    eprintln!(
                        "RECHECK {v} {} prev {} {prev} vs {} {t}",
                        self.describe(v, 4),
                        self.describe(prev, 4),
                        self.describe(t, 4)
                    )
                }
                // The previous expected type may be expensive to convert.
                // A failed memo lookup never stands in for checking a binder.
            }
            match self.node(v) {
                Lam(d, s) => {
                    let (e, r) = self.pi(t)?;
                    if d != e {
                        self.sort(d)?;
                        require!(
                            self.eq(d, e)?,
                            "lambda domain mismatch {} vs {}",
                            self.describe(d, 4),
                            self.describe(e, 4)
                        )
                    }
                    let x = self.eigen(d, merge(self.top(v), self.top(t)));
                    let rhs = self.inst(s, x)?;
                    let out = self.inst(r, x)?;
                    self.start()?;
                    self.check(rhs, out)?;
                    self.depth -= 1;
                    self.h.checked_binders.insert(v, t);
                    return Ok(());
                }
                Let(def, s) => {
                    let b = self.checked_let_body(def, s)?;
                    self.start()?;
                    self.check(b, t)?;
                    self.depth -= 1;
                    self.h.checked_binders.insert(v, t);
                    return Ok(());
                }
                _ => {}
            }
        }
        let ty = self.infer(v)?;
        if !self.eq(ty, t)? {
            invalid!(
                "type mismatch: {} has type {} but expected {}",
                self.describe(v, 4),
                self.describe(ty, 5),
                self.describe(t, 5)
            )
        }
        Ok(())
    }
    // Check the right-hand side outside its own scope, including unused
    // lets. Retain the binding inside the body so that conversion can stop
    // at a shared local instead of normalizing a closed computation.
    fn checked_let_body(&mut self, def: V, s: Scope) -> R<V> {
        let (ty, value) = self.let_def(def);
        self.sort(ty)?;
        self.check(value, ty)?;
        self.inst(s, def)
    }
    pub(super) fn pi(&mut self, t: V) -> R<(V, Scope)> {
        // A visible binder is already in weak-head normal form.
        if let Pi(d, s) = self.node(t) {
            return Ok((d, s));
        }
        let ty = self.whnf(t)?;
        let Pi(d, s) = self.node(ty) else {
            invalid!("expected function type, got {}", self.describe(ty, 5))
        };
        Ok((d, s))
    }
    pub(super) fn const_type(&mut self, n: Name, us: List) -> R<V> {
        let d = self.decl(n)?;
        require!(
            self.p.lists.get(d.params).len() == self.h.levels.lists.get(us).len(),
            "wrong number of universes"
        );
        let root = self.root(d.params, us);
        self.eval(d.ty, root)
    }
    // A saturated application normally consumes many binders. Carry the
    // telescope as syntax plus a substitution and allocate just its result.
    // The expressions passed over here were checked when their declaration
    // entered the environment. Every argument is still checked in order.
    fn infer_app<const VERIFY: bool>(&mut self, v: V) -> R<V> {
        let App(f, start, n) = self.node(v) else {
            unreachable!()
        };
        let mut i = start as usize;
        let end = i + n as usize;
        let mut ty = if VERIFY {
            self.infer(f)?
        } else {
            self.known_type(f)?
        };
        while i < end {
            let arg = self.h.args[i];
            i += 1;
            let (domain, scope) = self.pi(ty)?;
            if VERIFY {
                self.check(arg, domain)?;
            }
            if scope.0 & ABS != 0 {
                ty = self.inst(scope, arg)?;
                continue;
            }
            let mut e = scope.0;
            let mut env = self.extend(scope.1, arg, e);
            while i < end {
                let pi = self.p.expr(e);
                if pi.tag() != PI {
                    break;
                }
                let x = self.h.args[i];
                i += 1;
                if VERIFY {
                    let d = self.eval(pi.a(), env)?;
                    self.check(x, d)?;
                }
                e = pi.b();
                env = self.extend(env, x, e);
            }
            ty = self.eval(e, env)?;
        }
        Ok(ty)
    }
    pub(super) fn infer(&mut self, v: V) -> R<V> {
        let m = self.h.memo[v as usize].ty;
        if m != 0 && m & ABS == 0 {
            return Ok(m);
        }
        self.start()?;
        let ty = match self.node(v) {
            Local(_, ty) | LetDef(ty, _) => ty,
            Sort(l) => {
                let up = self.h.levels.succ(l);
                self.v(Sort(up))
            }
            Const(n, us) => self.const_type(n, us)?,
            App(..) => self.infer_app::<true>(v)?,
            Pi(domain, s) => {
                let u = self.sort(domain)?;
                let x = self.eigen(domain, self.top(v));
                let body = self.inst(s, x)?;
                let w = self.sort(body)?;
                let level = self.h.levels.imax(u, w);
                self.v(Sort(level))
            }
            Lam(domain, s) => {
                self.sort(domain)?;
                let x = self.eigen(domain, self.top(v));
                let body = self.inst(s, x)?;
                let ty = self.infer(body)?;
                self.abstract_pi(x, ty)
            }
            Let(def, s) => {
                let b = self.checked_let_body(def, s)?;
                let ty = self.infer(b)?;
                // The inferred type may mention the local (including in
                // captured scopes). Discharge it before leaving the binder.
                self.replace(ty, def, self.let_def(def).1)?
            }
            Proj(n, i, x) => self.project_type(n, i, x, false)?,
            Small(_) | Big(_) => {
                self.validate_nat()?;
                self.v(Const(self.prim.nat, 0))
            }
            Str(_) => {
                let d = self.decl(self.prim.string)?;
                require!(
                    matches!(d.kind, Kind::Ind(_)) && d.params == 0,
                    "bad String type"
                );
                self.v(Const(self.prim.string, 0))
            }
        };
        self.depth -= 1;
        self.h.memo[v as usize].ty = ty;
        Ok(ty)
    }

    fn project_type(&mut self, n: Name, idx: u32, x: V, known: bool) -> R<V> {
        let ty = if known {
            self.known_type(x)?
        } else {
            self.infer(x)?
        };
        let ty = self.whnf(ty)?;
        let Const(owner, levels) = self.node(self.head(ty)) else {
            invalid!("projection of a non-inductive type")
        };
        require!(owner == n, "projection type name mismatch");
        let Some(info) = self.p.ind(n) else {
            invalid!("projection type is not inductive")
        };
        require!(
            info.ctors.len() == 1,
            "projection requires exactly one constructor"
        );
        let ctor = info.ctors[0];
        let c = self
            .p
            .ctor(ctor)
            .ok_or_else(|| Error::invalid("unknown constructor"))?;
        require!(idx < c.fields, "field {idx} does not exist");
        let args = self.args(ty);
        require!(
            args.len() == (info.params + info.indices) as usize,
            "unsaturated projection type"
        );
        let mut r = self.const_type(ctor, levels)?;
        for &p in &args[..info.params as usize] {
            let (_, s) = self.pi(r)?;
            r = self.inst(s, p)?;
        }
        let proof = self.prop(ty)?;
        for j in 0..=idx {
            let (field, s) = self.pi(r)?;
            if j == idx {
                if proof {
                    require!(self.prop(field)?, "data projection from Prop")
                }
                return Ok(field);
            }
            let p = self.v(Proj(n, j, x));
            let body = self.inst(s, p)?;
            if proof && !self.prop(field)? {
                let x = self.local(field);
                let alternate = self.inst(s, x)?;
                require!(
                    self.same_syntax(body, alternate)?,
                    "dependent data projection from Prop"
                );
            }
            r = body;
        }
        unreachable!()
    }
}

#[test]
fn proposition_test_requires_a_sort() {
    let p = Program::default();
    let naturals = compute::Naturals::default();
    let mut c = Check::for_test(&p, &naturals);
    let u = c.h.levels.imax(1, 0);
    let prop = c.v(Sort(u));
    let a = c.local(prop);
    let proof = c.local(a);
    assert!(c.prop(a).unwrap());
    assert!(!c.prop(prop).unwrap());
    assert_eq!(c.prop(proof), Err(Error::invalid("expected a sort")));
}
