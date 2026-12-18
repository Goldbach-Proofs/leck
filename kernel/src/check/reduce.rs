use super::*;

impl Check<'_> {
    // Apply a previously checked body to an argument vector. Bypass binder
    // annotations and intermediate closure allocation on the reduction path.
    fn apply_source(&mut self, mut e: E, mut env: Env, args: &[V]) -> R<V> {
        let mut i = 0;
        while i < args.len() {
            let raw = self.p.expr(e);
            if raw.tag() != LAM {
                break;
            }
            env = self.extend(env, args[i], raw.b());
            e = raw.b();
            i += 1;
        }
        let body = self.eval(e, env)?;
        Ok(self.apps(body, &args[i..]))
    }
    fn apply_rule(
        &mut self,
        rule: &Rule,
        us: List,
        d: Decl,
        prefix: &[V],
        fields: &[V],
        tail: &[V],
    ) -> R<Option<V>> {
        let mut env = self.root(d.params, us);
        let mut rhs = rule.rhs;
        for &arg in prefix.iter().chain(fields) {
            let raw = self.p.expr(rhs);
            require!(raw.tag() == LAM, "unabstracted recursor equation");
            env = self.extend(env, arg, raw.b());
            rhs = raw.b()
        }
        self.apply_source(rhs, env, tail).map(Some)
    }
    /// Weak-head forms that leave definitions folded allow equality checks
    /// to stop at shared heads without expanding large proof terms.
    pub(super) fn core(&mut self, mut t: V) -> R<V> {
        // A contraction can leave another redex in tail position. Remember
        // only which memo entries need the result, not a native frame per
        // step. Nested demands (e.g. the scrutinee) still use the stack.
        let mut path = SmallVec::<[V; 8]>::new();
        let mut anchor = t;
        loop {
            let cached = self.h.memo[t as usize].core;
            if cached != 0 {
                t = cached;
                break;
            }
            self.start()?;
            let next = self.core_step(t)?;
            self.depth -= 1;
            let Some(next) = next else {
                self.h.memo[t as usize].core = t;
                break;
            };
            // As in whnf, check exact repetitions without a visited set.
            // A cycle has no completed form to publish.
            if next == anchor {
                return Err(Error::unsupported("cyclic head reduction"));
            }
            path.push(t);
            if path.len().is_power_of_two() {
                anchor = next;
            }
            t = next;
        }
        for &v in &path {
            self.h.memo[v as usize].core = t;
        }
        Ok(t)
    }

    fn major_pos(&self, head: V) -> Option<usize> {
        let Const(k, _) = self.node(head) else {
            return None;
        };
        match self.p.get(k)?.kind {
            Kind::Rec(i) => Some(self.p.recs[i as usize].major()),
            Kind::Quot(k @ (2 | 3)) => Some(quotient::major_pos(k)),
            _ => None,
        }
    }

    // The argument that a head reduction would have to inspect. A projection
    // can itself be applied to more arguments. An unsaturated eliminator
    // does not yet need any input.
    pub(super) fn major_input(&self, t: V) -> Option<V> {
        let head = self.head(t);
        match self.node(head) {
            Proj(_, _, x) => Some(x),
            _ => self.slice(t).get(self.major_pos(head)?).copied(),
        }
    }

    // Is there shared work worth trying to preserve? A projection already
    // contains its receiver. For a recursor we can share either the input
    // or the operation applied to it. This is only a search heuristic.
    pub(super) fn shares_elimination(&self, a: V, b: V) -> bool {
        let head = self.head(a);
        if head != self.head(b) {
            return false;
        }
        if matches!(self.node(head), Proj(..)) {
            return true;
        }
        let Some(i) = self.major_pos(head) else {
            return false;
        };
        let (xs, ys) = (self.slice(a), self.slice(b));
        xs.len() == ys.len() && i < xs.len() && (xs[i] == ys[i] || xs[..i] == ys[..i])
    }

    pub(super) fn is_constructor(&self, t: V) -> bool {
        matches!(self.node(self.head(t)), Const(k, _) if self.p.ctor(k).is_some())
    }

    // None means that the head is already stuck, not a failed reduction.
    pub(super) fn core_step(&mut self, t: V) -> R<Option<V>> {
        match self.node(t) {
            LetDef(_, x) => Ok(Some(x)),
            Let(def, s) => self.inst(s, self.let_def(def).1).map(Some),
            Proj(_, i, x) => {
                let a = self.whnf(x)?;
                let a = self.expand_literal(a)?;
                match self.node(self.head(a)) {
                    Const(k, _) if self.p.ctor(k).is_some() => {
                        let c = self.p.ctor(k).unwrap();
                        let args = self.args(a);
                        let Some(&field) = args.get((c.params + i) as usize) else {
                            invalid!("constructor field missing")
                        };
                        Ok(Some(field))
                    }
                    _ => Ok(None),
                }
            }
            App(..) => self.reduce_app(t),
            _ => Ok(None),
        }
    }
    fn reduce_app(&mut self, t: V) -> R<Option<V>> {
        let head = self.head(t);
        match self.node(head) {
            Const(n, args) => {
                let d = self.decl(n)?;
                match d.kind {
                    Kind::Rec(i) => self.iota(t, d, &self.p.recs[i as usize], args),
                    Kind::Quot(k @ (2 | 3)) => {
                        let xs = self.args(t);
                        let pos = quotient::major_pos(k);
                        if xs.len() <= pos {
                            return Ok(None);
                        }
                        let q = self.whnf(xs[pos])?;
                        if let Const(name, _) = self.node(self.head(q))
                            && matches!(self.decl(name)?.kind, Kind::Quot(1))
                            && let [_, _, a] = *self.slice(q)
                        {
                            let f = self.app(xs[3], a);
                            Ok(Some(self.apps(f, &xs[pos + 1..])))
                        } else {
                            Ok(None)
                        }
                    }
                    _ => Ok(None),
                }
            }
            Lam(..) | Let(..) | LetDef(..) | Proj(..) => {
                let xs = self.args(t);
                let mut f = head;
                for (i, &x) in xs.iter().enumerate() {
                    f = self.core(f)?;
                    match self.node(f) {
                        Lam(_, s) if s.0 & ABS == 0 => {
                            let env = self.extend(s.1, x, s.0);
                            return self.apply_source(s.0, env, &xs[i + 1..]).map(Some);
                        }
                        Lam(_, s) => f = self.inst(s, x)?,
                        _ => {
                            let r = self.apps(f, &xs[i..]);
                            return Ok((r != t).then_some(r));
                        }
                    }
                }
                Ok(Some(f))
            }
            _ => Ok(None),
        }
    }
    pub(super) fn structure(&self, n: Name) -> Option<(Name, u32)> {
        let info = self.p.ind(n)?;
        if info.rec || info.indices != 0 || info.ctors.len() != 1 {
            return None;
        }
        let ctor = info.ctors[0];
        Some((ctor, self.p.ctor(ctor)?.fields))
    }
    fn iota(&mut self, t: V, d: Decl, r: &Rec, us: List) -> R<Option<V>> {
        let xs = self.args(t);
        let pos = r.major();
        if pos >= xs.len() {
            return Ok(None);
        }
        let item = xs[pos];
        // Eta for nonrecursive, unindexed structures permits reducing an
        // eliminator to projections, even when its major does not normalize.
        // Large elimination alone is insufficient. For example, And.rec
        // on a variable cannot reduce. Only shortcut a visible Type here,
        // leaving polymorphic families to the ordinary is-prop check.
        if let [rule] = r.rules.as_slice()
            && !r.k
            && !matches!(self.node(self.head(item)), Const(k,_) if k==rule.ctor)
            && let Some(c) = self.p.ctor(rule.ctor)
            && self.structure(c.induct).is_some()
            && let Some(fam) = self.p.get(c.induct)
            && self.p.returns_type(fam.ty)
            && d.group == fam.group
        {
            let mut fields = Args::new();
            for i in 0..rule.fields {
                fields.push(self.v(Proj(c.induct, i, item)))
            }
            return self.apply_rule(rule, us, d, &xs[..pos], &fields, &xs[pos + 1..]);
        }
        // K checks the type before forcing its proof. Unfolding first
        // can expand an arbitrarily long chain of otherwise trivial casts.
        // A visible constructor already selects the rule. Normalizing it
        // first could force its fields (e.g. computing the predecessor of a
        // successor whose branch ignores that predecessor).
        let mut major = if r.k || self.is_constructor(item) {
            item
        } else {
            let major = self.whnf(item)?;
            self.expand_literal(major)?
        };
        if r.rules.len() == 1 && (r.k || !self.is_constructor(major)) {
            let name = r.rules[0].ctor;
            let info = self
                .p
                .ctor(name)
                .ok_or_else(|| Error::invalid("recursor for nonconstructor"))?;
            let ind = info.induct;
            if r.k || self.structure(ind).is_some() {
                let ty = self.known_type(item)?;
                let ty = self.whnf(ty)?;
                if let Const(owner, ls) = self.node(self.head(ty))
                    && owner == ind
                {
                    let args = self.args(ty);
                    let ctor = self.v(Const(name, ls));
                    let Some(params) = args.get(..info.params as usize) else {
                        invalid!("unsaturated major type")
                    };
                    let mut c = self.apps(ctor, params);
                    if r.k {
                        let ct = self.known_type(c)?;
                        if self.eq(ct, ty)? {
                            major = c
                        }
                    } else if !self.prop(ty)? {
                        for i in 0..info.fields {
                            let p = self.v(Proj(ind, i, major));
                            c = self.app(c, p)
                        }
                        major = c;
                    }
                }
            }
        }
        if r.k && major == item {
            major = self.whnf(item)?;
        }
        let Const(k, _) = self.node(self.head(major)) else {
            return Ok(None);
        };
        let Some(rule) = r.rules.iter().find(|rule| rule.ctor == k) else {
            return Ok(None);
        };
        let fields = self.args(major);
        let Some(start) = fields.len().checked_sub(rule.fields as usize) else {
            return Ok(None);
        };
        self.apply_rule(
            rule,
            us,
            d,
            &xs[..pos - r.indices as usize],
            &fields[start..],
            &xs[pos + 1..],
        )
    }
    pub(super) fn delta_height(&self, t: V) -> Option<u32> {
        let Const(n, _) = self.node(self.head(t)) else {
            return None;
        };
        match self.p.get(n)?.kind {
            Kind::Def { height, .. } => Some(height),
            // Lean's kernel can unfold a theorem, even though the
            // elaborator normally treats it as opaque. Unfold it last.
            Kind::Thm(_) => Some(0),
            _ => None,
        }
    }
    pub(super) fn delta(&mut self, t: V) -> R<V> {
        let cached = self.h.memo[t as usize].delta;
        if cached != 0 {
            return Ok(cached);
        }
        let Const(n, us) = self.node(self.head(t)) else {
            return Ok(t);
        };
        let d = self.decl(n)?;
        if let Kind::Def { rhs, .. } | Kind::Thm(rhs) = d.kind {
            let root = self.root(d.params, us);
            let args = self.args(t);
            let r = self.apply_source(rhs, root, &args)?;
            self.h.memo[t as usize].delta = r;
            Ok(r)
        } else {
            Ok(t)
        }
    }
    pub(super) fn whnf(&mut self, t: V) -> R<V> {
        let cached = self.h.memo[t as usize].wh;
        if cached != 0 {
            return Ok(cached);
        }
        self.start()?;
        let begin = self.steps;
        let mut v = self.core(t)?;
        // Even a well-typed proof can loop under reduction. Detect exact
        // cycles with Brent's algorithm on interned terms. A repeated head
        // stays stuck, it never supplies a constructor or an equality.
        let mut anchor = v;
        let mut steps = 0u64;
        loop {
            let prev = self.h.memo[v as usize].wh;
            if prev != 0 {
                v = prev;
                break;
            }
            if let Some(n) = self.reduce_nat(v)? {
                v = n;
                break;
            }
            let next = self.delta(v)?;
            if next == v {
                break;
            }
            v = self.core(next)?;
            if v == anchor {
                break;
            }
            steps += 1;
            if steps.is_power_of_two() {
                anchor = v;
            }
        }
        self.depth -= 1;
        if self.trace && self.steps - begin > 100000 {
            eprintln!(
                "WH {} d{} {} -> {}",
                self.steps - begin,
                self.depth,
                self.describe(t, 3),
                self.describe(v, 2)
            )
        }
        self.h.memo[t as usize].wh = v;
        Ok(v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quotient_eliminators_only_demand_the_quotient_when_saturated() {
        let bytes = include_bytes!("../input/fixtures/quotient.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        for (name, arity) in [("Quot.lift", 6), ("Quot.ind", 5)] {
            let mut call = c.v(Const(p.names.lookup(name).unwrap(), 0));
            for i in 0..arity {
                assert_eq!(c.major_input(call), None);
                let arg = c.v(Small(i));
                call = c.app(call, arg);
                if i + 1 == arity {
                    assert_eq!(c.major_input(call), Some(arg));
                    let extra = c.v(Small(42));
                    let applied = c.app(call, extra);
                    assert_eq!(c.major_input(applied), Some(arg));
                }
            }
        }
    }

    #[test]
    fn a_visible_constructor_selects_a_branch_without_forcing_its_payload() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let x = c.local(nat);
        let y = c.local(nat);
        let motive = c.abstract_lam(x, nat);
        let step = c.lams(&[x, y], y);
        let levels = c.h.levels.lists.intern(&[1]);
        let rec = c.v(Const(p.names.lookup("Nat.rec").unwrap(), levels));
        let one = c.v(Small(1));
        let two = c.v(Small(2));
        let n = c.v(Small(8192));
        let payload = c.apps(rec, &[motive, one, step, n]);
        let succ = c.v(Const(c.prim.succ, 0));
        let item = c.app(succ, payload);
        let discard = c.lams(&[x, y], two);
        let partial = c.apps(rec, &[motive, one, discard]);
        assert_eq!(c.major_input(partial), None);
        let call = c.app(partial, item);
        assert_eq!(c.major_input(call), Some(item));
        assert_eq!(c.core(call).unwrap(), two);
        assert_eq!(c.h.memo[item as usize].wh, 0);
        assert_eq!(c.h.memo[payload as usize].core, 0);
        // A different branch can still demand the same suspended payload.
        let use_field = c.lams(&[x, y], x);
        let call = c.apps(rec, &[motive, two, use_field, item]);
        assert_eq!(c.core(call).unwrap(), one);
    }

    #[test]
    fn a_deep_recursor_does_not_consume_a_frame_per_step() {
        on_worker_stack(|| {
            let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
            let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
            let naturals = compute::Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            c.limit = p.decls.len() as u32;
            let nat = c.v(Const(c.prim.nat, 0));
            let x = c.local(nat);
            let y = c.local(nat);
            let motive = c.abstract_lam(x, nat);
            let step = c.lams(&[x, y], y);
            let levels = c.h.levels.lists.intern(&[1]);
            let rec = c.v(Const(p.names.lookup("Nat.rec").unwrap(), levels));
            let n = c.v(Small(70_000));
            let t = c.apps(rec, &[motive, x, step, n]);
            assert_eq!(c.core(t).unwrap(), x);
            assert_eq!(c.depth, 0);
            let k = c.v(Small(35_000));
            let mid = c.apps(rec, &[motive, x, step, k]);
            assert_eq!(c.h.memo[mid as usize].core, x);
        });
    }

    #[test]
    fn a_repeating_head_is_not_a_completed_reduction() {
        let p = Program::default();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        // A synthetic beta loop exercises the reduction machine directly.
        let ty = c.v(Sort(0));
        let x = c.local(ty);
        let body = c.app(x, x);
        let f = c.abstract_lam(x, body);
        let t = c.app(f, f);
        c.budget = 256;
        let err = c.core(t).unwrap_err();
        assert!(err.to_string().contains("cyclic head reduction"));
        assert_eq!(c.h.memo[t as usize].core, 0);
    }

    #[test]
    fn interrupted_head_reduction_does_not_publish_partial_results() {
        let p = Program::default();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let ty = c.v(Sort(1));
        let original = c.v(Sort(0));
        let mut t = original;
        for _ in 0..32 {
            t = c.v(LetDef(ty, t));
        }
        c.budget = 16;
        assert!(c.core(t).is_err());
        assert!(c.h.memo.iter().all(|m| m.core == 0));
        c.budget = u64::MAX;
        assert_eq!(c.core(t).unwrap(), original);
    }
}
