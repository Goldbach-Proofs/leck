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
    ) -> R<V> {
        let mut env = self.root(d.params, us);
        let mut rhs = rule.rhs;
        for &arg in prefix.iter().chain(fields) {
            let raw = self.p.expr(rhs);
            require!(raw.tag() == LAM, "unabstracted recursor equation");
            env = self.extend(env, arg, raw.b());
            rhs = raw.b()
        }
        let result = self.apply_source(rhs, env, tail)?;
        self.core(result)
    }
    /// Weak-head forms that leave definitions folded allow equality checks
    /// to stop at shared heads without expanding large proof terms.
    pub(super) fn core(&mut self, t: V) -> R<V> {
        let cached = self.h.memo[t as usize].core;
        if cached != 0 {
            return Ok(cached);
        }
        self.start()?;
        let v = match self.node(t) {
            LetDef(_, x) => self.core(x)?,
            Let(def, s) => {
                let b = self.inst(s, self.let_def(def).1)?;
                self.core(b)?
            }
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
                        self.core(field)?
                    }
                    _ => t,
                }
            }
            App(..) => self.reduce_app(t)?,
            _ => t,
        };
        self.depth -= 1;
        self.h.memo[t as usize].core = v;
        Ok(v)
    }
    fn reduce_app(&mut self, t: V) -> R<V> {
        let head = self.head(t);
        match self.node(head) {
            Const(n, args) => {
                let d = self.decl(n)?;
                match d.kind {
                    Kind::Rec(i) => self.iota(t, d, &self.p.recs[i as usize], args),
                    Kind::Quot(k @ (2 | 3)) => {
                        let xs = self.args(t);
                        let pos = if k == 2 { 5 } else { 4 };
                        if xs.len() <= pos {
                            return Ok(t);
                        }
                        let q = self.whnf(xs[pos])?;
                        if let Const(name, _) = self.node(self.head(q))
                            && matches!(self.decl(name)?.kind, Kind::Quot(1))
                            && let [_, _, a] = *self.slice(q)
                        {
                            let f = self.app(xs[3], a);
                            let r = self.apps(f, &xs[pos + 1..]);
                            self.core(r)
                        } else {
                            Ok(t)
                        }
                    }
                    _ => Ok(t),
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
                            let y = self.apply_source(s.0, env, &xs[i + 1..])?;
                            return self.core(y);
                        }
                        Lam(_, s) => f = self.inst(s, x)?,
                        _ => {
                            let r = self.apps(f, &xs[i..]);
                            if r == t {
                                return Ok(t);
                            }
                            return self.core(r);
                        }
                    }
                }
                self.core(f)
            }
            _ => Ok(t),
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
    fn iota(&mut self, t: V, d: Decl, r: &Rec, us: List) -> R<V> {
        let xs = self.args(t);
        let pos = r.major();
        if pos >= xs.len() {
            return Ok(t);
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
        let mut major = if r.k {
            item
        } else {
            let major = self.whnf(item)?;
            self.expand_literal(major)?
        };
        if r.rules.len() == 1
            && (r.k
                || !matches!(self.node(self.head(major)),Const(n,_) if self.p.ctor(n).is_some()))
        {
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
            return Ok(t);
        };
        let Some(rule) = r.rules.iter().find(|rule| rule.ctor == k) else {
            return Ok(t);
        };
        let fields = self.args(major);
        let Some(start) = fields.len().checked_sub(rule.fields as usize) else {
            return Ok(t);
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
