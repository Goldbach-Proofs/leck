//! Reconstruct eliminators from the declaration header and constructor types.
//! Only the reconstructed interfaces and equations may become reduction rules.
use super::*;
use rustc_hash::FxHashSet as Set;

struct Family {
    name: Name,
    levels: List,
    prefix: V,
    params: Args,
    indices: Args,
    constructors: Vec<Constructor>,
}
struct Constructor {
    name: Name,
    fields: Args,
    result: Args,
    children: Vec<Child>,
}
struct Child {
    field: V,
    target: usize,
    binders: Args,
    indices: Args,
}

#[derive(Default)]
struct NestedSyntax {
    // Sources of parameters substituted into copied constructors. For
    // example Sigma.mk gets (fun n => Vec Tree n) in place of its family.
    params: Map<V, (E, Env)>,
    seen: Map<(E, Env), V>,
}

struct Block {
    syntax: NestedSyntax,
    first: u32,
    count: usize,
    recursors: usize,
    params: Args,
    level: U,
    families: Vec<Family>,
    rec: bool,
    reflexive: bool,
}

impl Check<'_> {
    fn local_type(&self, x: V) -> V {
        let Local(_, t) = self.node(x) else {
            unreachable!()
        };
        t
    }

    fn arg_local(&mut self, mut ty: V) -> R<V> {
        // Erase type annotations only after checking that their definition
        // really reduces to the annotated type.
        while let Const(n, _) = self.node(self.head(ty)) {
            if !["outParam", "semiOutParam", "autoParam", "optParam"]
                .iter()
                .any(|k| self.p.names.lookup(k) == Some(n))
            {
                break;
            }
            let Some(&inner) = self.args(ty).first() else {
                break;
            };
            require!(self.eq(ty, inner)?, "invalid type annotation");
            ty = inner
        }
        Ok(self.local(ty))
    }
    // The nested-inductive pass consumes the declared parameters before
    // conversion. A type reducing to a Pi is not an explicit binder.
    fn open_params(&mut self, mut t: V, params: &[V], check: bool) -> R<V> {
        for &x in params {
            let Pi(ty, s) = self.node(t) else {
                invalid!("expected an explicit parameter binder")
            };
            if check {
                require!(
                    self.eq(ty, self.local_type(x))?,
                    "nonuniform parameter type"
                )
            }
            t = self.inst(s, x)?;
        }
        Ok(t)
    }
    fn telescope(&mut self, mut t: V) -> R<(Args, V)> {
        let mut locals = Args::new();
        loop {
            t = self.whnf(t)?;
            let Pi(d, s) = self.node(t) else { break };
            let x = self.arg_local(d)?;
            locals.push(x);
            t = self.inst(s, x)?;
        }
        Ok((locals, t))
    }
    fn family(
        &mut self,
        d: Decl,
        us: List,
        mut params: Args,
        first: bool,
        direct: bool,
    ) -> R<(Family, U)> {
        let info = self
            .p
            .ind(d.name)
            .ok_or_else(|| Error::invalid("missing inductive type"))?;
        let ctx = self.root(d.params, us);
        let mut t = self.eval(d.ty, ctx)?;
        self.sort(t)?;
        if first {
            for _ in 0..info.params {
                let Pi(ty, s) = self.node(t) else {
                    invalid!("expected an explicit parameter binder")
                };
                let x = self.arg_local(ty)?;
                params.push(x);
                t = self.inst(s, x)?;
            }
        } else {
            require!(
                info.params as usize == params.len(),
                "incorrect parameter count"
            );
            t = self.open_params(t, &params, direct)?;
        }
        let (indices, last) = self.telescope(t)?;
        require!(
            indices.len() == info.indices as usize,
            "incorrect number of indices"
        );
        let Sort(l) = self.node(last) else {
            invalid!("expected an inductive sort")
        };
        let c = self.v(Const(d.name, us));
        let prefix = self.apps(c, &params);
        Ok((
            Family {
                name: d.name,
                levels: us,
                prefix,
                params,
                indices,
                constructors: Vec::new(),
            },
            l,
        ))
    }

    // Every recursive occurrence, including underneath reducible functions,
    // must use the same parameters. Inspect applications as complete spines.
    fn occurs(&mut self, b: &Block, root: V, restrict_locals: bool) -> R<bool> {
        let mut todo: Args = smallvec::smallvec![root];
        let mut seen = Set::default();
        let before = ABS | self.h.unique;
        let mut any = false;
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            let head = self.head(t);
            let mut args = self.args(t);
            if let Const(n, us) = self.node(head) {
                let id = self.p.by_name[n as usize];
                if (b.first..b.first + b.count as u32).contains(&id) {
                    any = true;
                    let family = &b.families[(id - b.first) as usize];
                    require!(
                        family.levels == us && args.starts_with(&b.params),
                        "nonuniform recursive application"
                    );
                    args.drain(..b.params.len());
                }
            }
            todo.extend(args);
            match self.node(head) {
                Local(i, _) if restrict_locals && i <= before => require!(
                    b.params.contains(&head),
                    "nested occurrence depending on a field"
                ),
                Pi(d, s) | Lam(d, s) => {
                    let x = self.local(d);
                    todo.push(d);
                    todo.push(self.inst(s, x)?)
                }
                LetDef(t, x) => todo.extend([t, x]),
                Let(def, s) => {
                    let (t, x) = self.let_def(def);
                    todo.extend([t, x, self.inst(s, x)?]);
                }
                Proj(n, _, x) => {
                    let id = self.p.by_name[n as usize];
                    require!(
                        !(b.first..b.first + b.count as u32).contains(&id),
                        "projection of unfinished inductive"
                    );
                    todo.push(x)
                }
                _ => {}
            }
        }
        Ok(any)
    }
    fn nested_family(&mut self, b: &mut Block, n: Name, us: List, params: &[V]) -> R<usize> {
        let base = self.v(Const(n, us));
        let want = self.apps(base, params);
        for (i, f) in b.families.iter().enumerate() {
            if self.same_syntax(f.prefix, want)? {
                return Ok(i);
            }
        }
        let owner = self.decl(n)?;
        let g = self.p.groups[owner.group as usize];
        require!(g.end <= b.first, "invalid nested owner");
        let mut found = None;
        for d in &self.p.decls[g.first as usize..g.end as usize] {
            if !matches!(d.kind, Kind::Ind(_)) {
                break;
            }
            // Each family must have its own recursor in this block. Stop
            // malformed, expanding inputs at the actual declaration boundary.
            require!(b.families.len() < b.recursors, "missing or extra recursor");
            let (f, l) = self.family(*d, us, Args::from_slice(params), false, false)?;
            require!(
                self.h.levels.eq(l, b.level)?,
                "nested inductive universe differs from outer type"
            );
            if d.name == n {
                found = Some(b.families.len())
            }
            b.families.push(f);
        }
        found.ok_or_else(|| Error::invalid("missing nested inductive"))
    }

    // Lean eliminates nested families in the *syntax* of constructor types
    // before checking positivity. In a second view of the field replace the
    // literal prefix by a fresh variable. Only this marker may survive as
    // the head of a nested recursive argument. Merely finding the same
    // prefix somewhere (for instance in a discarded argument) is not enough.
    fn mark_nested(
        &mut self,
        e: E,
        env: Env,
        prefix: V,
        marker: V,
        syntax: &mut NestedSyntax,
    ) -> R<V> {
        if let Some(&v) = syntax.seen.get(&(e, env)) {
            return Ok(v);
        }
        self.start()?;
        let term = self.eval(e, env)?;
        let expr = self.p.expr(e);
        let (a, b) = (expr.a(), expr.b());
        let result = if expr.tag() == BVAR
            && let Some(&(raw, scope)) = syntax.params.get(&term)
        {
            self.mark_nested(raw, scope, prefix, marker, syntax)?
        } else if self.same_syntax(term, prefix)? {
            let mut cur = expr;
            while cur.tag() == APP {
                let arg = cur.b();
                if self.p.expr(arg).tag() != BVAR {
                    let v = self.eval(arg, env)?;
                    syntax.params.entry(v).or_insert((arg, env));
                }
                cur = self.p.expr(cur.a());
            }
            marker
        } else {
            match expr.tag() {
                APP => {
                    let f = self.mark_nested(a, env, prefix, marker, syntax)?;
                    let x = self.mark_nested(b, env, prefix, marker, syntax)?;
                    self.app(f, x)
                }
                PI | LAM => {
                    let d = self.mark_nested(a, env, prefix, marker, syntax)?;
                    let x = self.local(d);
                    let next = self.push(env, x);
                    let body = self.mark_nested(b, next, prefix, marker, syntax)?;
                    if expr.tag() == PI {
                        self.abstract_pi(x, body)
                    } else {
                        self.abstract_lam(x, body)
                    }
                }
                LET => {
                    // Mark *before* zeta. Even a let-bound alias of the
                    // inductive must remain a variable during this walk.
                    let (ty, rhs) = self.p.lets[a as usize];
                    let d = self.mark_nested(ty, env, prefix, marker, syntax)?;
                    let value = self.mark_nested(rhs, env, prefix, marker, syntax)?;
                    let x = self.local(d);
                    let next = self.push(env, x);
                    let body = self.mark_nested(b, next, prefix, marker, syntax)?;
                    self.replace(body, x, value)?
                }
                PROJ => {
                    let (n, i) = self.p.projections[a as usize];
                    let v = self.mark_nested(b, env, prefix, marker, syntax)?;
                    self.v(Proj(n, i, v))
                }
                _ => term,
            }
        };
        self.depth -= 1;
        syntax.seen.insert((e, env), result);
        Ok(result)
    }

    fn recursive_field(&mut self, b: &mut Block, t: V, x: V, source: (E, Env)) -> R<Option<Child>> {
        if !self.occurs(b, t, false)? {
            return Ok(None);
        }
        // Lean records these flags from the syntactic constructor domains.
        // WHNF below is for positivity and recursive arguments only. An alias
        // can expose a Pi, or erase the occurrence, without changing the flags.
        b.rec = true;
        b.reflexive |= matches!(self.node(t), Pi(..));
        let (binders, target) = self.telescope(t)?;
        for &y in &binders {
            require!(
                !self.occurs(b, self.local_type(y), false)?,
                "negative recursive occurrence"
            );
        }
        if !self.occurs(b, target, false)? {
            return Ok(None);
        }
        let Const(n, us) = self.node(self.head(target)) else {
            invalid!("unrecognized recursive occurrence")
        };
        let Some(info) = self.p.ind(n) else {
            invalid!("recursion through non-inductive type")
        };
        let args = self.args(target);
        require!(
            args.len() == (info.params + info.indices) as usize,
            "unsaturated recursive type"
        );
        let (params, idx) = args.split_at(info.params as usize);
        for &i in idx {
            require!(!self.occurs(b, i, false)?, "recursive occurrence in index")
        }
        let id = self.p.by_name[n as usize];
        let index = if id >= b.first {
            require!(
                id < b.first + b.count as u32 && params == b.params.as_slice(),
                "wrong recursive parameter"
            );
            (id - b.first) as usize
        } else {
            for &p in params {
                self.occurs(b, p, true)?;
            }
            let head = self.head(target);
            let prefix = self.apps(head, params);
            let ty = self.known_type(prefix)?;
            let marker = self.local(ty);
            b.syntax.seen.clear();
            let marked = self.mark_nested(source.0, source.1, prefix, marker, &mut b.syntax)?;
            let (_, reduced) = self.telescope(marked)?;
            require!(
                self.head(reduced) == marker,
                "nested family introduced by reduction"
            );
            self.nested_family(b, n, us, params)?
        };
        Ok(Some(Child {
            field: x,
            target: index,
            binders,
            indices: Args::from_slice(idx),
        }))
    }
    fn constructors(&mut self, b: &mut Block, index: usize, group: Group) -> R<usize> {
        let f = &b.families[index];
        let (n, us, params) = (f.name, f.levels, f.params.clone());
        let info = self.p.ind(n).unwrap();
        let direct = index < b.count;
        let mut constructors = Vec::new();
        for (pos, &name) in info.ctors.iter().enumerate() {
            let c = self
                .p
                .ctor(name)
                .ok_or_else(|| Error::invalid("missing constructor"))?;
            let d = self.p.get(name).unwrap();
            if direct {
                require!(
                    self.p.by_name[name as usize] >= group.first
                        && self.p.by_name[name as usize] < group.end,
                    "constructor from different block"
                );
                require!(
                    d.params == self.p.decls[group.first as usize].params,
                    "constructor universe mismatch"
                )
            }
            require!(
                c.induct == n && c.params == info.params && c.idx == pos as u32,
                "bad constructor information"
            );
            let env = self.root(d.params, us);
            let mut ty = self.eval(d.ty, env)?;
            self.sort(ty)?;
            ty = self.open_params(ty, &params, direct)?;
            // Keep the source cursor for the pre-reduction nested pass.
            let (mut raw, mut scope) = (d.ty, env);
            for &p in &params {
                let pi = self.p.expr(raw);
                require!(pi.tag() == PI, "missing constructor parameter");
                raw = pi.b();
                scope = self.push(scope, p);
            }
            let mut fields = Args::new();
            let mut children = Vec::new();
            while let Pi(domain, s) = self.node(ty) {
                let l = self.sort(domain)?;
                require!(
                    b.level == 0 || self.h.levels.leq(l, b.level)?,
                    "constructor field in too high a universe"
                );
                let x = self.arg_local(domain)?;
                let pi = self.p.expr(raw);
                require!(pi.tag() == PI, "missing constructor field");
                if let Some(child) = self.recursive_field(b, domain, x, (pi.a(), scope))? {
                    children.push(child)
                }
                raw = pi.b();
                scope = self.push(scope, x);
                fields.push(x);
                ty = self.inst(s, x)?;
            }
            require!(
                fields.len() == c.fields as usize,
                "constructor field count mismatch"
            );
            let args = self.args(ty);
            require!(
                matches!(self.node(self.head(ty)),Const(k,u) if k==n && u==us)
                    && args.len() == (info.params + info.indices) as usize
                    && args.starts_with(&params),
                "constructor returns the wrong family"
            );
            let result = Args::from_slice(&args[params.len()..]);
            for &i in &result {
                require!(
                    !self.occurs(b, i, false)?,
                    "recursive occurrence in constructor result index"
                )
            }
            constructors.push(Constructor {
                name,
                fields,
                result,
                children,
            });
        }
        let count = constructors.len();
        b.families[index].constructors = constructors;
        Ok(count)
    }
    fn eliminates_into_type(&mut self, b: &Block) -> R<bool> {
        if self.h.levels.nonzero(b.level) {
            return Ok(true);
        }
        if b.families.len() != 1 {
            return Ok(false);
        }
        let ctors = &b.families[0].constructors;
        if ctors.is_empty() {
            return Ok(true);
        }
        if ctors.len() != 1 {
            return Ok(false);
        }
        let c = &ctors[0];
        for &x in &c.fields {
            if !c.result.contains(&x) && !self.prop(self.local_type(x))? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn motive(&mut self, f: &Family, sort: V) -> V {
        let ty = self.apps(f.prefix, &f.indices);
        let target = self.local(ty);
        let body = self.abstract_pi(target, sort);
        let motive = self.pis(&f.indices, body);
        self.local(motive)
    }
    fn branch(&mut self, f: &Family, i: usize, c: &Constructor, motives: &[V]) -> V {
        let h = self.v(Const(c.name, f.levels));
        let k = self.apps(h, &f.params);
        let value = self.apps(k, &c.fields);
        let target = self.apps(motives[i], &c.result);
        let mut out = self.app(target, value);
        for child in c.children.iter().rev() {
            let m = self.apps(motives[child.target], &child.indices);
            let arg = self.apps(child.field, &child.binders);
            let ih = self.app(m, arg);
            let ih = self.pis(&child.binders, ih);
            let ih = self.local(ih);
            out = self.abstract_pi(ih, out)
        }
        let ty = self.pis(&c.fields, out);
        self.local(ty)
    }
    fn rule(&mut self, c: &Constructor, minor: V, binders: &[V], recursors: &[V]) -> V {
        let mut body = self.apps(minor, &c.fields);
        for child in &c.children {
            let r = self.apps(recursors[child.target], &child.indices);
            let arg = self.apps(child.field, &child.binders);
            let call = self.app(r, arg);
            let ih = self.lams(&child.binders, call);
            body = self.app(body, ih)
        }
        let body = self.lams(&c.fields, body);
        self.lams(binders, body)
    }
    fn recursors(&mut self, b: Block, ds: &[Decl]) -> R<()> {
        require!(ds.len() == b.families.len(), "missing or extra recursor");
        let params = self.p.lists.get(self.p.decls[b.first as usize].params);
        let large = self.eliminates_into_type(&b)?;
        let k = b.level == 0
            && b.families.len() == 1
            && b.families[0].constructors.len() == 1
            && b.families[0].constructors[0].fields.is_empty();
        let rec_params = self.p.lists.get(ds[0].params);
        require!(
            rec_params.get(usize::from(large)..) == Some(params),
            "wrong recursor universe parameters"
        );
        let level = if large {
            // Lean's init_elim_level chooses u, u_1, u_2, ... . The export
            // must describe the eliminator constructed for this family.
            let mut u = String::from("u");
            for i in 1..=params.len() {
                if !params
                    .iter()
                    .any(|&n| self.p.names.atomic_text(n) == Some(&u))
                {
                    break;
                }
                u = format!("u_{i}");
            }
            require!(
                self.p.names.atomic_text(rec_params[0]) == Some(&u),
                "wrong recursor universe name"
            );
            self.h.levels.param(rec_params[0])
        } else {
            0
        };
        let (us, env) = self.fresh(ds[0]);
        let codomain = self.v(Sort(level));
        let motives: Vec<_> = b
            .families
            .iter()
            .map(|f| self.motive(f, codomain))
            .collect();
        let mut minors = Vec::new();
        for (i, f) in b.families.iter().enumerate() {
            for c in &f.constructors {
                minors.push(self.branch(f, i, c, &motives))
            }
        }
        let mut binders = b.params.to_vec();
        binders.extend_from_slice(&motives);
        binders.extend_from_slice(&minors);
        let mut recursors = Vec::new();
        let mut entries = Vec::new();
        for (i, f) in b.families.iter().enumerate() {
            let name = if i < b.count {
                self.p.names.get(f.name, "rec")
            } else {
                self.p
                    .names
                    .get(b.families[0].name, &format!("rec_{}", i - b.count + 1))
            };
            let d = ds
                .iter()
                .find(|d| Some(d.name) == name)
                .ok_or_else(|| Error::invalid("expected canonical recursor name"))?;
            let Kind::Rec(id) = d.kind else {
                invalid!("missing recursor")
            };
            let r = &self.p.recs[id as usize];
            require!(
                d.params == ds[0].params
                    && r.k == k
                    && r.params as usize == b.params.len()
                    && r.indices as usize == f.indices.len()
                    && r.motives as usize == motives.len()
                    && r.minors as usize == minors.len()
                    && r.rules.len() == f.constructors.len(),
                "inconsistent recursor metadata for {}",
                self.p.names.display(d.name)
            );
            let ty = self.apps(f.prefix, &f.indices);
            let major = self.local(ty);
            let m = self.apps(motives[i], &f.indices);
            let body = self.app(m, major);
            let result = self.abstract_pi(major, body);
            let result = self.pis(&f.indices, result);
            let expected = self.pis(&binders, result);
            let actual = self.eval(d.ty, env)?;
            require!(
                self.same_syntax(expected, actual)?,
                "invalid recursor type {}",
                self.p.names.display(d.name)
            );
            let h = self.v(Const(d.name, us));
            recursors.push(self.apps(h, &binders));
            entries.push(r);
        }
        let mut next = 0;
        for (r, f) in entries.iter().zip(&b.families) {
            for (rule, c) in r.rules.iter().zip(&f.constructors) {
                require!(
                    rule.ctor == c.name && rule.fields as usize == c.fields.len(),
                    "invalid rule metadata"
                );
                let expected = self.rule(c, minors[next], &binders, &recursors);
                let rhs = self.eval(rule.rhs, env)?;
                require!(
                    self.same_syntax(expected, rhs)?,
                    "invalid iota rule for {}",
                    self.p.names.display(c.name)
                );
                next += 1
            }
        }
        Ok(())
    }
    pub(super) fn inductive(&mut self, g: Group) -> R<()> {
        let ds = &self.p.decls[g.first as usize..g.end as usize];
        let count = ds
            .iter()
            .take_while(|d| matches!(d.kind, Kind::Ind(_)))
            .count();
        let us = self.h.levels.fresh(self.p, ds[0].params);
        let mut b = Block {
            syntax: NestedSyntax::default(),
            first: g.first,
            count,
            recursors: ds
                .iter()
                .rev()
                .take_while(|d| matches!(d.kind, Kind::Rec(_)))
                .count(),
            params: Args::new(),
            level: 0,
            families: Vec::new(),
            rec: false,
            reflexive: false,
        };
        for (i, &d) in ds[..count].iter().enumerate() {
            require!(d.params == ds[0].params, "inconsistent universe parameters");
            let (f, l) = self.family(d, us, b.params.clone(), i == 0, true)?;
            if i == 0 {
                b.params = f.params.clone();
                b.level = l
            } else {
                require!(
                    self.h.levels.eq(b.level, l)?,
                    "mutual types in different universes"
                )
            }
            b.families.push(f);
        }
        self.limit = g.first + count as u32;
        let mut ctors = 0;
        let mut i = 0;
        while i < b.families.len() {
            let n = self.constructors(&mut b, i, g)?;
            if i < count {
                ctors += n
            }
            i += 1;
        }
        for d in &ds[..count] {
            let ind = self.p.ind(d.name).unwrap();
            require!(
                ind.nested as usize == b.families.len() - count
                    && b.rec == ind.rec
                    && b.reflexive == ind.reflexive,
                "incorrect induction flags: nested {}, rec {}, reflexive {}",
                b.families.len() - count,
                b.rec,
                b.reflexive
            )
        }
        require!(
            ds.len() >= count + ctors
                && ds[count..count + ctors]
                    .iter()
                    .all(|d| matches!(d.kind, Kind::Ctor(_))),
            "unexpected constructors"
        );
        self.limit = g.end;
        self.recursors(b, &ds[count + ctors..])
    }
}
