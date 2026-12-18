use super::*;

impl Check<'_> {
    /// Alpha comparison for generated types. No unfolding and no proof
    /// irrelevance: projection fields and recursor rules must match exactly.
    pub(super) fn same_syntax(&mut self, a: V, b: V) -> R<bool> {
        self.compare_syntax(&mut rustc_hash::FxHashSet::default(), a, b)
    }

    // A pair can recur on many paths through a shared constructor type.
    // Remember only completed successes within this comparison. A result of
    // definitional equality (which may use proof irrelevance) is insufficient.
    fn compare_syntax(&mut self, seen: &mut rustc_hash::FxHashSet<(V, V)>, a: V, b: V) -> R<bool> {
        if a == b || seen.contains(&(a, b)) {
            return Ok(true);
        }
        self.start()?;
        let ok = match (self.node(a), self.node(b)) {
            (Const(l, u), Const(r, v)) => l == r && self.h.levels.same_args(u, v)?,
            (Sort(l), Sort(r)) => self.h.levels.eq(l, r)?,
            (App(f, _, n), App(g, _, m)) => {
                let mut ok = n == m && self.compare_syntax(seen, f, g)?;
                if ok {
                    for i in 0..n as usize {
                        if !self.compare_syntax(seen, self.slice(a)[i], self.slice(b)[i])? {
                            ok = false;
                            break;
                        }
                    }
                }
                ok
            }
            (LetDef(d, x), LetDef(e, y)) => {
                self.compare_syntax(seen, d, e)? && self.compare_syntax(seen, x, y)?
            }
            (Lam(d, s), Lam(e, t)) | (Pi(d, s), Pi(e, t)) | (Let(d, s), Let(e, t)) => {
                if !self.compare_syntax(seen, d, e)? {
                    false
                } else {
                    // Opening both let bodies with a variable distinguishes
                    // a bound occurrence from a copy of its value.
                    let x = if s.0 & ABS != 0 {
                        s.0 & !ABS
                    } else if t.0 & ABS != 0 {
                        t.0 & !ABS
                    } else if let Let(..) = self.node(a) {
                        self.local(self.let_def(d).0)
                    } else {
                        self.local(d)
                    };
                    let l = self.inst(s, x)?;
                    let r = self.inst(t, x)?;
                    self.compare_syntax(seen, l, r)?
                }
            }
            (Proj(n, i, x), Proj(m, j, y)) => {
                n == m && i == j && self.compare_syntax(seen, x, y)?
            }
            (Str(m), Str(n)) => self.p.strings[m as usize] == self.p.strings[n as usize],
            (Big(m), Big(n)) => *self.big(m) == *self.big(n),
            _ => false,
        };
        self.depth -= 1;
        if ok
            && matches!(
                self.node(a),
                App(..) | Pi(..) | Lam(..) | Let(..) | LetDef(..) | Proj(..)
            )
        {
            seen.insert((a, b));
        }
        Ok(ok)
    }
    #[inline]
    pub(super) fn eq(&mut self, a: V, b: V) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        let key = (a.min(b), a.max(b));
        if let Some(&v) = self.h.equal.get(&key) {
            return Ok(v);
        }
        self.start()?;
        let before = self.steps;
        let compared = self.compare(a, b);
        if self.trace && self.steps - before > 100000 {
            eprintln!(
                "SLOW {} d{} {}:{} ~ {}:{} result {:?} budget {}",
                self.steps - before,
                self.depth,
                self.describe(self.head(a), 1),
                self.describe(a, 3),
                self.describe(self.head(b), 1),
                self.describe(b, 3),
                compared.as_ref().ok(),
                self.budget != u64::MAX
            );
        }
        let yes = compared?;
        self.depth -= 1;
        if self.trace && !yes && self.steps < 500000 && self.depth < 70 {
            eprintln!(
                "NOT d{} {} {}..{} {}..{}",
                self.depth,
                self.steps,
                a,
                self.describe(a, 4),
                b,
                self.describe(b, 4)
            )
        }
        self.h.equal.insert(key, yes);
        Ok(yes)
    }
    fn eq_binders(&mut self, d: V, s: Scope, e: V, t: Scope) -> R<bool> {
        if !self.eq(d, e)? {
            return Ok(false);
        }
        let x = self.eigen(d, merge(self.scope_top(s), self.scope_top(t)));
        let l = self.inst(s, x)?;
        let r = self.inst(t, x)?;
        self.eq(l, r)
    }
    // Locate a recursor's major premise without unfolding its arguments.
    // For a direct wrapper such as casesOn, the major is the final argument
    // of the saturated recursor in its body, not necessarily the last binder.
    fn case_major(&self, v: V) -> Option<usize> {
        let Const(k, _) = self.node(self.head(v)) else {
            return None;
        };
        match self.p.get(k)?.kind {
            Kind::Rec(i) => Some(self.p.recs[i as usize].major()),
            Kind::Def { rhs, .. } => {
                let mut e = self.p.expr(rhs);
                let mut binders = 0usize;
                while e.tag() == LAM {
                    binders += 1;
                    e = self.p.expr(e.b());
                }
                if e.tag() != APP {
                    return None;
                }
                let arg = self.p.expr(e.b());
                if arg.tag() != BVAR {
                    return None;
                }
                let mut arity = 0;
                while e.tag() == APP {
                    arity += 1;
                    e = self.p.expr(e.a());
                }
                if e.tag() == CONST
                    && let Kind::Rec(i) = self.p.get(e.a())?.kind
                    && arity == self.p.recs[i as usize].major() + 1
                {
                    return binders.checked_sub(arg.b() as usize + 1);
                }
                None
            }
            _ => None,
        }
    }
    // Only prefer iota when both sides already expose the same constructor.
    // A fold can also be a direct recursor wrapper. Forcing its input just
    // to compare two predicates can exhaust the probe and expand the fold.
    fn case_split(&self, a: V, b: V) -> bool {
        let Some(pos) = self.case_major(a) else {
            return false;
        };
        let Some(&major) = self.slice(a).get(pos) else {
            return false;
        };
        self.slice(b).get(pos) == Some(&major)
            && match self.node(self.head(major)) {
                Const(c, _) => self.p.ctor(c).is_some(),
                Small(0) => true,
                _ => false,
            }
    }
    // When probing under a binder, an early argument may contain an
    // arbitrarily expensive computation. A later pair of distinct literals
    // or constructors suggests trying reduction first. In particular,
    // elaborated numerals have a common head with a literal argument.
    // Neither that head nor the enclosing function need be injective.
    fn different_tags(&self, x: V, y: V) -> bool {
        if x == y || self.top(x) != 0 || self.top(y) != 0 {
            return false;
        }
        match (self.node(self.head(x)), self.node(self.head(y))) {
            (Small(i), Small(j)) => i != j,
            (Const(f, _), Const(g, _)) if f != g => {
                self.p.ctor(f).is_some() && self.p.ctor(g).is_some()
            }
            (Const(..), Const(..)) => self.slice(x).iter().zip(self.slice(y)).any(|(&l, &r)| {
                l != r && matches!((self.node(l), self.node(r)), (Small(_), Small(_)))
            }),
            _ => false,
        }
    }
    // Try a potentially costly congruence step, then change direction if it
    // did not settle quickly. Interrupted comparisons are never memoized.
    fn speculate(&mut self, a: V, b: V, congr: bool) -> R<Option<bool>> {
        // On data, comparing the arguments can avoid forcing a large open
        // computation just to discover both recursors are stuck. On proofs
        // this can skip a one-sided iota step (e.g. Acc.rec on a theorem
        // versus an opaque proof). Require a visibly non-Prop family before
        // taking the shortcut. Polymorphic and empty families stay conservative.
        if congr
            && let Const(n, _) = self.node(self.head(a))
            && let Some(Kind::Rec(i)) = self.p.get(n).map(|d| d.kind)
        {
            let rec = &self.p.recs[i as usize];
            let pos = rec.major();
            if self.slice(a).get(pos) != self.slice(b).get(pos)
                && !rec
                    .rules
                    .first()
                    .and_then(|rule| self.p.ctor(rule.ctor))
                    .and_then(|ctor| self.p.get(ctor.induct))
                    .is_some_and(|family| self.p.returns_type(family.ty))
            {
                return Ok(None);
            }
        }
        if self.budget != u64::MAX {
            // A discarded branch can consume the whole attempt. For
            // ordinary higher-order calls, however, comparing predicates
            // first can avoid evaluating a whole collection.
            if !congr
                || (self.top(a) != 0
                    && self.top(b) != 0
                    && self
                        .slice(a)
                        .iter()
                        .zip(self.slice(b))
                        .any(|(&x, &y)| self.different_tags(x, y)))
                || (self.slice(a).iter().zip(self.slice(b)).any(|(&x, &y)| {
                    x != y && (matches!(self.node(x), Lam(..)) || matches!(self.node(y), Lam(..)))
                }) && self.case_split(a, b))
            {
                return Ok(None);
            }
            return self.eq_args(a, b).map(Some);
        }
        self.probe(|c| {
            let result = if congr { c.eq_args(a, b) } else { c.eq(a, b) };
            result.map(Some)
        })
    }

    fn probe<T>(&mut self, compare: impl FnOnce(&mut Self) -> R<Option<T>>) -> R<Option<T>> {
        if self.budget != u64::MAX {
            // Nested searches share the original attempt, including its
            // stopping point. Only the outermost call restores the depth.
            return compare(self);
        }
        let depth = self.depth;
        self.budget = self.steps + 3072;
        let r = compare(self);
        let expired = self.steps >= self.budget;
        self.budget = u64::MAX;
        self.depth = depth;
        if expired { Ok(None) } else { r }
    }
    // Both applications have the same head. After conversion succeeds for
    // the prefix, the next arguments necessarily have convertible types. If
    // the argument inhabits Prop there is no need to compare proof terms.
    fn proof_argument(&mut self, x: V) -> R<bool> {
        match self.node(self.head(x)) {
            Const(n, _) => match self.p.get(n).map(|d| d.kind) {
                Some(Kind::Thm(_)) => return Ok(true),
                Some(Kind::Ind(_)) => return Ok(false),
                _ => {}
            },
            Sort(_) | Small(_) | Big(_) | Str(_) | Pi(..) => return Ok(false),
            _ => {}
        }
        let ty = self.known_type(x)?;
        if matches!(self.node(ty), Sort(_)) {
            return Ok(false);
        }
        self.prop(ty)
    }
    // Only for open applications of the same reducible head at the same
    // universe levels. False means "try reduction", never "unequal".
    fn try_open_call(&mut self, a: V, b: V, d: Decl) -> R<bool> {
        let len = self.slice(a).len();
        if len != self.slice(b).len() {
            return Ok(false);
        }
        // Lean unfolds abbreviations before comparing their arguments.
        let mut lam = match d.kind {
            Kind::Def {
                height: u32::MAX, ..
            } => return Ok(false),
            Kind::Def { rhs, .. } => self.p.expr(rhs),
            _ => Expr::BAD,
        };
        let mut first_open = None;
        for i in 0..len {
            let x = self.slice(a)[i];
            let y = self.slice(b)[i];
            if x != y {
                if lam.tag() == LAM && self.p.uses[lam.b() as usize] & 1 == 0 {
                    // The body discards this argument. Let beta remove it.
                    return Ok(false);
                }
                if self.top(x) != 0 || self.top(y) != 0 {
                    first_open.get_or_insert(i);
                }
            }
            if lam.tag() == LAM {
                lam = self.p.expr(lam.b());
            }
        }
        // Like Lean's lazy delta step, look for a disagreement from the right.
        // Only compare arguments out of order at identical inferred types.
        // Skip dependent pairs but keep looking for an independent scrutinee.
        let mut dependent = false;
        if let Some(first) = first_open.filter(|&i| i + 1 < len) {
            let hint = self.probe(|c| {
                for i in (first + 1..len).rev() {
                    let x = c.slice(a)[i];
                    let y = c.slice(b)[i];
                    if x == y {
                        continue;
                    }
                    if c.known_type(x)? != c.known_type(y)? {
                        dependent = true;
                        continue;
                    }
                    if !c.eq(x, y)? {
                        return Ok(Some(false));
                    }
                }
                Ok(Some(true))
            });
            match hint {
                Ok(Some(false)) => return Ok(false),
                // Expiring the look-ahead says nothing about equality. An
                // expensive independent pair can still match in binder order.
                Ok(_) => {}
                Err(e) if e.kind() != crate::ErrorKind::Unsupported => return Err(e),
                Err(_) => dependent = true,
            }
        }
        // For a regular definition, finish ordered congruence regardless of
        // its result type. Unfolding midway can force a shared open argument
        // that neither side needs to inspect. Recursors still need the
        // conservative major-premise check in speculate.
        if !dependent && matches!(d.kind, Kind::Def { .. }) {
            self.eq_args(a, b)
        } else {
            Ok(self.speculate(a, b, true)? == Some(true))
        }
    }
    fn eq_args(&mut self, a: V, b: V) -> R<bool> {
        let f = self.head(a);
        let g = self.head(b);
        let n = self.slice(a).len();
        if n != self.slice(b).len() {
            return Ok(false);
        }
        if f != g {
            match (self.node(f), self.node(g)) {
                (Const(k, u), Const(l, v)) if k == l && self.h.levels.same_args(u, v)? => {}
                (Proj(k, i, x), Proj(l, j, y)) if k == l && i == j && self.eq(x, y)? => {}
                _ => return Ok(false),
            }
        }
        for i in 0..n {
            let x = self.slice(a)[i];
            let y = self.slice(b)[i];
            if x == y || self.proof_argument(x)? {
                continue;
            }
            if !self.eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    // An eliminator may force a large input. First look through wrappers
    // on the other side for a common application. Only a confirmed match
    // settles the comparison. A miss leaves both original terms folded.
    fn exposes(&mut self, target: V, term: V) -> R<bool> {
        if self.major_input(target).is_none()
            || self.delta_height(term).is_none()
            || self.numeric(term)
        {
            return Ok(false);
        }
        let candidate = self.probe(|c| {
            let mut t = term;
            // A cached delta need not increment steps.
            for _ in c.steps..c.budget {
                if c.delta_height(t).is_some() && !c.numeric(t) {
                    t = c.delta(t)?;
                } else if matches!(c.node(c.head(t)), Lam(..))
                    || c.major_input(t).is_some_and(|m| c.is_constructor(m))
                {
                    let Some(next) = c.core_step(t)? else { break };
                    t = next;
                } else {
                    break;
                }
                if t == target {
                    break;
                }
            }
            Ok(Some(t))
        })?;
        let Some(other) = candidate else {
            return Ok(false);
        };
        // A common recursor name alone can lead a nested comparison into
        // branches that neither side selects. Leave the enclosing probe
        // room to reduce those calls instead. Still check all arguments.
        Ok(target == other
            || ((self.budget == u64::MAX || self.shares_elimination(target, other))
                && self.speculate(target, other, true)? == Some(true)))
    }
    // Unfold a wrapper before its open argument. A recursive call on a
    // subtree often has the same head as the opposite side, but different
    // arguments. Only change direction on a confirmed common application.
    fn wraps(&mut self, term: V, other: V, earlier: impl Iterator<Item = V> + Clone) -> R<bool> {
        for i in 0..self.slice(term).len() {
            let arg = self.slice(term)[i];
            if self.top(arg) == 0 || !matches!(self.node(arg), App(..)) {
                continue;
            }
            for candidate in std::iter::once(other).chain(earlier.clone()) {
                if arg == candidate
                    || (self.head(arg) == self.head(candidate)
                        && self.speculate(arg, candidate, true)? == Some(true))
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn compare(&mut self, mut a: V, mut b: V) -> R<bool> {
        if self.steps >= 3072
            && self.budget == u64::MAX
            && self.top(a) == 0
            && self.top(b) == 0
            && matches!(
                (self.node(a), self.node(b)),
                (Const(_, 0), App(..)) | (App(..), Const(_, 0)) | (Const(_, 0), Const(_, 0))
            )
            && self.delta_height(a).is_some()
            && self.delta_height(b).is_some()
        {
            let t = self.known_type(a)?;
            if let Const(k, _) = self.node(self.head(t))
                && self.structure(k).is_some()
                && self.known_type(b)? == t
                && self.separated(a, b)
            {
                return Ok(false);
            }
        }
        let mut proof_tested = false;
        let mut observed = false;
        let mut path: SmallVec<[(V, V); 12]> = SmallVec::new();
        loop {
            // The reduced sides may meet at different iterations, even
            // inside a congruence probe. Compare exact interned values
            // before attempting to force either of them any further.
            if a == b || path.iter().rev().any(|&(l, r)| l == b || r == a) {
                return Ok(true);
            }
            match (self.node(a), self.node(b)) {
                (Sort(l), Sort(r)) => return self.h.levels.eq(l, r),
                (Pi(d, s), Pi(e, t)) | (Lam(d, s), Lam(e, t)) => {
                    return self.eq_binders(d, s, e, t);
                }
                (Small(i), Small(j)) => return Ok(i == j),
                (Big(i), Big(j)) => return Ok(*self.big(i) == *self.big(j)),
                (Str(i), Str(j)) => {
                    return Ok(self.p.strings[i as usize] == self.p.strings[j as usize]);
                }
                // There is no competing unfolding for a common inductive
                // type constructor. A speculative check here would interrupt
                // closed computations, then repeat them in the general path.
                (App(f, ..), App(g, ..))
                    if f == g
                        && self.budget == u64::MAX
                        && matches!(self.node(f), Const(k,_) if self.p.ind(k).is_some()) =>
                {
                    return self.eq_args(a, b);
                }
                (App(f, ..), App(g, ..))
                    if f == g
                        && self.budget == u64::MAX
                        && self.top(a) != 0
                        && self.top(b) != 0
                        && let Const(k, _) = self.node(f)
                        && let Some(d) = self.p.get(k)
                        && matches!(d.kind, Kind::Def { .. } | Kind::Rec(_)) =>
                {
                    if self.try_open_call(a, b, d)? {
                        return Ok(true);
                    }
                }
                // A local function has no definition to unfold. Speculating
                // here repeatedly restarts the same suffix of a long call
                // chain. Let the ordinary proof and argument checks below
                // handle it once.
                (App(..), App(..))
                    if self.head(a) == self.head(b)
                        && !matches!(
                            self.node(self.head(a)),
                            Lam(..) | Let(..) | LetDef(..) | Local(..)
                        )
                        && self.speculate(a, b, true)? == Some(true) =>
                {
                    return Ok(true);
                }
                // The requested field may itself be a function. Compare
                // both the receivers and the remaining arguments.
                (App(f, ..), App(g, ..))
                    if f != g
                        && let (Proj(n, i, _), Proj(m, j, _)) = (self.node(f), self.node(g))
                        && n == m
                        && i == j
                        && self.speculate(a, b, true)? == Some(true) =>
                {
                    return Ok(true);
                }
                // A single beta step can erase the only difference. Stop
                // at the common result before forcing its recursor.
                (App(f, ..), App(g, ..))
                    if f == g
                        && matches!(self.node(f), Lam(..))
                        && let Some(left) = self.core_step(a)?
                        && Some(left) == self.core_step(b)? =>
                {
                    return Ok(true);
                }
                // Shared receivers suffice. Comparing entire records to
                // completion can force fields the projection discards.
                (Proj(n, i, x), Proj(m, j, y))
                    if n == m && i == j && self.speculate(x, y, false)? == Some(true) =>
                {
                    return Ok(true);
                }
                _ => {}
            }
            // Unfolding two different wrappers can expose a common application
            // at different depths. Compare against the other side's frontier
            // before forcing a large recursor past the common head.
            if self.budget == u64::MAX {
                for &(l, r) in path.iter().rev() {
                    if l != a
                        && self.head(l) == self.head(b)
                        && matches!(self.node(b), App(..))
                        && self.speculate(l, b, true)? == Some(true)
                    {
                        return Ok(true);
                    }
                    if r != b
                        && self.head(r) == self.head(a)
                        && matches!(self.node(a), App(..))
                        && self.speculate(a, r, true)? == Some(true)
                    {
                        return Ok(true);
                    }
                }
            }
            if path.len() < 32 {
                path.push((a, b));
            }
            if !observed && self.budget == u64::MAX {
                // A local in an unused field need not prevent a literal
                // result. Only try an open term against a concrete numeral,
                // at a primitive head. The machine uses a short probe and
                // gets stuck if the value actually depends on the local.
                let candidate = |t, other| {
                    matches!(self.node(t), App(..) | Let(..) | Proj(..))
                        && (locals::closed(self.top(t))
                            || (self.numeric(t) && matches!(self.node(other), Small(_))))
                };
                let side = if self.scalar(a) && candidate(b, a) {
                    Some(&mut b)
                } else if self.scalar(b) && candidate(a, b) {
                    Some(&mut a)
                } else {
                    None
                };
                if let Some(t) = side {
                    observed = true;
                    if let Some(v) = self.compute(*t)?
                        && v != *t
                    {
                        *t = v;
                        continue;
                    }
                }
            }
            if self.trace
                && (self.steps < 500000 && self.depth < 70
                    || self.depth >= 256 && self.depth % 2048 < 4)
            {
                eprintln!(
                    "{} d{} {}.{}:{} =? {}.{}:{}",
                    self.steps,
                    self.depth,
                    a,
                    self.describe(self.head(a), 2),
                    self.describe(a, 4),
                    b,
                    self.describe(self.head(b), 2),
                    self.describe(b, 4)
                );
            }
            if !proof_tested
                && !matches!(self.node(a), Sort(_) | Pi(..) | Small(_) | Big(_) | Str(_))
                && !matches!(self.node(b), Sort(_) | Pi(..) | Small(_) | Big(_) | Str(_))
            {
                proof_tested = true;
                let t = self.known_type(a)?;
                if self.prop(t)? {
                    let s = self.known_type(b)?;
                    return self.eq(t, s);
                }
            }
            if (self.delta_height(a).is_some() && self.literal_eta(b, a)?)
                || (self.delta_height(b).is_some() && self.literal_eta(a, b)?)
            {
                return Ok(true);
            }
            if self.exposes(a, b)? || self.exposes(b, a)? {
                return Ok(true);
            }
            let left = self.core(a)?;
            let right = self.core(b)?;
            if left != a || right != b {
                a = left;
                b = right;
                continue;
            }
            match (self.node(a), self.node(b)) {
                (Lam(d, s), _) => return self.eta(d, s, b),
                (_, Lam(d, s)) => return self.eta(d, s, a),
                _ => {}
            }
            let (ha, hb) = (self.delta_height(a), self.delta_height(b));
            let na = self.numeric(a);
            let nb = self.numeric(b);
            if na
                && nb
                && !observed
                && self.steps >= 3072
                && self.budget == u64::MAX
                && self.top(a) == 0
                && self.top(b) == 0
            {
                observed = true;
                if let Some(x) = self.compute(a)?
                    && self.scalar(x)
                    && let Some(y) = self.compute(b)?
                    && self.scalar(y)
                {
                    a = x;
                    b = y;
                    continue;
                }
            }
            if na && !nb && hb.is_some() {
                b = self.delta(b)?;
                continue;
            }
            if nb && !na && ha.is_some() {
                a = self.delta(a)?;
                continue;
            }
            // Keep local definitions symbolic while comparing two expressions.
            // For example, succ x and x + 1 can meet without computing x.
            // A concrete scalar on either side can demand the actual value.
            let free = merge(self.top(a), self.top(b));
            let evaluate =
                free == 0 || (locals::closed(free) && (self.scalar(a) || self.scalar(b)));
            if na
                && evaluate
                && let Some(v) = self.reduce_nat(a)?
                && v != a
            {
                a = v;
                continue;
            }
            if nb
                && evaluate
                && let Some(v) = self.reduce_nat(b)?
                && v != b
            {
                b = v;
                continue;
            }
            if ha.is_none() && hb.is_none() && self.eq_args(a, b)? {
                return Ok(true);
            }
            if ha.is_some() || hb.is_some() {
                if self.top(a) != 0 && self.top(b) != 0 && self.head(a) != self.head(b) {
                    let left = ha.is_some() && self.wraps(a, b, path.iter().map(|&(_, r)| r))?;
                    let right = hb.is_some() && self.wraps(b, a, path.iter().map(|&(l, _)| l))?;
                    if left != right {
                        if left {
                            a = self.delta(a)?;
                        } else {
                            b = self.delta(b)?;
                        }
                        continue;
                    }
                }
                if ha >= hb {
                    a = self.delta(a)?
                }
                if hb >= ha {
                    b = self.delta(b)?
                }
                continue;
            }
            match (self.node(a), self.node(b)) {
                (Small(_) | Big(_) | Str(_), _) => {
                    let x = self.expand_literal(a)?;
                    return if x == a {
                        Ok(false)
                    } else {
                        self.eq_args(x, b)
                    };
                }
                (_, Small(_) | Big(_) | Str(_)) => {
                    let y = self.expand_literal(b)?;
                    return if y == b {
                        Ok(false)
                    } else {
                        self.eq_args(a, y)
                    };
                }
                _ => {}
            }
            if self.struct_eta(a, b)? || self.struct_eta(b, a)? {
                return Ok(true);
            }
            // Values of a nonrecursive structure without fields are unique.
            if !matches!(self.node(a), Sort(_) | Pi(..)) {
                let ty = self.known_type(a)?;
                let w = self.whnf(ty)?;
                if let Const(n, _) = self.node(self.head(w))
                    && let Some((_, 0)) = self.structure(n)
                {
                    let t = self.known_type(b)?;
                    return self.eq(w, t);
                }
            }
            return Ok(false);
        }
    }
    fn eta(&mut self, domain: V, s: Scope, v: V) -> R<bool> {
        let ty = self.known_type(v)?;
        let ty = self.whnf(ty)?;
        let Pi(d, _) = self.node(ty) else {
            return Ok(false);
        };
        if !self.eq(domain, d)? {
            return Ok(false);
        }
        let x = self.eigen(domain, merge(self.scope_top(s), self.top(v)));
        let a = self.inst(s, x)?;
        let b = self.app(v, x);
        self.eq(a, b)
    }
    // Recognize a structure built back from the projections of the
    // other term before unfolding that term. The projection wrappers can
    // take one delta step. Never force the projected object here.
    fn literal_eta(&mut self, v: V, x: V) -> R<bool> {
        let Const(n, _) = self.node(self.head(v)) else {
            return Ok(false);
        };
        let Some(c) = self.p.ctor(n) else {
            return Ok(false);
        };
        let owner = c.induct;
        if c.fields == 0
            || self.structure(owner).is_none()
            || self.slice(v).len() != (c.params + c.fields) as usize
        {
            return Ok(false);
        }
        for i in 0..c.fields {
            let field = self.slice(v)[(c.params + i) as usize];
            let r = if matches!(self.node(field), Proj(..)) {
                field
            } else if self.slice(field).last() == Some(&x) {
                self.delta(field)?
            } else {
                return Ok(false);
            };
            if !matches!(self.node(r),Proj(k,j,t) if k==owner && j==i && t==x) {
                return Ok(false);
            }
        }
        let t = self.known_type(v)?;
        let s = self.known_type(x)?;
        self.same_syntax(t, s)
    }
    fn struct_eta(&mut self, v: V, x: V) -> R<bool> {
        let Const(n, _) = self.node(self.head(v)) else {
            return Ok(false);
        };
        let Some(c) = self.p.ctor(n) else {
            return Ok(false);
        };
        let owner = c.induct;
        if self.structure(owner).is_none() {
            return Ok(false);
        }
        let args = self.args(v);
        if args.len() != (c.params + c.fields) as usize {
            return Ok(false);
        }
        let t = self.known_type(v)?;
        let s = self.known_type(x)?;
        if !self.eq(t, s)? {
            return Ok(false);
        }
        for i in 0..c.fields {
            let p = self.v(Proj(owner, i, x));
            if !self.eq(args[(c.params + i) as usize], p)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wrap(c: &mut Check<'_>, ty: V, value: V) -> V {
        let def = c.v(LetDef(ty, value));
        let x = c.local(ty);
        c.v(Let(def, Scope(ABS | x, x)))
    }

    #[test]
    fn conversion_only_demands_a_let_value_when_needed() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let add = c.v(Const(p.names.lookup("Nat.add").unwrap(), 0));
        let succ = c.v(Const(c.prim.succ, 0));
        let one = c.v(Small(1));
        let two = c.v(Small(2));
        let four = c.v(Small(4));
        let value = c.apps(add, &[one, two]);
        let x = c.v(LetDef(nat, value));
        let left = c.app(succ, x);
        let right = c.apps(add, &[x, one]);
        assert!(c.eq(left, right).unwrap());
        assert_eq!(c.h.memo[value as usize].wh, 0);

        // The scalar machine and ordinary reduction must agree. A different
        // local with the same type must not inherit the previous result.
        assert_eq!(c.compute(right).unwrap(), Some(four));
        assert_eq!(c.reduce_nat(right).unwrap(), Some(four));
        assert!(c.eq(left, four).unwrap());
        let y = c.v(LetDef(nat, two));
        let other = c.app(succ, y);
        assert!(!c.eq(left, other).unwrap());
    }

    #[test]
    fn wrappers_distinguish_a_common_call_from_recursion_on_a_subterm() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let x = c.local(nat);
        let add = c.v(Const(p.names.lookup("Nat.add").unwrap(), 0));
        let succ = c.v(Const(c.prim.succ, 0));
        let one = c.v(Small(1));
        let small = c.apps(add, &[one, x]);
        let parent = c.app(succ, x);
        let large = c.apps(add, &[one, parent]);
        let delayed = wrap(&mut c, nat, x);
        let same = c.apps(add, &[one, delayed]);
        let wrapped = c.app(succ, small);
        assert!(!c.wraps(wrapped, large, std::iter::empty()).unwrap());
        assert!(c.wraps(wrapped, same, std::iter::empty()).unwrap());
        assert!(c.wraps(wrapped, large, std::iter::once(same)).unwrap());
    }

    #[test]
    fn open_arithmetic_does_not_expand_a_large_common_operand() {
        on_worker_stack(|| {
            let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
            let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
            let naturals = compute::Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            c.limit = p.decls.len() as u32;
            let nat = c.v(Const(c.prim.nat, 0));
            let add = c.v(Const(p.names.lookup("Nat.add").unwrap(), 0));
            let x = c.local(nat);
            let y = c.local(nat);
            let motive = c.abstract_lam(x, nat);
            let step = c.lams(&[x, y], y);
            let levels = c.h.levels.lists.intern(&[1]);
            let rec = c.v(Const(p.names.lookup("Nat.rec").unwrap(), levels));
            // Make the comparison outlast a speculative congruence probe.
            let count = c.v(Small(8192));
            let delayed = c.apps(rec, &[motive, x, step, count]);
            let n = c.v(Small(131_072));
            let left = c.apps(add, &[delayed, n]);
            let right = c.apps(add, &[x, n]);
            // A syntactic difference in the last argument is not enough
            // to justify unfolding either outer call. Their addends agree.
            let prev = c.v(Small(131_071));
            let one = c.v(Small(1));
            let equivalent = c.apps(add, &[prev, one]);
            let disguised = c.apps(add, &[delayed, equivalent]);
            assert!(c.eq(disguised, right).unwrap());
            assert_eq!(c.h.memo[disguised as usize].delta, 0);
            assert!(c.eq(left, right).unwrap());
            assert!(c.steps < 100_000, "expanded the common addend");
            let two = c.v(Small(2));
            let first = c.apps(add, &[x, one]);
            let twice = c.apps(add, &[first, one]);
            let direct = c.apps(add, &[x, two]);
            let other = c.apps(add, &[y, two]);
            assert!(c.eq(twice, direct).unwrap());
            assert!(!c.eq(direct, other).unwrap());
        });
    }

    #[test]
    fn conversion_can_meet_before_an_open_argument_in_either_direction() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        for reverse in [false, true] {
            let mut c = Check::for_test(&p, &naturals);
            c.limit = p.decls.len() as u32;
            let nat = c.v(Const(c.prim.nat, 0));
            let x = c.local(nat);
            let y = c.local(nat);
            let motive = c.abstract_lam(x, nat);
            let step = c.lams(&[x, y], y);
            let levels = c.h.levels.lists.intern(&[1]);
            let rec = c.v(Const(p.names.lookup("Nat.rec").unwrap(), levels));
            let count = c.v(Small(256));
            let q = c.apps(rec, &[motive, x, step, count]);
            let add = c.v(Const(p.names.lookup("Nat.add").unwrap(), 0));
            let one = c.v(Small(1));
            let n = c.v(Small(63));
            let next = c.v(Small(64));
            // (q + n) + 1 and q + (n+1) meet at succ (q + n).
            // Comparing q + n to q first needlessly forces q.
            let sum = c.apps(add, &[q, n]);
            let a = c.apps(add, &[sum, one]);
            let b = c.apps(add, &[q, next]);
            let (a, b) = if reverse { (b, a) } else { (a, b) };
            assert!(c.eq(a, b).unwrap());
            assert_eq!(c.h.memo[q as usize].wh, 0);
            assert_eq!(c.h.memo[q as usize].core, 0);
            assert!(
                c.steps < 512,
                "forced the common operand in {} steps",
                c.steps
            );
        }
    }

    #[test]
    fn an_independent_major_can_bypass_a_dependent_branch() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let ty = c.v(Sort(1));
        let alpha = c.local(ty);
        let alias = wrap(&mut c, ty, alpha);
        let nat = c.v(Const(c.prim.nat, 0));
        let i = c.local(nat);
        let x = c.local(alpha);
        let y = c.local(alpha);
        let z = c.local(alpha);
        let motive = c.abstract_lam(i, alpha);
        let other = c.abstract_lam(i, alias);
        let step = c.lams(&[i, x], z);
        let levels = c.h.levels.lists.intern(&[1]);
        let rec = c.v(Const(p.names.lookup("Nat.rec").unwrap(), levels));
        let one = c.v(Small(1));
        let two = c.v(Small(2));
        let a = c.apps(rec, &[motive, x, step, one]);
        let b = c.apps(rec, &[other, y, step, two]);
        // The zero branches depend on the differing motives. Both
        // scrutinees have type Nat regardless, and both steps return z.
        assert!(c.eq(a, b).unwrap());
        assert!(!c.h.equal.contains_key(&(x, y)));
        let zero = c.v(Small(0));
        let different = c.apps(rec, &[other, y, step, zero]);
        assert!(!c.eq(a, different).unwrap());
    }

    #[test]
    fn nested_addition_can_meet_without_forcing_the_common_prefix() {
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
        let count = c.v(Small(160));
        let prefix = c.apps(rec, &[motive, x, step, count]);
        let add = c.v(Const(p.names.lookup("Nat.add").unwrap(), 0));
        let succ = c.v(Const(c.prim.succ, 0));
        let zero = c.v(Small(0));
        let one = c.v(Small(1));
        let two = c.v(Small(2));
        let first = c.apps(add, &[prefix, one]);
        let a = c.apps(add, &[first, one]);
        let b = c.apps(add, &[prefix, two]);
        let left = c.app(succ, a);
        let right = c.app(succ, b);
        assert_eq!(c.speculate(left, right, true).unwrap(), Some(true));
        assert_eq!(c.h.memo[prefix as usize].wh, 0);
        assert!(
            c.steps < 512,
            "expanded the common prefix in {} steps",
            c.steps
        );

        // Different literal parameters can still give the same result.
        let a = c.apps(add, &[one, zero]);
        let b = c.apps(add, &[zero, one]);
        assert!(c.different_tags(a, b));
        let left = c.apps(add, &[x, a]);
        let right = c.apps(add, &[x, b]);
        assert!(c.eq(left, right).unwrap());
        let wrong = c.apps(add, &[x, two]);
        assert!(!c.eq(left, wrong).unwrap());
    }

    fn wrapped_naturals() -> (Program, Name, Name) {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let mut p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        // Add wrap : Nat → Nat := fun x => x at the height of Nat.add.
        let nat_name = p.names.lookup("Nat").unwrap();
        let ty = p.get(p.names.lookup("Nat.succ").unwrap()).unwrap().ty;
        let wrap = p.by_name.len() as u32;
        let e = p.exprs.len() as E;
        p.exprs.extend([
            Expr::new(CONST, nat_name, 0),
            Expr::new(BVAR, 0, 0),
            Expr::new(LAM, e, e + 1),
        ]);
        p.uses.extend([0, 1, 0]);
        p.by_name.push(p.decls.len() as u32);
        p.decls.push(Decl {
            name: wrap,
            params: 0,
            ty,
            kind: Kind::Def {
                rhs: e + 2,
                height: 1,
            },
            group: 0,
        });

        let outer = wrap + 1;
        p.by_name.push(p.decls.len() as u32);
        p.decls.push(Decl {
            name: outer,
            ..p.get(wrap).unwrap()
        });
        (p, wrap, outer)
    }

    #[test]
    fn a_wrapper_can_expose_a_recursor_without_running_it() {
        let (p, wrap, outer) = wrapped_naturals();
        let naturals = compute::Naturals::default();
        for reverse in [false, true] {
            let mut c = Check::for_test(&p, &naturals);
            c.limit = p.decls.len() as u32;
            let nat = c.v(Const(c.prim.nat, 0));
            let x = c.local(nat);
            let y = c.local(nat);
            let motive = c.abstract_lam(x, nat);
            let step = c.lams(&[x, y], y);
            let u = c.h.levels.lists.intern(&[1]);
            let rec = c.v(Const(p.names.lookup("Nat.rec").unwrap(), u));
            let n = c.v(Small(8192));
            let call = c.apps(rec, &[motive, x, step, n]);
            let wrap = c.v(Const(wrap, 0));
            let outer = c.v(Const(outer, 0));
            let arg = c.app(wrap, x);
            let same = c.apps(rec, &[motive, arg, step, n]);
            let wrapped = c.app(outer, same);
            let (a, b) = if reverse {
                (wrapped, call)
            } else {
                (call, wrapped)
            };
            assert!(c.eq(a, b).unwrap());
            assert_eq!(c.h.memo[call as usize].core, 0);
            assert_eq!(c.h.memo[same as usize].core, 0);
            // Changing the initial value invalidates congruence even
            // though the head, motive, step and iteration count match.
            let changed = c.apps(rec, &[motive, y, step, n]);
            let different = c.app(outer, changed);
            assert!(!c.exposes(call, different).unwrap());
            assert!(!c.eq(call, different).unwrap());
        }
    }

    #[test]
    fn nested_wrappers_skip_unrelated_branches_but_preserve_shared_folds() {
        let (p, wrap_name, outer) = wrapped_naturals();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let x = c.local(nat);
        let y = c.local(nat);
        let motive = c.abstract_lam(x, nat);
        let zero = c.v(Small(0));
        let one = c.v(Small(1));
        let unused = wrap(&mut c, nat, one);
        let f = c.lams(&[x, y], unused);
        let g = c.lams(&[x, y], zero);
        let levels = c.h.levels.lists.intern(&[1]);
        let rec = c.v(Const(p.names.lookup("Nat.rec").unwrap(), levels));
        let outer = c.v(Const(outer, 0));
        // Both return zero. Comparing f and g as functions would force
        // a computation that the left call discards.
        let a = c.apps(rec, &[motive, zero, f, zero]);
        let id = c.v(Const(wrap_name, 0));
        let hidden_one = c.app(id, one);
        let b = c.apps(rec, &[motive, zero, g, hidden_one]);
        let wrapped = c.app(outer, b);
        assert_eq!(c.speculate(a, wrapped, false).unwrap(), Some(true));
        assert_eq!(c.h.memo[unused as usize].core, 0);

        // Changing the input makes that same branch relevant.
        let changed = c.apps(rec, &[motive, zero, f, one]);
        assert!(!c.eq(changed, wrapped).unwrap());

        // The same operation on a wrapped input still merits congruence.
        let n = c.v(Small(8192));
        let alias = c.app(id, n);
        let left = c.apps(rec, &[motive, zero, g, n]);
        let right = c.apps(rec, &[motive, zero, g, alias]);
        let other = c.app(outer, right);
        assert_eq!(c.speculate(left, other, false).unwrap(), Some(true));
        assert_eq!(c.h.memo[left as usize].core, 0);
        assert_eq!(c.h.memo[right as usize].core, 0);
    }

    #[test]
    fn a_shared_projection_survives_asymmetric_unfolding() {
        let (p, wrap, outer) = wrapped_naturals();
        let nat_name = p.names.lookup("Nat").unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let wrap = c.v(Const(wrap, 0));
        let nat = c.v(Const(nat_name, 0));
        let pair = p.names.lookup("PProd").unwrap();
        let levels = c.h.levels.lists.intern(&[1, 1]);
        let mk = c.v(Const(p.names.lookup("PProd.mk").unwrap(), levels));
        let one = c.v(Small(1));
        let two = c.v(Small(2));
        let record = c.apps(mk, &[nat, nat, one, two]);
        let field = c.v(Proj(pair, 0, record));
        let wrapped = c.app(wrap, field);
        assert_eq!(c.speculate(field, wrapped, false).unwrap(), Some(true));
        assert_eq!(c.h.memo[record as usize].wh, 0);
        // After one simultaneous step (wrap x, outer (wrap x))
        // becomes (x, wrap x). The two paths have already met.
        let outer = c.v(Const(outer, 0));
        let long = c.app(outer, wrapped);
        assert!(c.exposes(field, long).unwrap());
        // Both unfoldings are now cached. With only one step left, leave
        // the original expression for ordinary comparison.
        c.budget = c.steps + 1;
        assert!(!c.exposes(field, long).unwrap());
        c.budget = u64::MAX;
        assert_eq!(c.speculate(wrapped, long, false).unwrap(), Some(true));
        // The ordinary comparison must also expose the projection before
        // forcing its receiver, even outside a congruence probe.
        let chained = c.app(outer, long);
        assert!(c.eq(field, chained).unwrap());
        assert_eq!(c.h.memo[record as usize].wh, 0);

        let other = c.v(Proj(pair, 1, record));
        assert!(!c.exposes(other, long).unwrap());
        assert!(!c.eq(wrapped, other).unwrap());
        let swapped = c.apps(mk, &[nat, nat, two, one]);
        let different = c.v(Proj(pair, 0, swapped));
        assert!(!c.exposes(different, long).unwrap());
        assert!(!c.eq(long, different).unwrap());
    }

    #[test]
    fn a_projected_function_still_checks_its_arguments() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let x = c.local(nat);
        let function = c.abstract_pi(x, nat);
        let pair = p.names.lookup("PProd").unwrap();
        let us = c.h.levels.lists.intern(&[1, 1]);
        let prod = c.v(Const(pair, us));
        let ty = c.apps(prod, &[function, function]);
        let record = c.local(ty);
        let other = c.local(ty);
        let wrapped = wrap(&mut c, ty, record);
        let mut call = |base, field, arg| {
            let f = c.v(Proj(pair, field, base));
            let n = c.v(Small(arg));
            c.app(f, n)
        };
        let a = call(record, 0, 1);
        let b = call(wrapped, 0, 1);
        let changed_arg = call(wrapped, 0, 2);
        let changed_field = call(wrapped, 1, 1);
        let changed_record = call(other, 0, 1);
        assert!(c.eq(a, b).unwrap());
        assert_eq!(c.h.memo[record as usize].wh, 0);
        assert_eq!(c.h.memo[wrapped as usize].wh, 0);
        for different in [changed_arg, changed_field, changed_record] {
            assert!(!c.eq(a, different).unwrap());
        }
    }

    #[test]
    fn beta_can_erase_a_difference_before_forcing_the_common_body() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let x = c.local(nat);
        let y = c.local(nat);
        let z = c.local(nat);
        let motive = c.abstract_lam(x, nat);
        let step = c.lams(&[x, y], y);
        let levels = c.h.levels.lists.intern(&[1]);
        let rec = c.v(Const(p.names.lookup("Nat.rec").unwrap(), levels));
        let count = c.v(Small(512));
        let body = c.apps(rec, &[motive, x, step, count]);
        let ignore = c.abstract_lam(z, body);
        let a = c.app(ignore, x);
        let b = c.app(ignore, y);
        assert!(c.eq(a, b).unwrap());
        assert_eq!(c.h.memo[body as usize].core, 0);
        let keep = c.lams(&[z, x], x);
        let a = c.apps(keep, &[x, x]);
        let b = c.apps(keep, &[y, y]);
        assert!(!c.eq(a, b).unwrap());
    }

    #[test]
    fn projection_of_a_shared_wrapper_only_needs_the_requested_field() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let mut p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        // Add keep : (A : Type) → A → A so both records have the same
        // open, reducible head. The unselected fields take a long time to
        // reduce and ultimately differ.
        let keep = p.by_name.len() as u32;
        let e = p.exprs.len() as E;
        p.exprs.extend([
            Expr::new(SORT, 0, 1),
            Expr::new(BVAR, 0, 0),
            Expr::new(BVAR, 0, 1),
            Expr::new(PI, e + 1, e + 2),
            Expr::new(PI, e, e + 3),
            Expr::new(LAM, e + 1, e + 1),
            Expr::new(LAM, e, e + 5),
        ]);
        p.uses.extend([0, 1, 2, 1, 0, 1, 0]);
        p.by_name.push(p.decls.len() as u32);
        p.decls.push(Decl {
            name: keep,
            params: 0,
            ty: e + 4,
            kind: Kind::Def {
                rhs: e + 6,
                height: 1,
            },
            group: 0,
        });
        let naturals = compute::Naturals::default();
        for index in [0, 1] {
            let mut c = Check::for_test(&p, &naturals);
            c.limit = p.decls.len() as u32;
            c.declaration(p.get(keep).unwrap()).unwrap();
            let nat = c.v(Const(c.prim.nat, 0));
            let x = c.local(nat);
            let y = c.local(nat);
            let motive = c.abstract_lam(x, nat);
            let step = c.lams(&[x, y], y);
            let u = c.h.levels.lists.intern(&[1]);
            let rec = c.v(Const(p.names.lookup("Nat.rec").unwrap(), u));
            let count = c.v(Small(16384));
            let a = c.apps(rec, &[motive, x, step, count]);
            let b = c.apps(rec, &[motive, y, step, count]);
            let pair = p.names.lookup("PProd").unwrap();
            let us = c.h.levels.lists.intern(&[1, 1]);
            let prod = c.v(Const(pair, us));
            let ty = c.apps(prod, &[nat, nat]);
            let mk = c.v(Const(p.names.lookup("PProd.mk").unwrap(), us));
            let id = c.v(Const(keep, 0));
            let mut select = |live, unused| {
                let mut fields = [live, unused];
                fields.swap(0, index as usize);
                let record = c.apps(mk, &[nat, nat, fields[0], fields[1]]);
                let wrapped = c.apps(id, &[ty, record]);
                c.v(Proj(pair, index, wrapped))
            };
            let left = select(x, a);
            let same = select(x, b);
            let different = select(y, a);
            assert!(c.eq(left, same).unwrap());
            assert!(!c.eq(left, different).unwrap());
            assert_eq!(c.h.memo[a as usize].core, 0);
            assert_eq!(c.h.memo[b as usize].core, 0);
        }
    }

    #[test]
    fn a_projection_does_not_force_structural_arithmetic_during_congruence() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        for reverse in [false, true] {
            let mut c = Check::for_test(&p, &naturals);
            c.limit = p.decls.len() as u32;
            let nat = c.v(Const(c.prim.nat, 0));
            let pair = p.names.lookup("PProd").unwrap();
            let levels = c.h.levels.lists.intern(&[1, 1]);
            let mk = c.v(Const(p.names.lookup("PProd.mk").unwrap(), levels));
            let one = c.v(Small(1));
            let n = c.v(Small(131_072));
            let expected = c.v(Small(131_073));
            let record = c.apps(mk, &[nat, nat, expected, n]);
            let add = c.v(Const(p.names.lookup("Nat.add").unwrap(), 0));
            let sum = c.apps(add, &[one, n]);
            for i in 0..2 {
                let field = c.v(Proj(pair, i, record));
                let (a, b) = if reverse { (sum, field) } else { (field, sum) };
                assert_eq!(c.speculate(a, b, false).unwrap(), Some(i == 0));
                assert!(c.steps < 512, "expanded the sum in {} steps", c.steps);
            }
        }
    }

    #[test]
    fn a_failed_projection_shortcut_keeps_user_functions_folded() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let mut p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        // Copy the recursive definition without its arithmetic primitive.
        let slow = p.by_name.len() as u32;
        p.by_name.push(p.decls.len() as u32);
        p.decls.push(Decl {
            name: slow,
            ..p.get(p.names.lookup("Nat.add").unwrap()).unwrap()
        });
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let pair = p.names.lookup("PProd").unwrap();
        let levels = c.h.levels.lists.intern(&[1, 1]);
        let mk = c.v(Const(p.names.lookup("PProd.mk").unwrap(), levels));
        let f = c.v(Const(slow, 0));
        let x = c.local(nat);
        let y = wrap(&mut c, nat, x);
        let n = c.v(Small(8192));
        let left = c.apps(f, &[x, n]);
        let right = c.apps(f, &[y, n]);
        let record = c.apps(mk, &[nat, nat, left, x]);
        let field = c.v(Proj(pair, 0, record));
        assert_eq!(c.speculate(field, right, false).unwrap(), Some(true));
        assert_eq!(c.h.memo[left as usize].delta, 0);
    }

    #[test]
    fn an_open_operand_can_project_a_constant_without_forcing_a_local() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let x = c.local(nat);
        let pair = p.names.lookup("PProd").unwrap();
        let levels = c.h.levels.lists.intern(&[1, 1]);
        let mk = c.v(Const(p.names.lookup("PProd.mk").unwrap(), levels));
        let n = c.v(Small(32));
        let data = c.apps(mk, &[nat, nat, n, x]);
        let first = c.v(Proj(pair, 0, data));
        let second = c.v(Proj(pair, 1, data));
        let add = c.v(Const(p.names.lookup("Nat.add").unwrap(), 0));
        let sum = c.apps(add, &[first, n]);
        let total = c.v(Small(64));
        let different = c.v(Small(65));
        assert_ne!(c.top(sum), 0);
        assert!(c.eq(total, sum).unwrap());
        assert_eq!(c.h.memo[sum as usize].delta, 0);
        assert!(!c.eq(sum, different).unwrap());
        let unknown = c.apps(add, &[second, n]);
        assert_eq!(c.compute(unknown).unwrap(), None);
        assert_eq!(c.h.memo[unknown as usize].wh, 0);
        assert!(!c.eq(total, unknown).unwrap());
    }

    #[test]
    fn nested_congruence_still_compares_function_fields() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let x = c.local(nat);
        let ty = c.abstract_pi(x, nat);
        let zero = c.v(Small(0));
        let body = wrap(&mut c, nat, x);
        let f = c.abstract_lam(x, x);
        let g = c.abstract_lam(x, body);
        let h = c.abstract_lam(x, zero);
        let levels = c.h.levels.lists.intern(&[1, 1]);
        let mk = c.v(Const(p.names.lookup("PProd.mk").unwrap(), levels));
        let a = c.apps(mk, &[ty, nat, f, zero]);
        let b = c.apps(mk, &[ty, nat, g, zero]);
        let d = c.apps(mk, &[ty, nat, h, zero]);
        c.budget = 3072;
        assert_eq!(c.speculate(a, b, true).unwrap(), Some(true));
        assert_eq!(c.speculate(a, d, true).unwrap(), Some(false));
    }

    #[test]
    fn nested_congruence_does_not_evaluate_a_discarded_branch() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let x = c.local(nat);
        let motive = c.abstract_lam(x, nat);
        let zero = c.v(Const(c.prim.zero, 0));
        let one = c.v(Small(1));
        let levels = c.h.levels.lists.intern(&[1]);
        let cases = c.v(Const(p.names.lookup("Nat.casesOn").unwrap(), levels));
        // Comparing the successor branches as arbitrary functions would
        // force the let. Neither branch is reachable at zero.
        let unused = wrap(&mut c, nat, one);
        let f = c.abstract_lam(x, unused);
        let g = c.abstract_lam(x, zero);
        let a = c.apps(cases, &[motive, zero, zero, f]);
        let b = c.apps(cases, &[motive, zero, zero, g]);
        assert_eq!(c.speculate(a, b, false).unwrap(), Some(true));
        assert_eq!(c.h.memo[unused as usize].core, 0);
        // With a successor the same branch is now relevant.
        let succ = c.v(Const(c.prim.succ, 0));
        let s = c.app(succ, zero);
        let left = c.apps(cases, &[motive, s, zero, f]);
        let right = c.apps(cases, &[motive, s, zero, g]);
        assert!(!c.eq(left, right).unwrap());
    }

    #[test]
    fn nested_fold_compares_steps_without_running_the_fold() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let x = c.local(nat);
        let y = c.local(nat);
        let motive = c.abstract_lam(x, nat);
        let zero = c.v(Small(0));
        let count = c.v(Small(8));
        let wrapped = wrap(&mut c, nat, count);
        let identity = c.lams(&[x, y], y);
        let body = wrap(&mut c, nat, y);
        let also_identity = c.lams(&[x, y], body);
        let levels = c.h.levels.lists.intern(&[1]);
        let rec = c.v(Const(p.names.lookup("Nat.rec").unwrap(), levels));
        let a = c.apps(rec, &[motive, zero, identity, count]);
        let b = c.apps(rec, &[motive, zero, also_identity, wrapped]);
        assert_eq!(c.speculate(a, b, false).unwrap(), Some(true));
        assert_eq!(c.h.memo[a as usize].core, 0);
        assert_eq!(c.h.memo[b as usize].core, 0);
    }

    #[test]
    fn compare_data_recursors_before_forcing_their_open_major() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;

        // Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => 0) (f n).
        // Even when f is expensive, comparing f 1 and f (succ 0) only
        // requires comparing the arguments. Observe forcing, not elapsed time.
        let nat = c.v(Const(c.prim.nat, 0));
        let x = c.local(nat);
        let y = c.local(nat);
        let f_ty = c.abstract_pi(x, nat);
        let f = c.local(f_ty);
        let zero = c.v(Small(0));
        let one = c.v(Small(1));
        let succ = c.v(Const(c.prim.succ, 0));
        let succ_zero = c.app(succ, zero);
        let motive = c.abstract_lam(x, nat);
        let step = c.lams(&[x, y], zero);
        let levels = c.h.levels.lists.intern(&[1]);
        let rec = c.v(Const(p.names.lookup("Nat.rec").unwrap(), levels));
        let apply = c.apps(rec, &[motive, zero, step]);
        let a = c.app(f, one);
        let b = c.app(f, succ_zero);
        let left = c.app(apply, a);
        let right = c.app(apply, b);
        assert!(c.eq(left, right).unwrap());
        assert_eq!(c.h.memo[a as usize].wh, 0);
        assert_eq!(c.h.memo[b as usize].wh, 0);

        let other = c.app(f, zero);
        let stuck = c.app(apply, other);
        assert!(!c.eq(left, stuck).unwrap());
        // Failed congruence must still allow iota to settle the comparison.
        let z = c.app(apply, zero);
        let s = c.app(apply, succ_zero);
        assert!(c.eq(z, s).unwrap());
    }

    #[test]
    fn syntax_comparison_visits_shared_pairs_once_and_checks_late_differences() {
        let mut p = Program::default();
        p.strings
            .extend(["same".into(), "same".into(), "other".into()]);
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let f = c.v(Const(1, 0));
        let mut a = c.v(Str(0));
        let mut b = c.v(Str(1));
        let mut different = c.v(Str(2));
        for _ in 0..16 {
            different = c.apps(f, &[b, different]);
            a = c.apps(f, &[a, a]);
            b = c.apps(f, &[b, b]);
        }
        assert!(c.same_syntax(a, b).unwrap());
        assert!(!c.same_syntax(a, different).unwrap());
        assert!(c.steps < 128, "{} steps", c.steps);
    }

    #[test]
    fn local_calls_compare_once_and_preserve_proof_irrelevance() {
        on_worker_stack(|| {
            let p = Program::default();
            let naturals = compute::Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            let prop = c.v(Sort(0));
            let a = c.local(prop);
            let b = c.local(prop);
            let arg = c.local(prop);
            let fn_ty = c.abstract_pi(arg, prop);
            let f = c.local(fn_ty);
            let mut x = a;
            let mut y = wrap(&mut c, prop, a);
            let mut z = b;
            for _ in 0..4096 {
                x = c.app(f, x);
                y = c.app(f, y);
                z = c.app(f, z);
            }
            assert!(c.eq(x, y).unwrap());
            assert!(!c.eq(x, z).unwrap());
            // A loose regression guard for quadratic speculative retries.
            assert!(c.steps < 200_000, "{} steps", c.steps);

            // h : Prop → a. Different inputs still give proofs of a.
            let proof_ty = c.abstract_pi(arg, a);
            let h = c.local(proof_ty);
            let left = c.app(h, a);
            let right = c.app(h, b);
            assert!(c.eq(left, right).unwrap());
        });
    }

    #[test]
    fn same_syntax_and_function_eta_cover_all_term_forms() {
        let mut p = Program::default();
        p.strings
            .extend(["alpha".into(), "alpha".into(), "beta".into()]);
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);

        // Sort level equivalence under same_syntax.
        let u = c.h.levels.param(1);
        let v = c.h.levels.param(2);
        let uv = c.h.levels.max(u, v);
        let vu = c.h.levels.max(v, u);
        let su = c.h.levels.succ(u);
        let s1 = c.v(Sort(uv));
        let s2 = c.v(Sort(vu));
        let s3 = c.v(Sort(su));
        assert!(c.same_syntax(s1, s2).unwrap());
        assert!(!c.same_syntax(s1, s3).unwrap());

        // Strings, Bigs, Lets, Projs.
        let st0 = c.v(Str(0));
        let st1 = c.v(Str(1));
        let st2 = c.v(Str(2));
        assert!(c.same_syntax(st0, st1).unwrap());
        assert!(!c.same_syntax(st0, st2).unwrap());

        let b1 = c.intern_big(BigUint::ONE << 80usize).unwrap();
        let b2 = c.intern_big(BigUint::ONE << 80usize).unwrap();
        let b3 = c.intern_big((BigUint::ONE << 80usize) + 1u32).unwrap();
        assert!(c.same_syntax(b1, b2).unwrap());
        assert!(!c.same_syntax(b1, b3).unwrap());

        let prop = c.v(Sort(0));
        let ty = c.v(Sort(1));
        let let1 = wrap(&mut c, ty, prop);
        let def = c.v(LetDef(ty, prop));
        let binder = c.local(ty);
        let let2 = c.v(Let(def, Scope(ABS | binder, ty)));
        let copy = c.v(Let(def, Scope(ABS | binder, prop)));
        let renamed = wrap(&mut c, ty, prop);
        assert!(c.same_syntax(let1, let1).unwrap());
        assert!(c.same_syntax(let1, renamed).unwrap());
        assert!(!c.same_syntax(let1, copy).unwrap());
        assert!(c.eq(let1, copy).unwrap());
        assert!(!c.same_syntax(let1, let2).unwrap());

        let proj1 = c.v(Proj(1, 0, b1));
        let proj2 = c.v(Proj(1, 0, b2));
        let proj3 = c.v(Proj(1, 1, b1));
        assert!(c.same_syntax(proj1, proj2).unwrap());
        assert!(!c.same_syntax(proj1, proj3).unwrap());

        // Alpha-equivalent Lambdas and domain mismatch via eq_binders.
        let x1 = c.local(ty);
        let x2 = c.local(ty);
        let y = c.local(prop);
        let id1 = c.abstract_lam(x1, x1);
        let id2 = c.abstract_lam(x2, x2);
        let id_prop = c.abstract_lam(y, y);
        assert!(c.same_syntax(id1, id2).unwrap());
        assert!(!c.same_syntax(id1, id_prop).unwrap());
        assert!(c.eq(id1, id2).unwrap());
        assert!(!c.eq(id1, id_prop).unwrap());

        // Function eta: `fun (x : Type) => f x` == `f` for `f : Type -> Type`.
        let fn_ty = c.abstract_pi(x1, ty);
        let f = c.local(fn_ty);
        let fx = c.app(f, x1);
        let eta_f = c.abstract_lam(x1, fx);
        assert!(c.eq(eta_f, f).unwrap());
        assert!(c.eq(f, eta_f).unwrap());
    }
}
