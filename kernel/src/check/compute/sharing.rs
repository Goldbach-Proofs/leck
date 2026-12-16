//! An application can be reached as a suspended argument, through a closure,
//! or directly after binding the parameters of a definition. Share the same
//! *body* under the same bindings in all three cases.
use super::*;

// The program fixes the list of slot positions for each expression. The
// vector starts with its expression ID, then one atom per slot in that order.
// Short keys are inline. Equality always compares the entire vector.
type Key = SmallVec<[T; 4]>;

// At most one MiB of logical key data per machine across both generations.
// Admission limits never terminate a computation.
const KEY_WORDS: usize = 1 << 18;
const YOUNG_ENTRIES: usize = 1 << 16;
const AGED_ENTRIES: usize = 256;

#[derive(Default)]
pub(super) struct Sharing {
    #[cfg(test)]
    disabled: bool,
    young: Map<Key, T>,
    words: usize,
    // Old and young keys have the same representation. A separate
    // generation makes the collector visit at most 256 candidates.
    aged: Map<Key, T>,
    survivors: usize,
}

impl Sharing {
    pub(super) fn trace(&mut self, old: &mut [Cell], live: &mut Vec<Cell>, bytes: usize) {
        self.young.clear();
        self.words = 0;
        if self.aged.is_empty() {
            return;
        }
        let mut kept = Map::default();
        if live.len() <= 1 << 19 && bytes <= 1 << 20 {
            'entries: for (mut key, result) in self.aged.drain() {
                for x in &mut key[1..] {
                    if *x & KIND == 0 {
                        let Cell::Moved(id) = old[*x as usize] else {
                            continue 'entries;
                        };
                        *x = id;
                    }
                }
                self.words += key.len();
                kept.insert(key, result);
            }
            // A cached result must never make another key eligible.
            for result in kept.values_mut() {
                gc::forward(old, live, result);
            }
        }
        self.aged = kept;
    }

    pub(super) fn end_collection(&mut self, live: usize) {
        self.survivors = live;
    }
}

impl Machine<'_> {
    // A suspended argument might never be demanded. Intern it by ready
    // values, without building tuples of transient heap identities. A
    // single captured field also has a dedicated root across collections.
    // Once a body is actually entered, all stable identities are useful.
    #[inline]
    fn binding<const ENTERING: bool>(&self, raw: T, single: bool) -> Option<T> {
        let v = self.deref(raw);
        if !ENTERING && !single && v & KIND == 0 {
            return None;
        }
        self.same_atom(v, v).then_some(v)
    }

    // Leave the caller's environment intact for the thunk on a miss.
    // Walk it once. Stop at the first unavailable binding on short scopes.
    #[inline]
    fn bindings<const ENTERING: bool>(&mut self, body: E, mut env: T) -> Option<Key> {
        let mut key = Key::new();
        key.push(body);
        let mut mask = self.p.uses[body as usize];
        if mask & HIGH == 0 {
            let single = mask.is_power_of_two();
            while mask != 0 {
                let Cell::Slot(raw, parent) = self.cells[env as usize] else {
                    return None;
                };
                if mask & 1 != 0 {
                    key.push(self.binding::<ENTERING>(raw, single)?);
                }
                env = parent;
                mask >>= 1;
            }
            return Some(key);
        }

        let mut pos = 0usize;
        for i in self.free.indices(self.p, body) {
            loop {
                let Cell::Slot(value, parent) = self.cells[env as usize] else {
                    return None;
                };
                env = parent;
                pos += 1;
                if pos > i {
                    key.push(value);
                    break;
                }
            }
        }
        let single = key.len() == 2;
        for v in &mut key[1..] {
            *v = self.binding::<ENTERING>(*v, single)?;
        }
        Some(key)
    }

    // Tail calls return to the same continuation. Their keys can all
    // point at its single update. In particular an Observe frame will
    // publish the result even if the guard finds a cached answer later.
    fn result_slot(&mut self) -> T {
        if self.update != 0 {
            return self.update;
        }
        if let Some(f) = self.frames.last()
            && matches!(f.need, Need::Observe(..))
            && f.base == self.base
        {
            if f.update != 0 {
                return f.update;
            }
            let t = self.alloc(Cell::Busy);
            self.frames.last_mut().unwrap().update = t;
            t
        } else {
            self.update = self.alloc(Cell::Busy);
            self.update
        }
    }

    // A suspended argument needs a thunk. An immediately demanded body
    // can instead write straight into its continuation's result slot.
    // Neither path may read a result while the update is in progress.
    pub(super) fn share_body<const ENTERING: bool>(&mut self, body: E, env: T) -> Option<T> {
        let uses = self.p.uses[body as usize];
        if uses & OPEN_LEVELS != 0 {
            return None;
        }
        if uses == 0 {
            let t = self.shared(body);
            return (!matches!(self.cells[t as usize], Cell::Busy)).then_some(t);
        }
        let mut key = self.bindings::<ENTERING>(body, env)?;
        let old = key[1..]
            .iter()
            .any(|&v| (v as usize) < self.sharing.survivors);

        // A shared table can be indexed by a suspended arithmetic expression.
        // Read only proven, ready operations, independent of argument order.
        // All heap inputs must survive on their own for the key to age.
        let mut keep = ENTERING && old;
        if keep {
            for v in &mut key[1..] {
                if *v & KIND == 0 && (*v as usize) >= self.sharing.survivors {
                    if let Some(i) = self.ready_index(*v) {
                        *v = NUM | i;
                    } else {
                        keep = false;
                    }
                }
            }
        }
        if let [_, x] = key[..]
            && let Some(&t) = self.captured.get(&(body, x))
        {
            return (!matches!(self.cells[t as usize], Cell::Busy)).then_some(t);
        }
        let hit = self.sharing.young.get(&key).or_else(|| {
            if old {
                self.sharing.aged.get(&key)
            } else {
                None
            }
        });
        if let Some(&t) = hit {
            return (!matches!(self.cells[t as usize], Cell::Busy)).then_some(t);
        }
        if !ENTERING
            && let [_, x] = key[..]
            && self.captured.len() < 512
            && self.keep_capture(x)
        {
            let t = self.alloc(Cell::Thunk(body, env));
            self.captured.insert((body, x), t);
            return Some(t);
        }

        // Bound aggregate key storage independently of function arity.
        keep &= self.sharing.aged.len() < AGED_ENTRIES;
        if self.sharing.words + key.len() > KEY_WORDS
            || (!keep && self.sharing.young.len() >= YOUNG_ENTRIES)
        {
            return None;
        }
        self.sharing.words += key.len();
        let t = if ENTERING {
            self.result_slot()
        } else {
            self.alloc(Cell::Thunk(body, env))
        };
        if keep {
            self.sharing.aged.insert(key, t);
        } else {
            self.sharing.young.insert(key, t);
        }
        (!ENTERING).then_some(t)
    }

    // Building a constructor from existing slots does not repeat any
    // computation of its fields. Each field is already shared by its slot.
    // In particular, avoid a lookup per step of a constructor fold.
    #[inline]
    fn wraps_slots(&self, body: E) -> bool {
        let mut n = self.p.expr(body);
        while n.tag() == APP {
            if self.p.expr(n.b()).tag() != BVAR {
                return false;
            }
            n = self.p.expr(n.a());
        }
        n.tag() == CONST && self.p.ctor(n.a()).is_some()
    }

    // Only a complete application may update its body. With more arguments
    // pending, the caller's eventual result does not belong to this key.
    pub(super) fn enter(&mut self, body: E, env: T) -> Control {
        if self.args.len() != self.base {
            return if self.p.expr(body).tag() == LAM {
                Enter(body, env)
            } else {
                Code(body, env)
            };
        }
        #[cfg(test)]
        if self.sharing.disabled {
            return Code(body, env);
        }
        if matches!(self.p.expr(body).tag(), APP | LET)
            && !self.wraps_slots(body)
            && let Some(t) = self.share_body::<true>(body, env)
        {
            return Atom(t);
        }
        Code(body, env)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Build subtraction in the specified order, independent of binder order.
    // Keep inactive slots in the environment to exercise actual binding.
    fn difference(arity: u32, positions: &[u32]) -> Program {
        let mut p = super::super::tests::two_symbols();
        p.decls[0].kind = Kind::Def { rhs: 0, height: 1 };
        p.exprs.push(Expr::new(CONST, 1, 0));
        p.uses.push(0);
        let mut body = 0;
        for &i in positions {
            let v = p.exprs.len() as E;
            p.exprs.push(Expr::new(BVAR, 0, i));
            let used = if i < HIGH.trailing_zeros() {
                1 << i
            } else {
                HIGH
            };
            p.uses.push(used);
            if body == 0 {
                body = v;
            } else {
                let prev = p.uses[body as usize];
                p.exprs.push(Expr::new(APP, 0, body));
                p.exprs.push(Expr::new(APP, v + 1, v));
                p.uses.extend([prev, prev | used]);
                body = v + 2;
            }
        }
        for _ in 0..arity {
            p.exprs.push(Expr::new(LAM, 0, body));
            let u = p.uses[body as usize];
            p.uses.push((u & HIGH) | (u >> 1));
            body += 1;
        }
        p.decls[1].kind = Kind::Def {
            rhs: body,
            height: 1,
        };
        p
    }

    #[test]
    fn calls_share_by_used_slots_across_argument_order_and_binder_batches() {
        for (n, positions) in [
            (2, vec![0, 1]),
            (2, vec![1, 0]),
            (5, vec![3, 1]),
            (6, vec![5, 2, 4, 0, 1, 3]),
            (17, vec![16, 0, 14, 7]),
            (130, vec![1, 32, 0, 63, 129, 70]),
            (65, (0..65).rev().collect()),
        ] {
            let p = difference(n, &positions);
            let naturals = Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            c.prim.ops.insert(1, Op::Sub);
            c.limit = 2;
            let mut m = Machine::new(&c);
            let mut reference = Machine::new(&c);
            reference.sharing.disabled = true;
            let mut args = vec![NUM | 2; n as usize];
            let first = positions[0] as usize;
            args[first] = NUM | 1000;
            let mut check = |args: &[T]| {
                let expected = positions[1..].iter().fold(args[first] & ID, |x, &i| {
                    x.saturating_sub(args[i as usize] & ID)
                });
                let run = |vm: &mut Machine<'_>| {
                    let before = vm.fuel;
                    vm.args.extend(args.iter().copied());
                    let result = vm.run(SYM | 2, &mut Args::new(), false);
                    assert!(result == Some(Scalar::Number(u64::from(expected))));
                    vm.fuel - before
                };
                run(&mut reference);
                run(&mut m)
            };
            let cold = check(&args);
            for (i, x) in args.iter_mut().enumerate() {
                if !positions.contains(&(i as u32)) {
                    *x = NUM | 7;
                }
            }
            assert!(check(&args) < cold, "arity {n}");
            for &pos in &positions {
                args[pos as usize] += 1;
                assert_eq!(check(&args), cold, "miss on slot {pos} of {n}");
            }
            args.swap(first, positions[1] as usize);
            assert_eq!(check(&args), cold);
        }
    }

    #[test]
    fn a_stored_closure_and_a_definition_share_across_batch_boundaries() {
        for n in [RUN - 1, RUN, RUN + 1, 2 * RUN, 2 * RUN + 1] {
            let p = difference(n as u32, &[n as u32 - 1, 0]);
            let naturals = Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            c.prim.ops.insert(1, Op::Sub);
            c.limit = 2;
            let mut m = Machine::new(&c);
            let closure = m.alloc(Cell::Lam(p.exprs.last().unwrap().b(), 0));
            let mut args = vec![NUM | 3; n];
            args[n - 1] = NUM | 17;
            let mut run = |f| {
                m.args.extend(args.iter().copied());
                let before = m.fuel;
                assert!(m.run(f, &mut Args::new(), false) == Some(Scalar::Number(14)));
                m.fuel - before
            };
            let cold = run(closure);
            assert!(run(SYM | 2) < cold, "arity {n}");
            assert_eq!(m.sharing.young.len(), 1);
        }
    }

    #[test]
    fn constructor_fields_share_their_slots_without_caching_the_wrapper() {
        let mut p = difference(2, &[1, 0]);
        p.decls[0].kind = Kind::Ctor(0);
        p.ctors.push(Ctor {
            induct: 1,
            idx: 0,
            params: 0,
            fields: 2,
        });
        let pair = p.exprs.len() as E - 3;
        let nested = p.exprs.len() as E;
        p.exprs.push(Expr::new(APP, p.expr(pair).a(), pair));
        p.uses.push(3);
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let outer = m.alloc(Cell::Slot(NUM | 9, 0));
        let scope = m.alloc(Cell::Slot(NUM | 3, outer));
        assert!(matches!(m.enter(pair, scope), Code(..)));
        assert!(m.sharing.young.is_empty());
        assert_eq!(m.update, 0);
        assert!(matches!(m.enter(nested, scope), Code(..)));
        assert_eq!(m.sharing.young.len(), 1);
        assert_ne!(m.update, 0);
    }

    #[test]
    fn suspension_keeps_the_original_environment_on_a_miss() {
        for n in [4, 65] {
            let p = difference(n, &[n - 1, 1, 0]);
            let body = p.exprs.len() as E - n - 1;
            let naturals = Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            c.prim.ops.insert(1, Op::Sub);
            c.limit = 2;
            let mut m = Machine::new(&c);
            let outer = m.alloc(Cell::Wide(19));
            let mut scope = m.alloc(Cell::Slot(outer, 0));
            for i in (0..n - 1).rev() {
                scope = m.alloc(Cell::Slot(NUM | (i + 2), scope));
            }
            let thunk = m.suspend(body, scope).unwrap();
            assert!(
                matches!(m.cells[thunk as usize], Cell::Thunk(e, x) if e == body && x == scope)
            );
            assert!(m.sharing.young.is_empty());
            assert!(m.run(thunk, &mut Args::new(), false) == Some(Scalar::Number(14)));
            // Entering the definition with the same heap input still shares.
            let mut run = || {
                m.args.extend((0..n - 1).map(|i| NUM | (i + 2)));
                m.args.push(outer);
                let before = m.fuel;
                assert!(m.run(SYM | 2, &mut Args::new(), false) == Some(Scalar::Number(14)));
                m.fuel - before
            };
            let cold = run();
            assert!(run() < cold);
        }
    }

    #[test]
    fn unknown_inputs_and_pending_arguments_do_not_publish_body_answers() {
        let mut p = difference(2, &[1, 0]);
        let e = p.exprs.len() as E - 3;
        let open = p.exprs.len() as E;
        p.exprs.push(p.expr(e));
        p.uses.push(OPEN_LEVELS | 3);
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let outer = m.alloc(Cell::Slot(NUM | 9, 0));
        let missing = m.alloc(Cell::Slot(0, outer));
        assert!(matches!(m.enter(e, missing), Code(..)));
        let scope = m.alloc(Cell::Slot(NUM, outer));
        assert!(matches!(m.enter(open, scope), Code(..)));
        m.args.push(NUM | 1);
        assert!(matches!(m.enter(e, scope), Code(..)));
        m.args.pop();
        assert!(m.sharing.young.is_empty());
        assert!(matches!(m.enter(e, scope), Code(..)));
        let t = std::mem::take(&mut m.update);
        assert_ne!(t, 0);
        m.cells[t as usize] = Cell::Alias(NUM | 9);
        assert_eq!(m.suspend(e, scope), Some(t));
        m.collect(&mut Atom(NUM)).unwrap();
        assert!(m.sharing.young.is_empty());
        assert_eq!(m.cells.len(), 1);
    }

    #[test]
    fn tail_calls_share_one_completion_and_allow_late_answers() {
        // Two wrappers both tail-call the same arithmetic branch. Their
        // early keys must leave the late (wide input) lookup accessible.
        let mut p = difference(2, &[1, 0]);
        let first = p.exprs.len() as E - 3;
        let second = p.exprs.len() as E;
        p.exprs.push(p.expr(first));
        p.uses.push(3);
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        for caller in [false, true] {
            let mut m = Machine::new(&c);
            let large = m.bigint((BigUint::ONE << 2048usize) + 1u32).unwrap();
            let a = m.alloc(Cell::Slot(NUM | 19, 0));
            let env = m.alloc(Cell::Slot(NUM | 7, a));
            if caller {
                m.update = m.alloc(Cell::Busy);
            }
            let original = m.update;
            m.remember_answer(2, NUM, large, NUM | 12);
            m.need(Need::Observe(2, NUM, large));
            for e in [first, second] {
                assert!(matches!(m.enter(e, env), Code(..)));
            }
            let pending = m.frames.last().unwrap().update;
            assert_ne!(pending, 0);
            if caller {
                assert_eq!(pending, original);
            }
            assert_eq!(m.sharing.young.len(), 2);
            assert!(m.sharing.young.values().all(|&t| t == pending));
            assert_eq!(m.update, 0);
            let answer = m.branch_answer().unwrap();
            assert!(m.run(answer, &mut Args::new(), false) == Some(Scalar::Number(12)));
            assert_eq!(m.deref(pending), NUM | 12);
            for e in [first, second] {
                assert!(matches!(m.enter(e, env), Atom(t) if t == pending));
            }
        }
    }

    #[test]
    fn collection_preserves_every_live_binding_and_drops_dead_ones() {
        let p = difference(6, &[0, 1, 2, 3, 4, 5]);
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.prim.ops.insert(1, Op::Sub);
        c.limit = 2;
        let mut m = Machine::new(&c);
        // Relocate both heap inputs, interspersed with immediate arguments.
        m.alloc(Cell::Wide(100));
        let a = m.alloc(Cell::Wide(12));
        let b = m.alloc(Cell::Wide(3));
        m.args.extend([a, b]);
        m.collect(&mut Atom(NUM)).unwrap();
        let b = m.args.pop().unwrap();
        let a = m.args.pop().unwrap();
        let call = |m: &mut Machine<'_>, a, b, i, expected| {
            let before = m.fuel;
            m.args.extend([NUM | 50, a, NUM | 1, NUM | i, b, NUM | 2]);
            assert!(m.run(SYM | 2, &mut Args::new(), false) == Some(Scalar::Number(expected)));
            m.fuel - before
        };
        let cold = call(&mut m, a, b, 6, 26);
        m.args.extend([b, a]);
        m.collect(&mut Atom(NUM)).unwrap();
        let moved_a = m.args.pop().unwrap();
        let moved_b = m.args.pop().unwrap();
        assert_ne!(a, moved_a);
        assert!(call(&mut m, moved_a, moved_b, 6, 26) < cold);
        assert_eq!(call(&mut m, moved_a, moved_b, 7, 25), cold);
        m.collect(&mut Atom(moved_a)).unwrap();
        assert!(m.sharing.aged.is_empty());
        assert_eq!(m.sharing.words, 0);
        assert_eq!(m.cells.len(), 2);
    }

    #[test]
    fn a_full_cache_only_loses_reuse() {
        let p = difference(4, &[0, 3, 1, 2]);
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.prim.ops.insert(1, Op::Sub);
        c.limit = 2;
        let mut m = Machine::new(&c);
        m.sharing.words = KEY_WORDS;
        m.args.extend([NUM | 10, NUM | 1, NUM | 2, NUM | 3]);
        assert!(m.run(SYM | 2, &mut Args::new(), false) == Some(Scalar::Number(4)));
        assert!(m.sharing.young.is_empty());
        assert_eq!(m.update, 0);
    }

    #[test]
    fn cached_results_cannot_keep_other_keys_alive() {
        let naturals = Naturals::default();
        let p = Program::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let a = m.alloc(Cell::Wide(7));
        let b = m.alloc(Cell::Wide(8));
        let result = m.alloc(Cell::Alias(b));
        let other = m.alloc(Cell::Alias(NUM | 9));
        m.sharing
            .aged
            .insert(Key::from_slice(&[1, a, a, NUM]), result);
        m.sharing
            .aged
            .insert(Key::from_slice(&[1, a, b, NUM]), other);
        m.collect(&mut Atom(a)).unwrap();
        assert_eq!(m.sharing.aged.len(), 1);
        m.collect(&mut Atom(NUM)).unwrap();
        assert!(m.sharing.aged.is_empty());
        assert_eq!(m.cells.len(), 1);
    }
}
