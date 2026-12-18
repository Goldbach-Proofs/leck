//! An application can be reached as a suspended argument, through a closure,
//! or directly after binding the parameters of a definition. Share the same
//! *body* under the same bindings in all three cases.
use super::*;

// The program fixes the list of slot positions for each expression. The
// vector starts with its expression ID, then one atom per slot in that order.
// Short keys are inline. Equality always compares the entire vector.
pub(super) type Key = SmallVec<[T; 4]>;

// At most one MiB of logical key data per machine, including captured thunks.
// Admission limits never terminate a computation.
const KEY_WORDS: usize = 1 << 18;
const YOUNG_ENTRIES: usize = 1 << 16;
const AGED_ENTRIES: usize = 4096;
const CAPTURE_ENTRIES: usize = 512;

pub(super) struct Entry {
    result: T,
    reused: bool,
}

impl Entry {
    fn new(result: T) -> Self {
        Self {
            result,
            reused: false,
        }
    }

    fn get(&mut self, cells: &[Cell]) -> Option<T> {
        if matches!(cells[self.result as usize], Cell::Busy) {
            return None;
        }
        self.reused = true;
        Some(self.result)
    }

    fn second_chance(&mut self) -> bool {
        std::mem::take(&mut self.reused)
    }
}

#[derive(Default)]
pub(super) struct Sharing {
    #[cfg(test)]
    disabled: bool,
    young: Map<Key, Entry>,
    words: usize,
    // A separate generation bounds the number of keys visited during GC.
    aged: Map<Key, Entry>,
    // Captured thunks are roots. Unlike an aged answer, they can keep the
    // identity of an input table stable across many downstream lookups.
    pub(super) captured: Map<Key, Entry>,
    survivors: usize,
}

impl Sharing {
    pub(super) fn trace(&mut self, old: &mut [Cell], live: &mut Vec<Cell>, bytes: usize) {
        self.words = self.captured.keys().map(|k| k.len()).sum();
        if self.aged.is_empty() {
            return;
        }
        let mut kept = Map::default();
        if live.len() <= 1 << 19 && bytes <= 1 << 20 {
            'entries: for (mut key, entry) in self.aged.drain() {
                for x in &mut key[1..] {
                    if *x & KIND == 0 {
                        let Cell::Moved(id) = old[*x as usize] else {
                            continue 'entries;
                        };
                        *x = id;
                    }
                }
                kept.insert(key, entry);
            }
            // Judge pressure by surviving keys. Short-lived arguments can
            // fill a generation between two uses of the same expensive call.
            if kept.len() >= AGED_ENTRIES / 2 {
                kept.retain(|_, entry| entry.second_chance());
            }
            // A cached result must never make another key eligible.
            for (key, entry) in &mut kept {
                self.words += key.len();
                gc::forward(old, live, &mut entry.result);
            }
        }
        self.aged = kept;
    }

    // Only retain a repeated computation with a closed, immediate key
    // and a finished, flat result. It cannot hold an environment or a
    // pending update alive. Always decide eligibility of aged keys first.
    pub(super) fn retain_flat(
        &mut self,
        old: &mut [Cell],
        live: &mut Vec<Cell>,
        wide: &[Option<Wide>],
        mut room: usize,
    ) {
        if room == 0 {
            self.young.clear();
            return;
        }
        // Leave space for the next working set even when the values
        // are tiny or many different calls returned the same number.
        let mut slots = AGED_ENTRIES;
        self.young.retain(|key, entry| {
            if slots == 0 || self.words + key.len() > KEY_WORDS / 2 {
                return false;
            }
            if !entry.reused || entry.result & KIND != 0 || key[1..].iter().any(|&v| v & KIND == 0)
            {
                return false;
            }
            let mut r = entry.result;
            if let Cell::Alias(x) = old[r as usize] {
                r = x;
            }
            if r & KIND != 0 {
                return false;
            }
            entry.result = match old[r as usize] {
                Cell::Moved(id) if matches!(live[id as usize], Cell::Big(..)) => id,
                Cell::Big(k) if k & ABS == 0 => {
                    let Some(value) = &wide[k as usize] else {
                        return false;
                    };
                    let Some(left) = room.checked_sub(value.bytes()) else {
                        return false;
                    };
                    room = left;
                    gc::forward(old, live, &mut r);
                    r
                }
                _ => return false,
            };
            slots -= 1;
            self.words += key.len();
            true
        });
    }
    pub(super) fn end_collection(&mut self, live: usize) {
        self.survivors = live;
    }
}

impl Machine<'_> {
    // Trace roots before deciding which aged answers have live keys.
    // Rebuild the table after relocation. Never hash a stale address.
    pub(super) fn trace_captures(&mut self, old: &mut [Cell], live: &mut Vec<Cell>) {
        let pressure = self.sharing.captured.len() >= CAPTURE_ENTRIES / 2;
        for (mut key, mut entry) in std::mem::take(&mut self.sharing.captured) {
            if (pressure && !entry.second_chance())
                || !key[1..].iter().all(|&x| self.keep_capture(x))
            {
                continue;
            }
            for x in &mut key[1..] {
                gc::forward(old, live, x);
            }
            gc::forward(old, live, &mut entry.result);
            self.sharing.captured.insert(key, entry);
        }
    }

    // Suspending an argument must not pin a tuple of transient inputs.
    // Multiple captured slots can share a thunk once every heap binding
    // has already survived a collection independently.
    #[inline]
    fn binding<const ENTERING: bool>(&self, raw: T, single: bool) -> Option<T> {
        let v = self.deref(raw);
        if !ENTERING && !single && v & KIND == 0 && v as usize >= self.sharing.survivors {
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
        let capture = key.len() == 2 || (!ENTERING && old);
        if capture && let Some(entry) = self.sharing.captured.get_mut(&key) {
            return entry.get(&self.cells);
        }
        if let Some(entry) = self.sharing.young.get_mut(&key) {
            return entry.get(&self.cells);
        }
        if old && let Some(entry) = self.sharing.aged.get_mut(&key) {
            return entry.get(&self.cells);
        }
        if self.sharing.words + key.len() > KEY_WORDS {
            return None;
        }
        if !ENTERING
            && capture
            && self.sharing.captured.len() < CAPTURE_ENTRIES
            && key[1..].iter().all(|&x| self.keep_capture(x))
        {
            let t = self.alloc(Cell::Thunk(body, env));
            self.sharing.words += key.len();
            self.sharing.captured.insert(key, Entry::new(t));
            return Some(t);
        }

        // Bound aggregate key storage independently of function arity.
        keep &= self.sharing.aged.len() < AGED_ENTRIES;
        if !keep && self.sharing.young.len() >= YOUNG_ENTRIES {
            return None;
        }
        self.sharing.words += key.len();
        let t = if ENTERING {
            self.result_slot()
        } else {
            self.alloc(Cell::Thunk(body, env))
        };
        if keep {
            self.sharing.aged.insert(key, Entry::new(t));
        } else {
            self.sharing.young.insert(key, Entry::new(t));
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
    fn stable_captures_share_a_lazy_call_but_not_its_changed_inputs() {
        for n in [4, 65] {
            let p = difference(n, &[0, n - 1]);
            let body = p.exprs.len() as E - n - 1;
            let naturals = Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            c.prim.ops.insert(1, Op::Sub);
            c.limit = 2;
            let mut m = Machine::new(&c);
            let x = m.alloc(Cell::Wide(19));
            let y = m.alloc(Cell::Wide(5));
            let scope = |m: &mut Machine<'_>, x, y, unused| {
                let mut env = m.alloc(Cell::Slot(y, 0));
                for _ in 1..n - 1 {
                    env = m.alloc(Cell::Slot(unused, env));
                }
                m.alloc(Cell::Slot(x, env))
            };
            let env = scope(&mut m, x, y, NUM);
            let _ = m.suspend(body, env).unwrap();
            assert!(m.sharing.captured.is_empty(), "transient inputs");
            m.args.extend([x, y]);
            m.collect(&mut Atom(NUM)).unwrap();
            let (x, y) = (m.args[0], m.args[1]);
            let env = scope(&mut m, x, y, NUM);
            let thunk = m.suspend(body, env).unwrap();
            let changed = scope(&mut m, x, y, NUM | 7);
            assert_eq!(m.suspend(body, changed), Some(thunk));
            assert!(matches!(m.cells[thunk as usize], Cell::Thunk(..)));
            for i in 0..CAPTURE_ENTRIES - 1 {
                let dead = m.alloc(Cell::Wide(i as u64));
                m.sharing
                    .captured
                    .insert(Key::from_slice(&[body, NUM | i as T]), Entry::new(dead));
            }
            m.collect(&mut Atom(NUM)).unwrap();
            assert_eq!(m.sharing.captured.len(), 1);
            let y = m.args.pop().unwrap();
            let x = m.args.pop().unwrap();
            let env = scope(&mut m, x, y, NUM);
            let moved = m.suspend(body, env).unwrap();
            assert_eq!(m.sharing.captured.len(), 1);
            let swapped = scope(&mut m, y, x, NUM);
            let other = m.suspend(body, swapped).unwrap();
            assert_ne!(moved, other);
            assert!(m.run(moved, &mut Args::new(), false) == Some(Scalar::Number(14)));
            assert!(m.run(other, &mut Args::new(), false) == Some(Scalar::Number(0)));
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
            assert!(m.sharing.young.values().all(|t| t.result == pending));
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
    fn repeated_wide_answers_survive_collection_without_a_larger_heap_allowance() {
        // Three parameters bypass the separate unary and binary call cache.
        // Only the base and exponent contribute to the result.
        let p = difference(3, &[1, 0]);
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.prim.ops.insert(1, Op::Pow);
        c.limit = 2;
        let mut m = Machine::new(&c);
        let mut reference = Machine::new(&c);
        reference.sharing.disabled = true;
        let mut run = |m: &mut Machine<'_>, a, b, unused| {
            let args = [NUM | b, NUM | a, NUM | unused];
            reference.args.extend(args);
            let expected = reference.run(SYM | 2, &mut Args::new(), false);
            assert!(matches!(expected, Some(Scalar::Big(_))));
            let before = m.fuel;
            m.args.extend(args);
            assert!(m.run(SYM | 2, &mut Args::new(), false) == expected);
            m.fuel - before
        };
        m.alloc(Cell::Wide(99));
        let cold = run(&mut m, 3, 257, 11);
        assert!(run(&mut m, 3, 257, 12) < cold);
        assert_eq!(run(&mut m, 5, 257, 12), cold);
        assert!(m.calls.is_empty());
        let mut root = Atom(m.bigint(BigUint::ONE << (1usize << 23)).unwrap());
        let mut other = Machine::new(&c);
        let mut same = Atom(other.bigint(BigUint::ONE << (1usize << 23)).unwrap());
        for _ in 0..3 {
            m.collect(&mut root).unwrap();
            other.collect(&mut same).unwrap();
            assert_eq!(m.byte_target, other.byte_target);
            assert_eq!(m.sharing.young.len(), 1);
            assert_eq!(m.sharing.words, 3);
            assert!(run(&mut m, 3, 257, 42) < cold);
            assert_eq!(run(&mut m, 5, 257, 42), cold);
            assert_eq!(run(&mut m, 3, 258, 42), cold);
        }
        m.collect(&mut Atom(NUM)).unwrap();
        assert!(m.sharing.young.is_empty());
        assert_eq!(run(&mut m, 3, 257, 11), cold);
    }

    #[test]
    fn retaining_wide_answers_never_traces_a_heap_key_or_an_unfinished_value() {
        let naturals = Naturals::default();
        let p = Program::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let n = m.bigint(BigUint::ONE << 4096usize).unwrap();
        let alias = m.alloc(Cell::Alias(n));
        let suspended = m.alloc(Cell::Thunk(0, n));
        let pending = m.alloc(Cell::Busy);
        let value = m.alloc(Cell::Alias(NUM | 2));
        let other = m.bigint(BigUint::ONE << 8192usize).unwrap();
        for (arg, result) in [
            (n, n),
            (NUM, pending),
            (NUM | 1, suspended),
            (NUM | 2, value),
            (NUM | 3, other),
            (NUM | 4, alias),
            (NUM | 5, n),
        ] {
            m.sharing.young.insert(
                Key::from_slice(&[1, arg]),
                Entry {
                    result,
                    reused: true,
                },
            );
        }
        let mut live = vec![Cell::Empty];
        let room = m.wide[0].as_ref().unwrap().bytes();
        m.sharing
            .retain_flat(&mut m.cells, &mut live, &m.wide, room);
        assert_eq!(live.len(), 2);
        assert_eq!(m.sharing.young.len(), 2);
        for k in [4, 5] {
            assert_eq!(m.sharing.young[&Key::from_slice(&[1, NUM | k])].result, 1);
        }
        assert_eq!(m.sharing.words, 4);
        assert!(matches!(m.cells[pending as usize], Cell::Busy));
        assert!(matches!(m.cells[suspended as usize], Cell::Thunk(..)));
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
    fn dead_bindings_cannot_evict_an_infrequently_used_live_call() {
        let naturals = Naturals::default();
        let p = Program::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let live = m.alloc(Cell::Wide(7));
        let dead = m.alloc(Cell::Wide(8));
        let answer = m.alloc(Cell::Alias(NUM | 1));
        for i in 0..AGED_ENTRIES as T {
            let arg = if i == 0 { live } else { dead };
            let key = Key::from_slice(&[1, arg, NUM | i]);
            m.sharing.aged.insert(key, Entry::new(answer));
        }
        m.collect(&mut Atom(live)).unwrap();
        assert_eq!(m.sharing.aged.len(), 1);
        assert_eq!(m.sharing.words, 3);
    }

    #[test]
    fn pressure_keeps_reused_calls_and_admits_the_next_working_set() {
        let naturals = Naturals::default();
        let p = Program::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let a = m.alloc(Cell::Wide(7));
        let mut root = Atom(a);
        for i in 0..AGED_ENTRIES as T {
            let result = m.alloc(Cell::Alias(NUM | i));
            let key = Key::from_slice(&[1, a, NUM | i]);
            m.sharing.aged.insert(
                key,
                Entry {
                    result,
                    reused: i == 1,
                },
            );
        }
        m.collect(&mut root).unwrap();
        assert_eq!(m.sharing.aged.len(), 1);
        let Atom(live) = root else { unreachable!() };
        let key = Key::from_slice(&[1, live, NUM | 1]);
        let entry = &m.sharing.aged[&key];
        assert!(!entry.reused);
        assert_eq!(m.deref(entry.result), NUM | 1);
        assert_eq!(m.sharing.words, key.len());
        m.collect(&mut root).unwrap();
        assert_eq!(m.sharing.aged.len(), 1);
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
        m.sharing.aged.insert(
            Key::from_slice(&[1, a, a, NUM]),
            Entry {
                result,
                reused: true,
            },
        );
        m.sharing.aged.insert(
            Key::from_slice(&[1, a, b, NUM]),
            Entry {
                result: other,
                reused: true,
            },
        );
        m.collect(&mut Atom(a)).unwrap();
        assert_eq!(m.sharing.aged.len(), 1);
        m.collect(&mut Atom(NUM)).unwrap();
        assert!(m.sharing.aged.is_empty());
        assert_eq!(m.cells.len(), 1);
    }
}
