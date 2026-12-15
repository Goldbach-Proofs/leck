//! Sharing for calls of the form `f x y i`. The two inputs are identities
//! in this evaluation, the index is a value. Neither an expression hash
//! nor the address of a cell can substitute for the full key.
use super::*;

#[derive(Default)]
pub(super) struct Calls {
    pub(super) survivors: usize,
    entries: Map<(Name, T, T, T), T>,
}

impl Calls {
    pub(super) fn trace(&mut self, old: &mut [Cell], live: &mut Vec<Cell>, bytes: usize) {
        if self.entries.is_empty() {
            return;
        }
        // Use the live set, not all temporaries allocated since the last GC.
        // Drop the table under pressure, just like other optional sharing.
        let mut kept = Map::default();
        if live.len() <= 1 << 19 && bytes <= 1 << 20 {
            for ((f, x, y, i), result) in self.entries.drain() {
                if let (Cell::Moved(a), Cell::Moved(b)) = (old[x as usize], old[y as usize]) {
                    kept.insert((f, a, b, i), result);
                }
            }
            // A cached value must never make another key eligible.
            for result in kept.values_mut() {
                gc::forward(old, live, result);
            }
        }
        self.entries = kept;
    }
}

impl Machine<'_> {
    // Do not force an index to get a cache hit. A suspended primitive can
    // be read by value only if its operator was already established by
    // resolve_binary and both operands are available as small naturals.
    pub(super) fn ready_index(&self, t: T) -> Option<T> {
        // Also cover an affine index such as n - 2*i. Keep lookup work
        // constant, even for a deeply suspended chain of operations.
        self.read_index(t, 2)
    }
    fn read_index(&self, t: T, depth: u8) -> Option<T> {
        let t = self.deref(t);
        if t & KIND == NUM {
            return Some(t & ID);
        }
        if depth == 0 {
            return None;
        }
        let Cell::Thunk(e, env) = *self.cells.get(t as usize)? else {
            return None;
        };
        let app = self.p.expr(e);
        if app.tag() != APP {
            return None;
        }
        let left = self.p.expr(app.a());
        if left.tag() != APP {
            return None;
        }
        let op = (*self.operations.get(&left.a())?)?;
        let read = |e| {
            let arg = self.p.expr(e);
            let v = match arg.tag() {
                BVAR => self.slot(env, arg.b())?,
                NAT if arg.a() == 0 => return Some(u64::from(arg.b())),
                _ => *self.closed.get(&e)?,
            };
            self.read_index(v, depth - 1).map(u64::from)
        };
        let i = Self::small_nat(op, read(left.b())?, read(app.b())?)?;
        (i <= u64::from(ID)).then_some(i as T)
    }

    // Called only for a monomorphic definition at exactly this arity.
    // Reuse ordinary thunk updates. An in-flight computation is a miss.
    pub(super) fn indexed_call(&mut self, f: Name) -> Option<T> {
        let end = self.args.len();
        let x = self.deref(self.args[end - 1]);
        let y = self.deref(self.args[end - 2]);
        let old = |t: T| t != 0 && (t as usize) < self.indexed.survivors;
        if !old(x) || !old(y) {
            return None;
        }
        let key = (f, x, y, self.ready_index(self.args[end - 3])?);
        if let Some(&t) = self.indexed.entries.get(&key) {
            return match self.cells[t as usize] {
                Cell::Alias(value) => Some(value),
                _ => None,
            };
        }
        if self.indexed.entries.len() < 256 {
            if self.update == 0 {
                self.update = self.alloc(Cell::Busy);
            }
            self.indexed.entries.insert(key, self.update);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_index_must_be_known_without_forcing_either_operand() {
        let mut p = Program::default();
        p.exprs.extend([
            Expr::new(CONST, 1, 0),
            Expr::new(BVAR, 0, 1),
            Expr::new(BVAR, 0, 0),
            Expr::new(APP, 0, 1),
            Expr::new(APP, 3, 2),
        ]);
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let left = m.alloc(Cell::Slot(NUM | 9, 0));
        let env = m.alloc(Cell::Slot(NUM | 4, left));
        let index = m.alloc(Cell::Thunk(4, env));
        assert_eq!(m.ready_index(index), None);
        m.operations.insert(0, Some(Op::Sub));
        assert_eq!(m.ready_index(index), Some(5));
        m.operations.insert(0, Some(Op::Ble));
        assert_eq!(m.ready_index(index), None);
        m.operations.insert(0, Some(Op::Add));
        m.cells[left as usize] = Cell::Slot(NUM | ID, 0);
        assert_eq!(m.ready_index(index), None);
        m.cells[left as usize] = Cell::Slot(index, 0);
        assert_eq!(m.ready_index(index), None);
        assert!(matches!(m.cells[index as usize], Cell::Thunk(4, _)));
    }

    #[test]
    fn nested_indices_read_only_ready_operands_and_bound_the_lookahead() {
        // n - k, with k suspended as 2 * i.
        let mut p = Program::default();
        p.exprs.extend([
            Expr::new(CONST, 1, 0),
            Expr::new(BVAR, 0, 1),
            Expr::new(BVAR, 0, 0),
            Expr::new(APP, 0, 1),
            Expr::new(APP, 3, 2),
            Expr::new(CONST, 2, 0),
            Expr::new(NAT, 0, 2),
            Expr::new(APP, 5, 6),
            Expr::new(APP, 7, 2),
        ]);
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let i = m.alloc(Cell::Slot(NUM | 3, 0));
        let k = m.alloc(Cell::Thunk(8, i));
        let n = m.alloc(Cell::Slot(NUM | 11, 0));
        let env = m.alloc(Cell::Slot(k, n));
        let index = m.alloc(Cell::Thunk(4, env));
        m.operations.insert(0, Some(Op::Sub));
        assert_eq!(m.ready_index(index), None);
        m.operations.insert(5, Some(Op::Mul));
        assert_eq!(m.ready_index(index), Some(5));
        let deeper = m.alloc(Cell::Slot(index, n));
        let nested = m.alloc(Cell::Thunk(4, deeper));
        assert_eq!(m.ready_index(nested), None);
        assert!(matches!(m.cells[k as usize], Cell::Thunk(..)));
        m.cells[i as usize] = Cell::Slot(0, 0);
        assert_eq!(m.ready_index(index), None);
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
        m.indexed.entries.insert((1, a, a, 0), result);
        m.indexed.entries.insert((1, a, b, 0), other);
        m.collect(&mut Atom(a)).unwrap();
        assert_eq!(m.indexed.entries.len(), 1);
        m.collect(&mut Atom(NUM)).unwrap();
        assert!(m.indexed.entries.is_empty());
        assert_eq!(m.cells.len(), 1);
    }
}
