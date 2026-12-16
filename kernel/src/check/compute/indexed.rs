//! Read small natural indices from already available operands.
use super::*;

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
}
