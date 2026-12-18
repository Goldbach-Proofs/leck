//! Read small natural indices from already available operands.
use super::*;

impl Machine<'_> {
    pub(super) fn indexed_call((_, x, y): Call) -> bool {
        x & KIND == NUM && (y == 0 || y & KIND == NUM)
    }

    // A recursor may just have forced the discriminator that was missing
    // from a call's key on entry. Only skip projections internal to this
    // exact call. An update or any other continuation must run normally.
    pub(super) fn rec_answer(&mut self) -> Option<T> {
        if self.update != 0 {
            return None;
        }
        let i = self
            .frames
            .iter()
            .rposition(|f| f.update != 0 || !matches!(f.need, Need::Project(_)))?;
        let frame = &self.frames[i];
        let Need::Observe(k, x, y) = frame.need else {
            return None;
        };
        if y == 0 || frame.base > self.base {
            return None;
        }
        let (a, b) = self.index_pair(x, y)?;
        let &hit = self.calls.get(&(k, a, b))?;
        self.base = frame.base;
        self.args.truncate(self.base);
        // Keep the observer, including its caller's pending update.
        self.frames.truncate(i + 1);
        Some(hit)
    }

    // Do not force an index to get a cache hit. A suspended primitive can
    // be read by value only if its operator was already established by
    // resolve_binary and both operands are available as small naturals.
    pub(super) fn ready_index(&self, t: T) -> Option<T> {
        // Also cover an affine index such as n - 2*i. Keep lookup work
        // constant, even for a deeply suspended chain of operations.
        self.read_index(t, &mut 2)
    }
    // A chain of index updates can straddle thunk boundaries, e.g.
    // descending a tree with 2*i + bit. Count operations across *both*
    // operands, not depth, so a shared input cannot turn a cache probe
    // into an exponential evaluation. Exhaustion is just a lookup miss.
    pub(super) fn index_pair(&self, x: T, y: T) -> Option<(T, T)> {
        let mut left = T::BITS as u8;
        let a = self.read_index(x, &mut left)?;
        let b = self.read_index(y, &mut left)?;
        Some((NUM | a, NUM | b))
    }

    fn read_index(&self, t: T, left: &mut u8) -> Option<T> {
        let t = self.deref(t);
        if t & KIND == NUM {
            return Some(t & ID);
        }
        let Cell::Thunk(e, env) = *self.cells.get(t as usize)? else {
            return None;
        };
        self.index_expr(e, env, left)
    }

    fn index_expr(&self, e: E, env: T, remaining: &mut u8) -> Option<T> {
        *remaining = remaining.checked_sub(1)?;
        let app = self.p.expr(e);
        if app.tag() != APP {
            return None;
        }
        let left = self.p.expr(app.a());
        if left.tag() != APP {
            return None;
        }
        let op = (*self.operations.get(&left.a())?)?;
        let mut read = |e| {
            let arg = self.p.expr(e);
            match arg.tag() {
                BVAR => self.read_index(self.slot(env, arg.b())?, remaining),
                NAT if arg.a() == 0 && arg.b() <= ID => Some(arg.b()),
                _ => {
                    if let Some(&t) = self.closed.get(&e) {
                        let t = self.deref(t);
                        if t & KIND == NUM {
                            return Some(t & ID);
                        }
                    }
                    self.index_expr(e, env, remaining)
                }
            }
        };
        let i = Self::small_nat(op, read(left.b())?.into(), read(app.b())?.into())?;
        (i <= u64::from(ID)).then_some(i as T)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_late_index_hit_preserves_the_callers_continuation() {
        let p = Program::default();
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let delayed = m.alloc(Cell::Busy);
        let caller = m.alloc(Cell::Busy);
        m.calls.insert((7, NUM | 8, NUM), NUM | 42);
        m.args.push(NUM | 77);
        m.need(Need::Succ);
        m.update = caller;
        m.need(Need::Observe(7, delayed, NUM));
        m.args.push(NUM | 4);
        m.need(Need::Project(0));
        let stack = m.frames.len();
        assert_eq!(m.rec_answer(), None);
        m.cells[delayed as usize] = Cell::Alias(NUM | 9);
        assert_eq!(m.rec_answer(), None);
        m.cells[delayed as usize] = Cell::Alias(NUM | 8);
        m.update = caller;
        assert_eq!(m.rec_answer(), None);
        m.update = 0;
        m.frames.last_mut().unwrap().update = caller;
        assert_eq!(m.rec_answer(), None);
        assert_eq!((m.frames.len(), m.args.len()), (stack, 2));
        m.frames.last_mut().unwrap().update = 0;
        m.need(Need::Succ);
        assert_eq!(m.rec_answer(), None);
        m.frames.pop();
        assert_eq!(m.rec_answer(), Some(NUM | 42));
        assert_eq!(m.frames.len(), stack - 1);
        assert_eq!(m.frames.last().unwrap().update, caller);
        assert_eq!(&m.args[..], &[NUM | 77]);
        assert_eq!(m.call_key(7, NUM, NUM | 8), Some((7, NUM, NUM | 8)));
        assert_eq!(m.call_key(7, NUM | 8, 0), Some((7, NUM | 8, 0)));
    }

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
        assert_eq!(m.index_pair(index, nested), Some((NUM | 5, NUM | 6)));
        assert_eq!(m.index_pair(nested, index), Some((NUM | 6, NUM | 5)));
        assert!(matches!(m.cells[k as usize], Cell::Thunk(..)));
        m.cells[i as usize] = Cell::Slot(0, 0);
        assert_eq!(m.ready_index(index), None);
    }
}
