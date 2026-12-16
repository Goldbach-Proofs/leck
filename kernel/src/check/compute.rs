//! A demand-driven machine for scalar observations. It can return only
//! natural literals or the two Boolean constructors. A stuck or unfamiliar
//! term leaves conversion to the general checker. There is no erasure of
//! proofs based on a user-provided type or declaration flag.
//!
//! During reduction, substitution simply pushes a slot. Forcing a suspended
//! computation with an empty spine updates it with its result. Active
//! continuations, rather than the full reduction history, are the GC roots.
use super::primitive::Op;
use super::*;
use num_traits::{ToPrimitive, Zero};
use std::borrow::Cow;
mod answers;
mod bits;
mod digits;
mod gc;
mod indexed;
pub(super) use digits::band;
use digits::{View, Wide};
use std::sync::{Arc, Mutex, atomic::AtomicBool};
type Call = (Name, T, T);

// This table belongs to one immutable Program. Only a closed *source*
// expression can identify the second argument across workers. Value
// numbers, hashes and addresses are not stable across declarations.
#[derive(Default)]
pub(super) struct Naturals {
    active: AtomicBool,
    store: Mutex<(usize, Map<Call, Arc<BigUint>>)>,
}
impl Naturals {
    fn get(&self, key: Call) -> Option<Arc<BigUint>> {
        if key.2 & KIND != RAW || !self.active.load(Ordering::Relaxed) {
            return None;
        }
        self.store.lock().ok()?.1.get(&key).cloned()
    }
    fn save(&self, key: Call, n: &BigUint) {
        if key.2 & KIND != RAW {
            return;
        }
        let Ok(mut store) = self.store.lock() else {
            return;
        };
        let len = n.bit_len().div_ceil(8);
        if store.0 + len > 128 << 20 || store.1.contains_key(&key) {
            return;
        }
        store.0 += len;
        store.1.insert(key, Arc::new(n.clone()));
        self.active.store(true, Ordering::Relaxed);
    }
}

type T = u32;
const KIND: u32 = 3 << 30;
const ID: u32 = !KIND;
pub(super) const SYM: u32 = 1 << 30;
const NUM: u32 = 2 << 30;
const RAW: u32 = 3 << 30;

// Constructor fields are stored contiguously in argument-stack order.
// In particular the last field is at offset zero. A span is never an
// environment pointer or a machine value.
#[derive(Clone, Copy, Debug, Default)]
struct Fields {
    start: u32,
    len: u32,
}
impl Fields {
    fn slice(self, packed: &[T]) -> &[T] {
        &packed[self.start as usize..][..self.len as usize]
    }
    fn append(packed: &mut Vec<T>, xs: &[T]) -> Self {
        let start = u32::try_from(packed.len()).expect("field offset");
        packed.extend_from_slice(xs);
        Self {
            start,
            len: u32::try_from(xs.len()).expect("constructor arity"),
        }
    }
}
#[derive(Clone, Copy, Debug)]
enum Cell {
    Thunk(E, T),
    Lam(E, T),
    App(T, T),
    Apply2(T, T, T),
    Proj(u32, T),
    Data(Name, Fields),
    Family(Name, T),
    Slot(T, T),
    Wide(u64),
    Big(u32),
    Saved(u32),
    Shifted(T, u32),
    Power(u32),
    Ones(u32),
    Inverted(T, u32),
    Alias(T),
    Moved(T),
    // Collector forwarding address for a possibly shared environment tail.
    Evacuated(T, T, T),
    Busy,
    Empty,
}
#[derive(Debug, Clone, Copy)]
enum Control {
    Atom(T),
    Code(E, T),
}
use Control::{Atom, Code};

#[derive(Debug, Clone, Copy)]
enum Need {
    // Operators strict in a single argument.
    Memo,
    Observe(Name, T, T),
    Succ,
    Log2,
    Left(Op),
    Right(Op, T),
    Project(u32),
    Rec(u32),
    Quot,
    KLeft,
    KRight(T),
    FieldLeft(T),
    Length(T, u32),
    GetFin,
    GetVal { optional: bool },
    Index { remaining: u32, optional: bool },
    Last,
    Branch(bool),
}
// The first argument supplied by a caller marks where its function must
// reach weak head normal form. Save a lambda at that boundary, before it
// sees the argument. A primitive or recursor consuming the same argument
// must discard the mark, even if it immediately pushes another argument.
#[derive(Default)]
struct Spine {
    values: Vec<T>,
    functions: Vec<T>,
}
impl std::ops::Deref for Spine {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.values
    }
}
impl Spine {
    fn push(&mut self, t: T) {
        self.values.push(t)
    }
    fn extend(&mut self, xs: impl IntoIterator<Item = T>) {
        self.values.extend(xs)
    }
    fn truncate(&mut self, len: usize) {
        self.functions.truncate(len);
        self.values.truncate(len);
    }
    fn pop(&mut self) -> Option<T> {
        let t = self.values.pop()?;
        self.functions.truncate(self.values.len());
        Some(t)
    }
    fn mark(&mut self, t: T) {
        let n = self.values.len();
        self.functions.resize(n, 0);
        self.functions[n - 1] = t;
    }
    fn bind(&mut self, cells: &mut [Cell], body: E, env: T) -> Option<T> {
        if self.functions.len() == self.values.len()
            && let Some(&t) = self.functions.last()
            && t != 0
        {
            cells[t as usize] = Cell::Lam(body, env);
        }
        self.pop()
    }
}
struct Frame {
    need: Need,
    base: usize,
    update: T,
}

#[derive(PartialEq)]
enum Scalar {
    Number(u64),
    Big(BigUint),
    Bool(bool),
}

pub(super) struct Machine<'a> {
    p: &'a Program,
    prim: &'a primitive::Primitives,
    limit: u32,
    cells: Vec<Cell>,
    // Only projections can shed a retained record before collection.
    // IDs are weak and rebuilt from the live cells in each generation.
    projections: Vec<T>,
    packed: Vec<T>,
    intern: Map<u64, T>,
    wide: Vec<Option<Wide>>,
    origins: Map<T, E>,
    saved: Vec<Arc<BigUint>>,
    naturals: &'a Naturals,
    fetch: Option<&'a crate::literal::Fetch<'a>>,
    big_bytes: usize,
    expanded: std::cell::Cell<usize>,
    byte_target: usize,
    threshold: usize,
    args: Spine,
    frames: Vec<Frame>,
    base: usize,
    update: T,
    fuel: u64,
    gc_count: u32,
    mask_cache: Map<E, u32>,
    closed: Map<E, T>,
    calls: Map<(Name, T, T), T>,
    answers: Option<Box<answers::Answers>>,
    retained: usize,
    worth_sharing: Map<Name, ()>,
    observing: bool,
    last: Control,
    // Weak, local to this generation. Cleared before any cell number
    // can be recycled. A key is the source expression and *all* slots it
    // reads, in de Bruijn order. It cannot contain open universes.
    weak: Map<[T; 4], T>,
    // Same lifetime as weak. A closure ID includes its entire environment.
    // Keep a separate allowance so a scan cannot displace suspended terms.
    applications: Map<(T, T), T>,
    indexed: indexed::Calls,
    // Keep a bounded set of single-slot thunks through collection. Both
    // the captured slot and its result are GC roots with movable IDs.
    // Larger heaps revert to generation-local sharing.
    captured: Map<(E, T), T>,
    symbol: Name,
    lengths: Map<T, u32>,
    operations: Map<E, Option<Op>>,
    found: Option<Op>,
    // Results contain no cell IDs and survive collections. Both misses
    // and hits are local to the current immutable declaration prefix.
    selectors: Map<(Name, u32), Option<u32>>,
    short_probe: bool,
    speculative: bool,
}

impl<'a> Machine<'a> {
    pub(super) fn new(c: &'a Check<'_>) -> Self {
        Self::empty(c.p, &c.prim, c.limit, c.naturals, c.fetch)
    }
    fn empty(
        p: &'a Program,
        prim: &'a primitive::Primitives,
        limit: u32,
        naturals: &'a Naturals,
        fetch: Option<&'a crate::literal::Fetch<'a>>,
    ) -> Self {
        Self {
            p,
            prim,
            limit,
            cells: vec![Cell::Empty],
            projections: Vec::new(),
            packed: Vec::new(),
            intern: Map::default(),
            wide: Vec::new(),
            origins: Map::default(),
            saved: Vec::new(),
            naturals,
            fetch,
            big_bytes: 0,
            expanded: std::cell::Cell::new(0),
            byte_target: 80 << 20,
            threshold: 1 << 20,
            args: Spine::default(),
            frames: Vec::new(),
            base: 0,
            update: 0,
            fuel: 0,
            gc_count: 0,
            calls: Map::default(),
            answers: None,
            retained: 0,
            worth_sharing: Map::default(),
            observing: false,
            closed: Map::default(),
            mask_cache: Map::default(),
            last: Atom(0),
            weak: Map::default(),
            applications: Map::default(),
            indexed: indexed::Calls::default(),
            captured: Map::default(),
            symbol: 0,
            lengths: Map::default(),
            operations: Map::default(),
            found: None,
            selectors: Map::default(),
            short_probe: false,
            speculative: false,
        }
    }

    #[inline(always)]
    fn alloc(&mut self, cell: Cell) -> T {
        assert!(self.cells.len() <= ID as usize, "cell ID overlaps tag");
        let id = self.cells.len() as T;
        if matches!(cell, Cell::Proj(..)) {
            self.projections.push(id);
        }
        self.cells.push(cell);
        id
    }
    #[inline(always)]
    fn num(&mut self, n: u64) -> T {
        if n <= ID as u64 {
            NUM | n as u32
        } else {
            self.alloc(Cell::Wide(n))
        }
    }
    pub(super) fn bigint(&mut self, n: BigUint) -> Option<T> {
        if let Some(k) = n.to_u64() {
            return Some(self.num(k));
        }
        if (n.bit_len() as u64) > arithmetic::MAX_BITS {
            return None;
        }
        self.adopt(Wide::Natural(n))
    }
    fn fingerprint(x: &Wide) -> Option<u64> {
        use std::hash::Hasher;
        // Interning is optional. Never expand a compressed number
        // merely to index it in the next generation.
        let ws = x.dense()?.as_words();
        let len = ws.len();
        if len < 128 {
            return None;
        }
        let mut h = rustc_hash::FxHasher::default();
        h.write_usize(len);
        for i in [
            0,
            1,
            2,
            3,
            len >> 3,
            len >> 2,
            len >> 1,
            len - 4,
            len - 3,
            len - 2,
            len - 1,
        ] {
            std::hash::Hash::hash(&ws[i], &mut h)
        }
        Some(h.finish())
    }
    fn adopt(&mut self, x: Wide) -> Option<T> {
        if let Some(h) = Self::fingerprint(&x) {
            if let Some(&t) = self.intern.get(&h)
                && let Some((y, 0)) = self.wide_ref(t)
                && x.view(&self.expanded).as_words() == y.as_words()
            {
                return Some(t);
            }
            self.intern.insert(h, self.cells.len() as T);
        }
        let id = self.wide.len() as u32;
        self.big_bytes += x.bytes();
        self.wide.push(Some(x));
        Some(self.alloc(Cell::Big(id)))
    }
    #[inline(always)]
    fn small(&self, t: T) -> Option<u64> {
        if t & KIND == NUM {
            return Some((t & ID) as u64);
        }
        if t & KIND == 0
            && let Cell::Wide(n) = self.cells[t as usize]
        {
            return Some(n);
        }
        None
    }
    fn operand(&self, t: T) -> Option<Cow<'_, BigUint>> {
        if let Some(x) = self.small(t) {
            return Some(Cow::Owned(x.into()));
        }
        let Some((x, shift)) = self.wide_ref(t) else {
            return self.materialize_bits(t).map(Cow::Owned);
        };
        Some(if shift == 0 {
            x.number()
        } else {
            Cow::Owned(x.shift_right(shift))
        })
    }
    pub(super) fn large(&self, t: T) -> Option<BigUint> {
        self.operand(t).map(Cow::into_owned)
    }
    #[inline]
    fn wide_ref(&self, t: T) -> Option<(View<'_>, u32)> {
        if t & KIND != 0 {
            return None;
        }
        let (v, shift) = match self.cells[t as usize] {
            Cell::Shifted(k, offset) => (k, offset),
            _ => (t, 0),
        };
        if let Cell::Saved(i) = self.cells[v as usize] {
            return Some((View::Natural(&self.saved[i as usize]), shift));
        }
        let Cell::Big(i) = self.cells[v as usize] else {
            return None;
        };
        let n = if i & ABS != 0 {
            View::Natural(
                self.p.big[(i & !ABS) as usize]
                    .ready()
                    .expect("evaluated literal"),
            )
        } else {
            self.wide[i as usize].as_ref()?.view(&self.expanded)
        };
        Some((n, shift))
    }
    // Extract a machine word from an arbitrarily large natural without
    // allocating a copy of all more significant digits.
    #[inline]
    fn word(n: View<'_>, at: u32) -> u64 {
        let data = n.as_words();
        let bits = std::mem::size_of_val(&data[0]) * 8;
        let start = at as usize / bits;
        let skip = at as usize % bits;
        let mut out = 0u128;
        for i in 0..(64 + skip).div_ceil(bits) {
            if let Some(&word) = data.get(start + i) {
                out |= (word as u128) << (bits * i);
            }
        }
        (out >> skip) as u64
    }
    fn boolean(&self, yes: bool) -> Option<T> {
        let n = if yes { self.prim.yes } else { self.prim.no };
        (n != 0 && self.p.by_name[n as usize] < self.limit && self.p.ctor(n).is_some())
            .then_some(SYM | n)
    }
    fn small_nat(op: Op, x: u64, y: u64) -> Option<u64> {
        use Op::*;
        match op {
            Add => x.checked_add(y),
            Sub => Some(x.saturating_sub(y)),
            Mul => x.checked_mul(y),
            Div => Some(x.checked_div(y).unwrap_or(0)),
            Mod => Some(x.checked_rem(y).unwrap_or(x)),
            Pow if y <= u32::MAX as u64 => x.checked_pow(y as u32),
            Pow => None,
            Gcd => {
                let (mut x, mut y) = (x, y);
                while y != 0 {
                    (x, y) = (y, x % y)
                }
                Some(x)
            }
            And => Some(x & y),
            Or => Some(x | y),
            Xor => Some(x ^ y),
            Shl if y < 64 && y <= x.leading_zeros() as u64 => Some(x << y),
            Shl => None,
            Shr => Some(if y >= 64 { 0 } else { x >> y }),
            Beq | Ble => None,
        }
    }
    #[inline]
    pub(super) fn op(&mut self, op: Op, a: T, b: T) -> Option<T> {
        if let (Some(x), Some(y)) = (self.small(a), self.small(b)) {
            if matches!(op, Op::Beq) {
                return self.boolean(x == y);
            }
            if matches!(op, Op::Ble) {
                return self.boolean(x <= y);
            }
            if let Some(n) = Self::small_nat(op, x, y) {
                return Some(self.num(n));
            }
        }
        if self.short_probe {
            return None;
        }
        self.op_big(op, a, b)
    }
    #[cold]
    fn op_big(&mut self, op: Op, a: T, b: T) -> Option<T> {
        use Op::*;
        if let Some(v) = self.bit_op(op, a, b) {
            return Some(v);
        }
        if let Some(v) = self.word_op(op, a, b) {
            return Some(v);
        }
        if let (Some((x, offset)), Some(y)) = (self.wide_ref(a), self.small(b)) {
            match op {
                Shr => {
                    if y >= (x.bit_len() as u64) - u64::from(offset) {
                        return Some(NUM);
                    }
                    let shift = offset.checked_add(u32::try_from(y).ok()?)?;
                    if (x.bit_len() as u64) - u64::from(shift) <= 64 {
                        return Some(self.num(Self::word(x, shift)));
                    }
                    let id = if let Cell::Shifted(k, _) = self.cells[a as usize] {
                        k
                    } else {
                        a
                    };
                    return Some(self.alloc(Cell::Shifted(id, shift)));
                }
                And => return Some(self.num(Self::word(x, offset) & y)),
                Div if y.is_power_of_two() => {
                    let amt = self.num(y.trailing_zeros() as u64);
                    return self.op_big(Shr, a, amt);
                }
                Mod if y == 0 => return Some(a),
                Div if y == 0 => return Some(NUM),
                Mul if y == 0 => return Some(NUM),
                Mul if y == 1 => return Some(a),
                Add | Sub if y == 0 => return Some(a),
                Beq | Ble => return self.boolean(false),
                _ => {}
            }
        }
        if let (Some(x), Some((y, offset))) = (self.small(a), self.wide_ref(b)) {
            match op {
                Beq => return self.boolean(false),
                Ble => return self.boolean(true),
                Mod => return Some(a),
                Div | Sub | Shr => return Some(NUM),
                And => return Some(self.num(Self::word(y, offset) & x)),
                Mul if x == 0 => return Some(NUM),
                Mul if x == 1 => return Some(b),
                Add if x == 0 => return Some(b),
                _ => {}
            }
        }
        if matches!(op, Div | Mod)
            && let Some((x, 0)) = self.wide_ref(a)
            && x.as_words().len() >= 32
        {
            if matches!(op, Div) {
                if let Some(y) = self.small(b)
                    && let Some(q) = arithmetic::shifted_quotient(x.as_words(), y)
                {
                    return self.digits(q);
                }
            } else if let Some(m) = self.small(b).map(u128::from).or_else(|| {
                let (n, shift) = self.wide_ref(b)?;
                (shift == 0 && n.bit_len() <= 128).then(|| n.number().to_u128())?
            }) && let Some(r) = arithmetic::folded_rem(x.as_words(), m)
            {
                return self.bigint(r.into());
            }
        }
        let left = self.operand(a)?;
        let right = self.operand(b)?;
        let (x, y) = (&*left, &*right);
        let z = match op {
            Add => x + y,
            Sub => {
                if x < y {
                    BigUint::zero()
                } else {
                    x - y
                }
            }
            Mul => arithmetic::multiply(x, y),
            Div => {
                if y.is_zero() {
                    BigUint::zero()
                } else {
                    x / y
                }
            }
            Mod => {
                if y.is_zero() {
                    return Some(a);
                } else {
                    x % y
                }
            }
            Pow => {
                let k = arithmetic::power_count(x.bit_len(), y.to_u32()?)?;
                if x.is_zero() {
                    return Some(NUM | T::from(k == 0));
                }
                if x.bit_len() == 1 {
                    return Some(a);
                }
                arithmetic::power(x, k)
            }
            Gcd => {
                let (mut x, mut y) = (left.into_owned(), right.into_owned());
                while !y.is_zero() {
                    let r = &x % &y;
                    x = y;
                    y = r
                }
                x
            }
            And => x & y,
            Or => x | y,
            Xor => x ^ y,
            Shl if x.is_zero() => return Some(NUM),
            Shl => {
                let k = arithmetic::shift_count(x.bit_len(), y.to_u64()?)?;
                x << (k as usize)
            }
            Shr => {
                if let Some(k) = y.to_u64().filter(|&k| k < (x.bit_len() as u64)) {
                    x >> (k as usize)
                } else {
                    BigUint::zero()
                }
            }
            Beq => return self.boolean(x == y),
            Ble => return self.boolean(x <= y),
        };
        self.bigint(z)
    }
    // Translate only the boundary between the checker and the machine.
    // Open locals and products are neutral: any attempt to scrutinize
    // one of them aborts the fast path.
    fn input(
        &mut self,
        c: &Check<'_>,
        v: V,
        cache: &mut Map<V, T>,
        envs: &mut Map<Env, T>,
        depth: usize,
    ) -> Option<T> {
        if depth > 10000 || self.short_probe && (depth > 256 || self.cells.len() > 4096) {
            return None;
        }
        // Separate observations can share a scalar already reduced by the checker.
        // Keep compound terms lazy and use the same input slot for the same value.
        let wh = c.h.memo[v as usize].wh;
        let v = if wh != 0 && c.scalar(wh) { wh } else { v };
        if let Some(&t) = cache.get(&v) {
            return Some(t);
        }
        let r = match c.node(v) {
            Str(_) | Big(_) if self.short_probe => return None,
            Str(i) => self.string(i)?,
            Small(n) => self.num(n),
            Big(i) if i & ABS != 0 => self.alloc(Cell::Big(i)),
            Big(i) => self.bigint(c.big(i).clone())?,
            Const(n, _) => SYM | n,
            App(f, ..) => {
                let mut t = self.input(c, f, cache, envs, depth + 1)?;
                for &arg in c.slice(v) {
                    let a = self.input(c, arg, cache, envs, depth + 1)?;
                    t = self.alloc(Cell::App(t, a));
                }
                t
            }
            Proj(_, i, x) => {
                let v = self.input(c, x, cache, envs, depth + 1)?;
                self.alloc(Cell::Proj(i, v))
            }
            Let(_, _, x) => self.input(c, x, cache, envs, depth + 1)?,
            Lam(_, s) if s.0 & ABS == 0 => {
                let mut pending = Args::new();
                let mut env = s.1;
                while c.h.env[env as usize].slot != 0 && !envs.contains_key(&env) {
                    if self.short_probe && pending.len() >= 4096 {
                        return None;
                    }
                    pending.push(env);
                    env = c.h.env[env as usize].jump[1]
                }
                let mut top = *envs.get(&env).unwrap_or(&0);
                for &e in pending.iter().rev() {
                    let x = self.input(c, c.h.env[e as usize].slot, cache, envs, depth + 1)?;
                    top = self.alloc(Cell::Slot(x, top));
                    envs.insert(e, top);
                }
                self.alloc(Cell::Lam(s.0, top))
            }
            _ => 0,
        };
        cache.insert(v, r);
        Some(r)
    }
    #[inline(always)]
    fn slot(&self, mut env: T, mut i: u32) -> Option<T> {
        loop {
            let Cell::Slot(x, p) = self.cells[env as usize] else {
                return None;
            };
            if i == 0 {
                return Some(x);
            }
            i -= 1;
            env = p
        }
    }
    #[inline]
    fn shared(&mut self, e: E) -> T {
        if let Some(&t) = self.closed.get(&e) {
            return t;
        }
        let t = self.alloc(Cell::Thunk(e, 0));
        if self.closed.len() < 16384 {
            self.closed.insert(e, t);
            self.origins.insert(t, e);
        }
        t
    }
    // Recognize (get A record) only by delta/beta reduction of the
    // actual declaration. Discarding the type argument is valid only
    // for a body syntactically equal to (fun _ r => proj i r).
    fn projection_term(&self, expr: E, env: T) -> Option<(u32, T)> {
        let tm = self.p.expr(expr);
        if tm.tag() != APP {
            return None;
        }
        let obj = self.p.expr(tm.b());
        if obj.tag() != BVAR {
            return None;
        }
        let head = self.p.expr(tm.a());
        if head.tag() != APP {
            return None;
        }
        let h = self.p.expr(head.a());
        if h.tag() != CONST || *self.p.by_name.get(h.a() as usize)? >= self.limit {
            return None;
        }
        let Kind::Def { rhs, .. } = self.p.get(h.a())?.kind else {
            return None;
        };
        let mut body = self.p.expr(rhs);
        for _ in 0..2 {
            if body.tag() != LAM {
                return None;
            }
            body = self.p.expr(body.b());
        }
        if body.tag() != PROJ {
            return None;
        }
        let r = self.p.expr(body.b());
        if r.tag() != BVAR || r.b() != 0 {
            return None;
        }
        Some((
            self.p.projections[body.a() as usize].1,
            self.slot(env, obj.b())?,
        ))
    }
    fn field_link(&mut self, (i, r): (u32, T)) -> T {
        let x = self.deref(r);
        self.project(x, i)
            .unwrap_or_else(|| self.alloc(Cell::Proj(i, x)))
    }
    // A lazy record map such as f x.i y.i otherwise keeps both whole
    // input records alive for every unobserved output field. Only
    // capture the referenced fields. Neither argument is forced here.
    fn fields_for(&mut self, e: E, env: T) -> Option<T> {
        let tm = self.p.expr(e);
        if tm.tag() != APP {
            return None;
        }
        let head = self.p.expr(tm.a());
        if head.tag() != APP {
            return None;
        }
        let h = self.p.expr(head.a());
        if h.tag() == BVAR {
            let a = self.projection_term(head.b(), env)?;
            let b = self.projection_term(tm.b(), env)?;
            let f = self.slot(env, h.b())?;
            let x = self.field_link(a);
            let y = self.field_link(b);
            return Some(self.alloc(Cell::Apply2(f, x, y)));
        }
        let z = self.projection_term(e, env)?;
        Some(self.field_link(z))
    }
    #[inline(always)]
    fn nullary(&self, x: T) -> bool {
        x & KIND == SYM
            && self.same_atom(x, x)
            && self
                .p
                .ctor(x & ID)
                .is_some_and(|c| c.params == 0 && c.fields == 0)
    }
    // A closed flag can select a whole table. Building it can allocate
    // many temporary integers between collections, even if the table is
    // small. A flag cannot keep another graph alive through the key.
    // The entry limit and the live cell limit still apply to its result.
    fn keep_capture(&self, x: T) -> bool {
        self.threshold <= 1 << 20
            && (self.big_bytes < 1 << 20 || (self.big_bytes < 128 << 20 && self.nullary(x)))
    }
    #[inline(always)]
    fn suspend(&mut self, e: E, env: T) -> Option<T> {
        if self.threshold > 1 << 20
            && let Some(t) = self.fields_for(e, env)
        {
            return Some(t);
        }
        let term = self.p.expr(e);
        // Avoid retaining chains of proofs. The scalar machine deliberately
        // declines to unfold theorems. Demanding one forces a fallback to
        // ordinary conversion, which can expose its proof constructor.
        if term.tag() == APP {
            let mut h = self.p.expr(term.a());
            while h.tag() == APP {
                h = self.p.expr(h.a())
            }
            if h.tag() == CONST
                && matches!(
                    self.p.get(h.a()).map(|d| d.kind),
                    Some(Kind::Thm(_) | Kind::Opaque(_) | Kind::Axiom)
                )
            {
                return Some(0);
            }
        }
        match term.tag() {
            BVAR => self.slot(env, term.b()),
            NAT if term.a() == 0 => Some(self.num(term.b() as u64)),
            CONST => Some(SYM | term.a()),
            _ if self.p.uses[e as usize] == 0 => Some(self.shared(e)),
            _ if self.p.uses[e as usize] & BVAR_MASK == 0 => Some(self.alloc(Cell::Thunk(e, 0))),
            APP if self.p.uses[e as usize] & (OPEN_LEVELS | HIGH) == 0
                && self.p.uses[e as usize].count_ones() <= 3 =>
            {
                let mut key = [e, 0, 0, 0];
                let mut mask = self.p.uses[e as usize];
                let mut k = 1;
                while mask != 0 {
                    let v = self.slot(env, mask.trailing_zeros())?;
                    if !self.same_atom(v, v) {
                        return Some(self.alloc(Cell::Thunk(e, env)));
                    }
                    key[k] = v;
                    k += 1;
                    mask &= mask - 1
                }
                if k == 2 {
                    let value = self.deref(key[1]);
                    if value != key[1] && self.nullary(value) {
                        key[1] = value;
                    }
                    if let Some(&t) = self.captured.get(&(e, key[1])) {
                        return Some(t);
                    }
                    if self.captured.len() < 512 && self.keep_capture(key[1]) {
                        let t = self.alloc(Cell::Thunk(e, env));
                        self.captured.insert((e, key[1]), t);
                        return Some(t);
                    }
                }
                if let Some(&t) = self.weak.get(&key) {
                    return Some(t);
                }
                let t = self.alloc(Cell::Thunk(e, env));
                if self.weak.len() < 65536 {
                    self.weak.insert(key, t);
                }
                Some(t)
            }
            _ => Some(self.alloc(Cell::Thunk(e, env))),
        }
    }
    #[inline(always)]
    fn need(&mut self, need: Need) {
        self.frames.push(Frame {
            need,
            base: self.base,
            update: self.update,
        });
        self.base = self.args.len();
        self.update = 0;
    }
    // Applications and projections imported from the checker are shared DAG
    // nodes, just like thunks built here. With pending arguments we may
    // only share the function, never the result of the caller's application.
    #[inline(always)]
    fn begin_update(&mut self, t: T) {
        if self.args.len() != self.base {
            self.args.mark(t);
            return;
        }
        if self.update != 0 {
            self.need(Need::Memo);
        }
        self.cells[t as usize] = Cell::Busy;
        self.update = t;
    }
    // A recursor may return a function which is shared, then applied at
    // the same index down both branches of a recursion. Share the ordinary
    // thunk update, never a partial result or an evaluation still in flight.
    fn application(&mut self, closure: T) -> Option<T> {
        let index = self.deref(self.args[self.base]);
        if index & KIND != NUM {
            return None;
        }
        let key = (closure, index);
        if let Some(&id) = self.applications.get(&key) {
            return match self.cells[id as usize] {
                Cell::Alias(result) => Some(result),
                _ => None,
            };
        }
        if self.applications.len() < 8192 {
            if self.update == 0 {
                self.update = self.alloc(Cell::Busy);
            }
            self.applications.insert(key, self.update);
        }
        None
    }
    fn option(&mut self, value: Option<T>) -> Option<T> {
        let ctor = if value.is_some() {
            self.prim.some
        } else {
            self.prim.none
        };
        if ctor == 0 || *self.p.by_name.get(ctor as usize)? >= self.limit {
            return None;
        }
        Some(self.data(ctor, value.as_slice()))
    }
    fn data(&mut self, n: Name, reversed: &[T]) -> T {
        let fields = Fields::append(&mut self.packed, reversed);
        self.alloc(Cell::Data(n, fields))
    }
    fn fields(&self, id: T) -> Option<(Name, Fields)> {
        if id & KIND == SYM {
            return Some((id & ID, Fields::default()));
        }
        if id & KIND == 0
            && let Cell::Data(n, span) = self.cells[id as usize]
        {
            return Some((n, span));
        }
        None
    }
    fn element(&self, span: Fields, i: u32) -> Option<T> {
        span.slice(&self.packed).get(i as usize).copied()
    }
    fn project(&self, id: T, i: u32) -> Option<T> {
        let (k, env) = self.fields(id)?;
        let c = self.p.ctor(k)?;
        self.element(env, c.fields.checked_sub(i.checked_add(1)?)?)
    }
    fn iota(&mut self, r: u32, t: T) -> Option<Control> {
        let r = &self.p.recs[r as usize];
        let (ctor, fields) = if let Some(n) = self.small(t) {
            if n == 0 {
                (self.prim.zero, Fields::default())
            } else {
                let a = self.num(n - 1);
                (self.prim.succ, Fields::append(&mut self.packed, &[a]))
            }
        } else if let Some(f) = self.fields(t) {
            f
        } else {
            let n = self.large(t)?;
            if n.is_zero() {
                (self.prim.zero, Fields::default())
            } else {
                let a = self.bigint(n - 1u32)?;
                (self.prim.succ, Fields::append(&mut self.packed, &[a]))
            }
        };
        let rule = r.rules.iter().find(|rule| rule.ctor == ctor)?;
        let mut e = rule.rhs;
        let mut env = 0;
        for _ in 0..(r.params + r.motives + r.minors) {
            let slot = self.args.pop()?;
            env = self.alloc(Cell::Slot(slot, env));
            let lam = self.p.expr(e);
            if lam.tag() != LAM {
                return None;
            }
            e = lam.b();
        }
        self.args
            .truncate(self.args.len().checked_sub(r.indices as usize + 1)?);
        if fields.len != rule.fields {
            return None;
        }
        self.args.extend(fields.slice(&self.packed).iter().copied());
        Some(Code(e, env))
    }

    fn same_atom(&self, x: T, y: T) -> bool {
        if x == 0 || x != y {
            return false;
        }
        match x & KIND {
            0 | NUM => true,
            SYM => self.p.get(x & ID).is_some_and(|d| d.params == 0),
            _ => false,
        }
    }
    // Endpoints are checked at the same type. In the quotient case that
    // fixes both parameters of Quot.mk. Only use shared representatives,
    // never an arbitrary equivalence proof, for definitional equality.
    fn same_endpoint(&self, x: T, y: T) -> bool {
        if self.same_atom(x, y) {
            return true;
        }
        if let (Some((n, a)), Some((m, b))) = (self.fields(x), self.fields(y))
            && n == m
            && let Some(d) = self.p.get(n)
        {
            match d.kind {
                Kind::Quot(1) => {
                    return match (self.element(a, 0), self.element(b, 0)) {
                        (Some(x), Some(y)) => self.same_atom(x, y),
                        _ => false,
                    };
                }
                // Pattern matches can reconstruct a constructor around the
                // very same fields. Congruence suffices, with no need to
                // force the subtrees. Require every argument: no discarded
                // universe levels, implicit parameters or erased fields.
                Kind::Ctor(i) if d.params == 0 => {
                    let ctor = &self.p.ctors[i as usize];
                    if ctor.params == 0 && a.len == ctor.fields && b.len == ctor.fields {
                        return a
                            .slice(&self.packed)
                            .iter()
                            .zip(b.slice(&self.packed))
                            .all(|(&l, &r)| self.same_atom(l, r));
                    }
                }
                _ => {}
            }
        }
        if let (Some(a), Some(b)) = (self.operand(x), self.operand(y)) {
            return a == b;
        }
        false
    }
    // Only a fully applied constant with a syntactic Prop codomain
    // is recognized here. Reading the tag of an erased argument would
    // give no evidence that its type is a proposition.
    fn proof_field(&self, mut ty: E) -> bool {
        let mut args = 0;
        while self.p.expr(ty).tag() == APP {
            ty = self.p.expr(ty).a();
            args += 1
        }
        let head = self.p.expr(ty);
        if head.tag() != CONST {
            return false;
        }
        let Some(d) = self.p.get(head.a()) else {
            return false;
        };
        if self.p.by_name[head.a() as usize] >= self.limit {
            return false;
        }
        let mut t = self.p.expr(d.ty);
        for _ in 0..args {
            if t.tag() != PI {
                return false;
            }
            t = self.p.expr(t.b())
        }
        t.tag() == SORT && t.b() == 0
    }
    // Eq.rec compares endpoints at a common type. Constructor
    // parameters are determined by that type. For wrappers such as
    // Fin, only the Nat field has to be compared. Other fields are
    // proofs at equal types after the earlier fields have been compared.
    fn nat_wrapper(&self, x: T, y: T) -> Option<(T, T)> {
        if x & KIND == 0
            && y & KIND == 0
            && let (Cell::Family(n, a), Cell::Family(m, b)) =
                (self.cells[x as usize], self.cells[y as usize])
        {
            return (n == m).then_some((a, b));
        }
        let (n, a) = self.fields(x)?;
        let (m, b) = self.fields(y)?;
        if n != m {
            return None;
        }
        let c = self.p.ctor(n)?;
        let mut t = self.p.expr(self.p.get(n)?.ty);
        for _ in 0..c.params {
            if t.tag() != PI {
                return None;
            }
            t = self.p.expr(t.b())
        }
        let mut data = None;
        for i in 0..c.fields {
            if t.tag() != PI {
                return None;
            }
            let d = self.p.expr(t.a());
            if data.is_none() && d.tag() == CONST && d.a() == self.prim.nat {
                data = Some(c.fields - 1 - i);
            } else if !self.proof_field(t.a()) {
                return None;
            }
            t = self.p.expr(t.b());
        }
        let i = data?;
        Some((self.element(a, i)?, self.element(b, i)?))
    }
    fn string(&mut self, id: u32) -> Option<T> {
        let sym = |s: &str| {
            let n = self.p.names.lookup(s)?;
            (self.p.by_name[n as usize] < self.limit).then_some(SYM | n)
        };
        let mk = sym("String.ofList")?;
        let char_type = sym("Char")?;
        let character = sym("Char.ofNat")?;
        let nil = sym("List.nil")?;
        let cons = sym("List.cons")?;
        let chars = &self.p.strings[id as usize];
        let mut tail = self.alloc(Cell::App(nil, char_type));
        let cons = self.alloc(Cell::App(cons, char_type));
        for c in chars.chars().rev() {
            let ch = self.alloc(Cell::App(character, NUM | c as T));
            let pair = self.alloc(Cell::App(cons, ch));
            tail = self.alloc(Cell::App(pair, tail))
        }
        Some(self.alloc(Cell::App(mk, tail)))
    }
    fn result(&self, v: T) -> Option<Scalar> {
        if let Some(n) = self.small(v) {
            return Some(Scalar::Number(n));
        }
        if v == SYM | self.prim.yes {
            return Some(Scalar::Bool(true));
        }
        if v == SYM | self.prim.no {
            return Some(Scalar::Bool(false));
        }
        self.large(v).map(Scalar::Big)
    }
    // Keep a bounded number of wide results of monomorphic functions.
    // Unary keys are nullary constructors or exact small naturals.
    // Binary keys pair an integer with a shared cell or closed expression.
    // Aliases are followed only to values already forced by reduction.
    // Once a definition has returned a large value, do not also retain
    // intermediate results while computing the same function again.
    fn deref(&self, mut t: T) -> T {
        while t & KIND == 0 {
            if let Cell::Alias(x) = self.cells[t as usize] {
                t = x
            } else {
                break;
            }
        }
        t
    }
    // Only monomorphic definitions reach this point. A nullary constructor
    // (e.g. a flag selecting a table) is already a complete, stable value.
    // Never force an argument to find a key or store its pending evaluation.
    #[inline]
    fn observed_args(&self) -> Option<(T, T)> {
        match self.args[self.base..] {
            [arg] => {
                let x = self.deref(arg);
                if self.nullary(x) {
                    return Some((x, 0));
                }
                self.ready_index(x).map(|i| (NUM | i, 0))
            }
            [y, x] if matches!(x & KIND, 0 | NUM) && y & KIND == 0 && y != 0 => Some((x, y)),
            [y, x] if y & KIND == SYM && self.deref(x) & KIND == NUM && self.same_atom(y, y) => {
                Some((x, y))
            }
            _ => None,
        }
    }
    fn call_key(&self, k: Name, x: T, y: T) -> Option<Call> {
        // Zero denotes the absent second argument. Binary calls never
        // use it, and only keys with a RAW argument can leave this machine.
        if y == 0 {
            debug_assert!(matches!(x & KIND, NUM | SYM));
            return Some((k, x, 0));
        }
        let x = self.deref(x);
        if x & KIND == NUM
            && let Some(&e) = self.origins.get(&y)
        {
            return Some((k, x, RAW | e));
        }
        let y = self.deref(y);
        if x & KIND == NUM && y & KIND == 0 && matches!(self.cells[y as usize], Cell::Data(..)) {
            Some((k, x, y))
        } else {
            None
        }
    }
    fn recall(&mut self, key: Call) -> Option<T> {
        if let Some(&v) = self.calls.get(&key) {
            return Some(v);
        }
        let n = self.naturals.get(key)?;
        let i = u32::try_from(self.saved.len()).ok()?;
        self.saved.push(n);
        let id = self.alloc(Cell::Saved(i));
        self.calls.insert(key, id);
        self.worth_sharing.insert(key.0, ());
        Some(id)
    }
    // A closed application of a typeclass projection often forwards its two
    // arguments to a kernel primitive. Reduce that same term on two fresh,
    // opaque, distinct slots. Only cache a primitive reached on exactly the
    // original arguments with no pending computation.
    #[cold]
    fn resolve_binary(&mut self, f: E) -> Option<Op> {
        if self.operations.len() >= 512 {
            return None;
        }
        let mut test = Self::empty(self.p, self.prim, self.limit, self.naturals, self.fetch);
        test.cells.extend([Cell::Empty, Cell::Empty]);
        test.args.extend([2, 1]);
        test.drive::<true>(RAW | f, &mut Args::new(), false);
        self.operations.insert(f, test.found);
        test.found
    }

    // A finite lookup implemented as a dependent match on a natural number
    // often reduces to just one projection. Specialize only at an *already
    // known* index, using two fresh, distinct, opaque arguments. Neither
    // argument is assumed to be a constructor. The projection must be the
    // very last operation, with no further arguments or pending tests.
    #[cold]
    fn probe_selector(&self, n: Name, index: u32) -> Option<u32> {
        let mut ty = self.p.expr(self.p.get(n)?.ty);
        for _ in 0..2 {
            if ty.tag() != PI {
                return None;
            }
            ty = self.p.expr(ty.b());
        }
        if ty.tag() != PI {
            return None;
        }
        let dom = self.p.expr(ty.a());
        if dom.tag() != CONST || dom.a() != self.prim.nat {
            return None;
        }
        let scratch = Naturals::default();
        let mut trial = Machine::empty(self.p, self.prim, self.limit, &scratch, self.fetch);
        trial.short_probe = true;
        trial.cells.extend([Cell::Empty, Cell::Empty]);
        trial.args.extend([NUM | index, 2, 1]);
        trial.drive::<false>(SYM | n, &mut Args::new(), false);
        if !matches!(trial.last, Atom(2)) || !trial.args.is_empty() || trial.gc_count != 0 {
            return None;
        }
        let mut field = None;
        for frame in &trial.frames {
            match frame.need {
                Need::Project(i) if field.is_none() => field = Some(i),
                Need::Memo => (),
                _ => return None,
            }
        }
        field
    }

    fn selector(&mut self, n: Name, index: T) -> Option<u32> {
        let index = self.deref(index);
        if index & KIND != NUM || index & ID >= 64 {
            return None;
        }
        let key = (n, index & ID);
        if let Some(&cached) = self.selectors.get(&key) {
            return cached;
        }
        if self.selectors.len() >= 512 {
            return None;
        }
        let result = self.probe_selector(n, key.1);
        self.selectors.insert(key, result);
        result
    }

    fn run(&mut self, start: T, path: &mut Args, probe: bool) -> Option<Scalar> {
        self.drive::<false>(start, path, probe)
    }
    fn drive<const SYMBOLIC: bool>(
        &mut self,
        start: T,
        path: &mut Args,
        probe: bool,
    ) -> Option<Scalar> {
        // A short run of application or lambda nodes needs no intermediate
        // continuation. Bound the distance between GC checks. Probes still
        // count every dispatch against their own small search budgets.
        const RUN: usize = 8;
        let batch = !SYMBOLIC && !self.short_probe && !probe;
        let mut next = Atom(start);
        'run: loop {
            self.fuel += 1;
            if self.short_probe && (self.fuel > 2048 || self.cells.len() > 4096) {
                return None;
            }
            if SYMBOLIC && (self.fuel > 128 || self.cells.len() > 1024 || self.big_bytes > 0) {
                return None;
            }
            self.last = next;
            // Only optional probes and speculative comparisons may
            // fall back early. A demanded evaluation has no cutoff.
            if (probe || self.speculative) && self.fuel > 120_000_000 {
                return None;
            }
            if self.cells.len() + self.packed.len().div_ceil(4) > self.threshold
                || self.big_bytes + self.expanded.get() > self.byte_target
            {
                self.collect(&mut next)?;
            }
            let mut value = match next {
                Code(e, env) => {
                    let x = self.p.expr(e);
                    let (a, b) = (x.a(), x.b());
                    next = match x.tag() {
                        BVAR => Atom(self.slot(env, b)?),
                        CONST => Atom(SYM | a),
                        APP => {
                            if !SYMBOLIC && !self.short_probe && self.args.len() == self.base {
                                let left = self.p.expr(a);
                                if left.tag() == APP
                                    && self.p.uses[left.a() as usize] == 0
                                    && matches!(self.p.expr(left.a()).tag(), APP | CONST)
                                {
                                    let op = match self.operations.get(&left.a()) {
                                        Some(v) => *v,
                                        None => self.resolve_binary(left.a()),
                                    };
                                    if let Some(op) = op {
                                        let right = self.suspend(b, env)?;
                                        self.args.push(right);
                                        self.need(Need::Left(op));
                                        next = Code(left.b(), env);
                                        continue;
                                    }
                                }
                            }
                            let arg = self.suspend(b, env)?;
                            self.args.push(arg);
                            // Pending arguments prevent the binary shortcut
                            // above from firing on any interior application.
                            let mut f = a;
                            if batch {
                                for _ in 1..RUN {
                                    let fun = self.p.expr(f);
                                    match fun.tag() {
                                        APP => {
                                            let arg = self.suspend(fun.b(), env)?;
                                            self.args.push(arg);
                                            f = fun.a();
                                        }
                                        CONST => {
                                            next = Atom(SYM | fun.a());
                                            continue 'run;
                                        }
                                        BVAR => {
                                            next = Atom(self.slot(env, fun.b())?);
                                            continue 'run;
                                        }
                                        _ => break,
                                    }
                                }
                            }
                            Code(f, env)
                        }
                        LAM => {
                            if self.args.len() == self.base {
                                return None;
                            }
                            let mut body = b;
                            let mut scope = env;
                            let mut count = 0;
                            loop {
                                let arg = self.args.bind(&mut self.cells, body, scope)?;
                                scope = if self.p.uses[body as usize] & BVAR_MASK == 0 {
                                    0
                                } else {
                                    self.alloc(Cell::Slot(arg, scope))
                                };
                                count += 1;
                                if !batch || count == RUN || self.args.len() == self.base {
                                    break;
                                }
                                let inner = self.p.expr(body);
                                if inner.tag() != LAM {
                                    break;
                                }
                                body = inner.b();
                            }
                            Code(body, scope)
                        }
                        LET => {
                            let v = self.suspend(self.p.lets[a as usize].1, env)?;
                            Code(b, self.alloc(Cell::Slot(v, env)))
                        }
                        STR if !SYMBOLIC && !self.short_probe => Atom(self.string(b)?),
                        NAT if a == 0 => Atom(self.num(b as u64)),
                        NAT if !self.short_probe => Atom(
                            if let Some(k) = self.p.big[b as usize].load(self.fetch).ok()?.to_u64()
                            {
                                self.num(k)
                            } else {
                                self.alloc(Cell::Big(b | ABS))
                            },
                        ),
                        PROJ => {
                            self.need(Need::Project(self.p.projections[a as usize].1));
                            Code(b, env)
                        }
                        _ => return None,
                    };
                    continue;
                }
                Atom(t) if t & KIND == SYM => {
                    let n = t & ID;
                    self.symbol = n;
                    let id = *self.p.by_name.get(n as usize)?;
                    if id >= self.limit {
                        return None;
                    }
                    let d = self.p.decls[id as usize];
                    let arity = self.args.len().checked_sub(self.base)?;
                    if !SYMBOLIC && arity >= 5 && (n == self.prim.ite || n == self.prim.dite) {
                        self.args.truncate(self.args.len() - 2);
                        let h = self.args.pop()?;
                        // The pinned conditional scrutinizes only Decidable.decide.
                        // Keep the other field lazy and pass it to the selected
                        // branch of dite, exactly as in its defining equation.
                        if n == self.prim.dite {
                            let proof = self.alloc(Cell::Proj(1, h));
                            self.args.push(proof);
                        }
                        self.need(Need::Branch(n == self.prim.dite));
                        self.need(Need::Project(0));
                        next = Atom(h);
                        continue;
                    } else if !SYMBOLIC && n == self.prim.length && arity == 2 {
                        self.args.pop()?;
                        let l = self.args.pop()?;
                        self.need(Need::Length(0, 0));
                        next = Atom(l);
                        continue;
                    } else if !SYMBOLIC && n == self.prim.lookup && arity == 3 {
                        self.args.pop()?;
                        let list = self.args.pop()?;
                        let index = self.args.pop()?;
                        self.args.push(list);
                        self.need(Need::GetVal { optional: true });
                        next = Atom(index);
                        continue;
                    } else if !SYMBOLIC && n == self.prim.last && arity == 2 {
                        self.args.pop()?;
                        let list = self.args.pop()?;
                        self.args.push(0);
                        self.need(Need::Last);
                        next = Atom(list);
                        continue;
                    } else if !SYMBOLIC && n == self.prim.get && arity >= 3 {
                        self.args.pop()?;
                        let l = self.args.pop()?;
                        let i = self.args.pop()?;
                        self.args.push(l);
                        self.need(Need::GetFin);
                        next = Atom(i);
                        continue;
                    } else if !SYMBOLIC && n == self.prim.log2 && arity == 1 {
                        let arg = self.args.pop()?;
                        self.need(Need::Log2);
                        next = Atom(arg);
                        continue;
                    } else if n == self.prim.zero {
                        NUM
                    } else if n == self.prim.succ && arity == 1 {
                        if SYMBOLIC {
                            return None;
                        }
                        let arg = self.args.pop()?;
                        self.need(Need::Succ);
                        next = Atom(arg);
                        continue;
                    } else if arity == 2 && self.prim.ops.contains_key(&n) {
                        if SYMBOLIC {
                            if *self.args == [2, 1]
                                && self.base == 0
                                && self.frames.is_empty()
                                && self.update == 0
                            {
                                self.found = Some(self.prim.ops[&n])
                            }
                            return None;
                        }
                        let left = self.args.pop()?;
                        self.need(Need::Left(self.prim.ops[&n]));
                        next = Atom(left);
                        continue;
                    } else {
                        match d.kind {
                            Kind::Def { rhs, .. } => {
                                if !SYMBOLIC && !self.short_probe && arity == 3 && d.params == 0 {
                                    if let Some(field) = self.selector(n, self.args[self.base]) {
                                        let record = self.deref(self.args[self.base + 1]);
                                        self.args.truncate(self.base);
                                        next = if let Some(v) = self.project(record, field) {
                                            Atom(v)
                                        } else {
                                            self.need(Need::Project(field));
                                            Atom(record)
                                        };
                                        continue;
                                    }
                                    if self.indexed.survivors != 0
                                        && let Some(v) = self.indexed_call(n)
                                    {
                                        self.args.truncate(self.base);
                                        next = Atom(v);
                                        continue;
                                    }
                                }
                                if !SYMBOLIC
                                    && !self.short_probe
                                    && d.params == 0
                                    && let Some((x, y)) = self.observed_args()
                                {
                                    if let Some(key) = self.call_key(n, x, y)
                                        && let Some(v) = self.recall(key)
                                    {
                                        self.args.truncate(self.base);
                                        next = Atom(v);
                                        continue;
                                    }
                                    if self.retained < 96 << 20 && !self.observing {
                                        self.observing = self.worth_sharing.contains_key(&n);
                                        self.frames.push(Frame {
                                            need: Need::Observe(n, x, y),
                                            base: self.base,
                                            update: self.update,
                                        });
                                        self.update = 0;
                                    }
                                }
                                next = if arity == 0 && self.p.uses[rhs as usize] == 0 {
                                    Atom(self.shared(rhs))
                                } else {
                                    Code(rhs, 0)
                                };
                                continue;
                            }
                            // A cast can compare the types themselves. A
                            // closed inductive constant, e.g. Nat, has no
                            // arguments or universe levels to recover.
                            Kind::Ind(_)
                                if d.params == 0
                                    && arity == 0
                                    && self.p.expr(d.ty).tag() == SORT =>
                            {
                                t
                            }
                            // A monomorphic type family in a cast, e.g. Fin n.
                            // Keep the argument until K can compare both endpoints.
                            Kind::Ind(_) if d.params == 0 && arity == 1 => {
                                let ty = self.p.expr(d.ty);
                                if ty.tag() != PI {
                                    return None;
                                }
                                let dom = self.p.expr(ty.a());
                                if dom.tag() != CONST
                                    || dom.a() != self.prim.nat
                                    || self.p.expr(ty.b()).tag() != SORT
                                {
                                    return None;
                                }
                                let arg = self.args.pop()?;
                                self.alloc(Cell::Family(n, arg))
                            }
                            Kind::Ctor(i) => {
                                let c = &self.p.ctors[i as usize];
                                if arity != (c.params + c.fields) as usize {
                                    return None;
                                }
                                self.args.truncate(self.args.len() - c.params as usize);
                                if c.fields == 0 && c.params == 0 {
                                    t
                                } else {
                                    let fields =
                                        Fields::append(&mut self.packed, &self.args[self.base..]);
                                    self.args.truncate(self.base);
                                    self.alloc(Cell::Data(n, fields))
                                }
                            }
                            _ if SYMBOLIC => return None,
                            Kind::Rec(i) => {
                                let rec = &self.p.recs[i as usize];
                                let index = rec.major();
                                if arity <= index {
                                    return None;
                                }
                                // K for equality requires conversion of the two
                                // endpoints. A proof of equality alone is insufficient.
                                if rec.k
                                    && rec.params == 2
                                    && rec.indices == 1
                                    && rec.motives == 1
                                    && rec.minors == 1
                                    && rec.rules.len() == 1
                                    && rec.rules[0].ctor == self.prim.refl
                                {
                                    let x = self.args[self.args.len() - 2];
                                    self.need(Need::KLeft);
                                    next = Atom(x);
                                    continue;
                                }
                                let major = self.args[self.args.len() - 1 - index];
                                self.need(Need::Rec(i));
                                next = Atom(major);
                                continue;
                            }
                            Kind::Quot(1) if arity == 3 => {
                                let arg = self.args[self.base];
                                self.args.truncate(self.base);
                                self.data(n, &[arg])
                            }
                            Kind::Quot(k @ (2 | 3)) => {
                                let i = if k == 2 { 5 } else { 4 };
                                if arity <= i {
                                    return None;
                                }
                                let arg = self.args[self.args.len() - 1 - i];
                                let fun = self.args[self.args.len() - 4];
                                self.args.truncate(self.args.len() - 1 - i);
                                self.args.push(fun);
                                self.need(Need::Quot);
                                next = Atom(arg);
                                continue;
                            }
                            _ => return None,
                        }
                    }
                }
                Atom(t) if t & KIND == RAW => {
                    next = Code(t & ID, 0);
                    continue;
                }
                Atom(t) if t & KIND == NUM => t,
                Atom(t) => match self.cells[t as usize] {
                    Cell::Apply2(f, x, y) => {
                        self.begin_update(t);
                        self.args.push(y);
                        self.args.push(x);
                        next = Atom(f);
                        continue;
                    }
                    Cell::App(f, a) => {
                        self.begin_update(t);
                        self.args.push(a);
                        next = Atom(f);
                        continue;
                    }
                    Cell::Proj(i, s) => {
                        self.begin_update(t);
                        self.need(Need::Project(i));
                        next = Atom(s);
                        continue;
                    }
                    Cell::Thunk(e, env) => {
                        self.begin_update(t);
                        next = Code(e, env);
                        continue;
                    }
                    Cell::Lam(e, env) => {
                        if self.args.len() == self.base {
                            return None;
                        }
                        if batch
                            && self.args.len() == self.base + 1
                            && let Some(result) = self.application(t)
                        {
                            self.args.pop();
                            next = Atom(result);
                            continue;
                        }
                        let x = self.args.bind(&mut self.cells, e, env)?;
                        next = Code(e, self.alloc(Cell::Slot(x, env)));
                        continue;
                    }
                    Cell::Alias(v) => {
                        next = Atom(v);
                        continue;
                    }
                    Cell::Family(..)
                    | Cell::Data(..)
                    | Cell::Big(_)
                    | Cell::Saved(_)
                    | Cell::Wide(_)
                    | Cell::Shifted(..)
                    | Cell::Power(_)
                    | Cell::Ones(_)
                    | Cell::Inverted(..) => t,
                    _ => return None,
                },
            };
            loop {
                if self.args.len() != self.base {
                    return None;
                }
                if self.update != 0 {
                    if self.update == value {
                        return None;
                    }
                    self.cells[self.update as usize] = Cell::Alias(value);
                }
                let Some(frame) = self.frames.pop() else {
                    self.update = 0;
                    let result = self.result(value);
                    if !probe || result.is_some() || path.len() >= 4 {
                        return result;
                    }
                    let (ctor, _) = self.fields(value)?;
                    let family = self.p.ctor(ctor)?.induct;
                    if !self.p.returns_type(self.p.get(family)?.ty) {
                        return None;
                    }
                    path.push(ctor);
                    next = Atom(self.project(value, 0)?);
                    continue 'run;
                };
                self.update = frame.update;
                self.base = frame.base;
                match frame.need {
                    Need::Branch(dependent) => {
                        let proof = if dependent {
                            Some(self.args.pop()?)
                        } else {
                            None
                        };
                        let yes = self.args.pop()?;
                        let no = self.args.pop()?;
                        let branch = if value == (SYM | self.prim.yes) {
                            yes
                        } else if value == (SYM | self.prim.no) {
                            no
                        } else {
                            return None;
                        };
                        if let Some(answer) = self.branch_answer() {
                            self.args.truncate(self.base);
                            value = answer;
                            continue;
                        }
                        if let Some(p) = proof {
                            self.args.push(p);
                        }
                        next = Atom(branch);
                        continue 'run;
                    }
                    Need::Memo => {}
                    Need::Observe(k, x, y) => {
                        self.observing = false;
                        if value & KIND == NUM {
                            self.remember_answer(k, x, y, value);
                        }
                        // A table indexed by a small natural often has many
                        // modest entries. Do not suppress nested sharing on
                        // a miss: adjacent indices can share the same work.
                        let indexed = y == 0 && x & KIND == NUM;
                        if value & KIND == 0
                            && matches!(self.cells[value as usize], Cell::Big(_))
                            && let Some((n, _)) = self.wide_ref(value)
                            && (n.bit_len() >= 32768 || (indexed && self.calls.len() < 2048))
                            && n.bit_len() <= (4 << 23)
                            && self.retained < 96 << 20
                            && let Some(key) = self.call_key(k, x, y)
                        {
                            if key.2 & KIND == RAW {
                                self.naturals.save(key, &n.number())
                            }
                            self.retained += n.bit_len().div_ceil(8);
                            if !indexed {
                                self.worth_sharing.insert(k, ());
                            }
                            self.calls.insert(key, value);
                        }
                    }
                    Need::KLeft => {
                        let y = self.args[self.args.len() - 5];
                        self.need(Need::KRight(value));
                        next = Atom(y);
                        continue 'run;
                    }
                    Need::FieldLeft(y) => {
                        self.need(Need::KRight(value));
                        next = Atom(y);
                        continue 'run;
                    }
                    Need::KRight(x) => {
                        if !self.same_endpoint(x, value) {
                            let (a, b) = self.nat_wrapper(x, value)?;
                            self.need(Need::FieldLeft(b));
                            next = Atom(a);
                            continue 'run;
                        }
                        let minor = self.args[self.args.len() - 4];
                        self.args.truncate(self.args.len() - 6);
                        next = Atom(minor);
                        continue 'run;
                    }
                    Need::Project(i) => {
                        next = Atom(self.project(value, i)?);
                        continue 'run;
                    }
                    Need::Length(first, n) => {
                        let (h, x) = self.fields(value)?;
                        let mut total = n;
                        if h == self.prim.list_cons {
                            if let Some(&m) = self.lengths.get(&value) {
                                total = n.checked_add(m)?
                            } else {
                                self.need(Need::Length(
                                    if n == 0 { value } else { first },
                                    n.checked_add(1)?,
                                ));
                                next = Atom(self.element(x, 0)?);
                                continue 'run;
                            }
                        } else if h != self.prim.list_nil {
                            return None;
                        }
                        if n != 0 && self.lengths.len() < 131072 {
                            self.lengths.insert(first, total);
                        }
                        value = self.num(u64::from(total))
                    }
                    Need::GetFin => {
                        let (h, x) = self.fields(value)?;
                        if h != self.prim.fin_mk {
                            return None;
                        }
                        self.need(Need::GetVal { optional: false });
                        next = Atom(self.element(x, 1)?);
                        continue 'run;
                    }
                    Need::GetVal { optional } => {
                        let remaining = self.small(value)?.try_into().ok()?;
                        let list = self.args.pop()?;
                        self.need(Need::Index {
                            remaining,
                            optional,
                        });
                        next = Atom(list);
                        continue 'run;
                    }
                    Need::Index {
                        remaining,
                        optional,
                    } => {
                        let (h, x) = self.fields(value)?;
                        if optional && h == self.prim.list_nil {
                            value = self.option(None)?
                        } else if h != self.prim.list_cons {
                            return None;
                        } else if remaining == 0 {
                            let item = self.element(x, 1)?;
                            if optional {
                                value = self.option(Some(item))?
                            } else {
                                next = Atom(item);
                                continue 'run;
                            }
                        } else {
                            self.need(Need::Index {
                                remaining: remaining - 1,
                                optional,
                            });
                            next = Atom(self.element(x, 0)?);
                            continue 'run;
                        }
                    }
                    Need::Last => {
                        let (h, x) = self.fields(value)?;
                        let previous = self.args.pop()?;
                        if h == self.prim.list_nil {
                            let item = if previous == 0 {
                                None
                            } else {
                                Some(self.project(previous, 0)?)
                            };
                            value = self.option(item)?;
                        } else if h == self.prim.list_cons {
                            self.args.push(value);
                            self.need(Need::Last);
                            next = Atom(self.element(x, 0)?);
                            continue 'run;
                        } else {
                            return None;
                        }
                    }
                    Need::Succ => value = self.op(Op::Add, value, NUM | 1)?,
                    Need::Log2 => value = self.num(self.log2(value)?),
                    Need::Rec(r) => {
                        next = self.iota(r, value)?;
                        continue 'run;
                    }
                    Need::Left(op) => {
                        let right = self.args.pop()?;
                        self.need(Need::Right(op, value));
                        next = Atom(right);
                        continue 'run;
                    }
                    Need::Right(op, a) => value = self.op(op, a, value)?,
                    Need::Quot => {
                        let (name, x) = self.fields(value)?;
                        if !matches!(self.p.get(name)?.kind, Kind::Quot(1)) {
                            return None;
                        }
                        next = Atom(self.args.pop()?);
                        self.args.push(self.element(x, 0)?);
                        continue 'run;
                    }
                }
            }
        }
    }
}

impl Check<'_> {
    pub(super) fn compute(&mut self, v: V) -> R<Option<V>> {
        let m = self.h.memo[v as usize].wh;
        if m != 0 {
            return Ok(Some(m));
        }
        let mut vm = Machine::new(self);
        vm.speculative = self.budget != u64::MAX;
        vm.short_probe = self.top(v) != 0;
        let value = vm
            .input(self, v, &mut Map::default(), &mut Map::default(), 0)
            .and_then(|root| vm.run(root, &mut Args::new(), false));
        if self.trace && value.is_none() {
            let detail = match vm.last {
                Atom(t) if t & KIND == 0 => format!("{:?}", vm.cells.get(t as usize)),
                Code(e, _) => format!("tag {}", self.p.expr(e).tag()),
                _ => String::new(),
            };
            eprintln!(
                "compute fail tag {:?} {} symbol {} args {} cont {:?} frames {} fuel {}",
                vm.last,
                detail,
                self.p.names.display(vm.symbol),
                vm.args.len() - vm.base,
                vm.frames.last().map(|f| f.need),
                vm.frames.len(),
                vm.fuel
            );
        }
        if vm.fuel > 500_000 && std::env::var_os("LECK_KERNEL_STATS").is_some() {
            eprintln!(
                "compute {} steps {} collections {} slots {} cached {} shared {} success",
                vm.fuel,
                vm.gc_count,
                vm.cells.len(),
                vm.calls.len(),
                vm.saved.len(),
                value.is_some()
            );
        }
        let r = match value {
            Some(Scalar::Number(n)) => self.v(Small(n)),
            Some(Scalar::Big(n)) => self.intern_big(n)?,
            Some(Scalar::Bool(b)) => self.boolean(b)?,
            None => return Ok(None),
        };
        self.h.memo[v as usize].wh = r;
        Ok(Some(r))
    }
    // A differing observation is enough to refute equality of data. Agreement
    // on a prefix can never prove equality. Every intermediate constructor
    // must belong to an inductive family that cannot inhabit Prop.
    pub(super) fn separated(&self, a: V, b: V) -> bool {
        let observe = |v| {
            let mut vm = Machine::new(self);
            let mut path = Args::new();
            let root = vm.input(self, v, &mut Map::default(), &mut Map::default(), 0)?;
            let val = vm.run(root, &mut path, true);
            if self.trace {
                eprintln!(
                    "probe {} {:?} {} {:?} {} {}",
                    self.describe(v, 1),
                    vm.last,
                    self.p.names.display(vm.symbol),
                    path,
                    vm.fuel,
                    val.is_some()
                )
            }
            Some((path, val?))
        };
        matches!((observe(a),observe(b)),(Some((p,x)),Some((q,y))) if p==q && x!=y)
    }
    pub(super) fn scalar(&self, v: V) -> bool {
        matches!(self.node(v), Small(_) | Big(_))
            || matches!(self.node(v),Const(k,0) if k==self.prim.yes||k==self.prim.no||k==self.prim.zero)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_lookup_requires_the_qualified_name_and_definition() {
        let src = br#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"sub"}}
{"in":2,"str":{"pre":0,"str":"List"}}
{"in":3,"str":{"pre":2,"str":"length"}}
{"in":4,"str":{"pre":2,"str":"get"}}
{"in":5,"str":{"pre":0,"str":"ite"}}
{"in":6,"str":{"pre":0,"str":"dite"}}
{"in":7,"str":{"pre":0,"str":"Nat"}}
{"in":8,"str":{"pre":7,"str":"log2"}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":6,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":8,"type":0}}
"#;
        let p = Program::decode(&src[..], src.len() as u64).unwrap();
        p.check(1).unwrap();
        let prim = primitive::Primitives::new(&p);
        assert!(prim.ops.is_empty());
        assert_eq!(prim.get, NONE);
        assert_eq!(prim.length, NONE);
        assert_eq!(prim.ite, NONE);
        assert_eq!(prim.dite, NONE);
        assert_eq!(prim.log2, NONE);
    }

    // Mock only the dispatch table. These tests isolate machine operations
    // from the independent prelude identity checks above.
    fn two_symbols() -> Program {
        let mut p = Program::default();
        p.by_name.extend([NONE, 0, 1]);
        for name in [1, 2] {
            p.decls.push(Decl {
                name,
                params: 0,
                ty: 0,
                kind: Kind::Axiom,
                group: 0,
            });
        }
        p
    }

    fn symbols_with_wrapper() -> Program {
        let mut p = two_symbols();
        p.decls[1].kind = Kind::Ctor(0);
        p.ctors.push(Ctor {
            induct: 2,
            idx: 0,
            params: 0,
            fields: 1,
        });
        p
    }

    #[test]
    fn casts_compare_closed_inductive_types_without_erasing_levels() {
        // Start at Eq.rec's first endpoint. The minor may be selected
        // only if conversion establishes equality of the two endpoints.
        for (levels, right, equal) in [(0, 1, true), (0, 2, false), (1, 1, false)] {
            let mut p = two_symbols();
            p.exprs.push(Expr::new(SORT, 0, 1));
            for (i, d) in p.decls.iter_mut().enumerate() {
                d.kind = Kind::Ind(i as u32);
                d.params = levels;
            }
            let naturals = Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            c.limit = 2;
            let mut m = Machine::new(&c);
            let left = SYM | 1;
            m.args.extend([0, SYM | right, NUM | 42, 0, left, 0]);
            m.need(Need::KLeft);
            assert!(m.run(left, &mut Args::new(), false) == equal.then_some(Scalar::Number(42)));
        }
    }

    #[test]
    fn reconstructed_endpoints_require_every_field_even_after_collection() {
        let mut p = symbols_with_wrapper();
        p.ctors[0].fields = 3;
        p.exprs.push(Expr::new(NAT, 0, 42));
        p.uses.push(0);
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = 2;
        let mut m = Machine::new(&c);
        let x = m.alloc(Cell::Thunk(0, 0));
        let y = m.alloc(Cell::Thunk(0, 0));
        let a = m.data(2, &[x, y, NUM | 7]);
        let b = m.data(2, &[x, y, NUM | 7]);
        let swapped = m.data(2, &[y, x, NUM | 7]);
        let changed = m.data(2, &[x, y, NUM | 8]);
        let partial = m.data(2, &[x, y]);
        let erased = m.data(2, &[x, 0, NUM | 7]);
        let also_erased = m.data(2, &[x, 0, NUM | 7]);
        m.args
            .extend([a, b, swapped, changed, partial, erased, also_erased]);
        for collect in [false, true] {
            if collect {
                m.collect(&mut Atom(NUM)).unwrap();
            }
            let a = m.args[0];
            assert_ne!(a, m.args[1]);
            assert!(m.same_endpoint(a, m.args[1]));
            for &other in &m.args[2..] {
                assert!(!m.same_endpoint(a, other));
            }
            assert!(!m.same_endpoint(m.args[5], m.args[6]));
        }
    }

    #[test]
    fn constructor_arguments_lost_by_the_machine_cannot_prove_a_cast() {
        for (levels, params) in [(0, 1), (1, 0)] {
            let mut p = symbols_with_wrapper();
            p.decls[1].params = levels;
            p.ctors[0].params = params;
            let naturals = Naturals::default();
            let c = Check::for_test(&p, &naturals);
            let mut m = Machine::new(&c);
            let a = m.data(2, &[NUM | 4]);
            let b = m.data(2, &[NUM | 4]);
            assert!(!m.same_endpoint(a, b));
        }
    }

    #[test]
    fn a_tail_branch_shares_only_fully_observed_naturals() {
        // Model a recursive call with one small index and one wide input.
        // Its guard has just forced the input. Count reductions of the
        // selected branch to distinguish a hit from a fresh computation.
        let mut p = two_symbols();
        p.decls[0].kind = Kind::Ctor(0);
        p.ctors.push(Ctor {
            induct: 3,
            idx: 0,
            params: 0,
            fields: 0,
        });
        let wide = (BigUint::ONE << 2048usize) + 7u32;
        p.big.push(crate::literal::Literal::Inline(wide.clone()));
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = 2;
        c.prim.yes = 1;
        c.prim.ops.insert(2, Op::Add);
        let mut m = Machine::new(&c);
        let run = |m: &mut Machine<'_>, x, y, pending| {
            let start = m.fuel;
            let branch = m.alloc(Cell::Apply2(SYM | 2, NUM | 5, NUM | 7));
            m.need(Need::Observe(9, x, y));
            m.update = pending;
            m.args.extend([NUM | 99, branch]);
            m.need(Need::Branch(false));
            assert!(m.run(SYM | 1, &mut Args::new(), false) == Some(Scalar::Number(12)));
            m.fuel - start
        };
        let literal = m.alloc(Cell::Big(ABS));
        let cold = run(&mut m, NUM, literal, 0);
        m.collect(&mut Atom(NUM)).unwrap();
        assert_eq!(m.cells.len(), 1);
        let y = m.bigint(wide.clone()).unwrap();
        let alias = m.alloc(Cell::Alias(y));
        assert!(run(&mut m, NUM, alias, 0) < cold);
        // Both windows equal the previous input. Even truncation that
        // discards no set bits must give the guard a usable dense key.
        let divisor = m.bigint(BigUint::ONE << 3072usize).unwrap();
        for s in [0, 129] {
            let padded = m.bigint(&wide << s as usize).unwrap();
            let shifted = m.op(Op::Shr, padded, NUM | s).unwrap();
            let low = m.op(Op::Mod, shifted, divisor).unwrap();
            assert!(run(&mut m, NUM, low, 0) < cold);
        }
        assert_eq!(run(&mut m, NUM | 1, y, 0), cold);
        let different = m.bigint(wide + (BigUint::ONE << 1024usize)).unwrap();
        assert_eq!(run(&mut m, NUM, different, 0), cold);
        let pending = m.alloc(Cell::Busy);
        assert_eq!(run(&mut m, NUM, y, pending), cold);
        assert_eq!(m.deref(pending), NUM | 12);
        let lazy = m.alloc(Cell::Thunk(0, 0));
        assert_eq!(run(&mut m, NUM, lazy, 0), cold);
        assert!(matches!(m.cells[lazy as usize], Cell::Thunk(..)));
        m.answers = None;
        assert_eq!(run(&mut m, NUM, y, 0), cold);
    }

    #[test]
    fn a_table_selected_by_a_constructor_is_built_once_per_flag() {
        // Mock f flag = 2^32768. Both flags deliberately produce the same
        // number: distinguish a recomputation from a hit by counting steps.
        let mut p = two_symbols();
        p.decls[0].kind = Kind::Def { rhs: 0, height: 1 };
        p.decls[1].kind = Kind::Def { rhs: 5, height: 1 };
        p.exprs.extend([
            Expr::new(CONST, 1, 0),
            Expr::new(NAT, 0, 2),
            Expr::new(NAT, 0, 32768),
            Expr::new(APP, 0, 1),
            Expr::new(APP, 3, 2),
            Expr::new(LAM, 0, 4),
        ]);
        p.uses.extend([0; 6]);
        for idx in 0..2 {
            p.by_name.push(idx + 2);
            p.decls.push(Decl {
                name: idx + 3,
                params: 0,
                ty: 0,
                kind: Kind::Ctor(idx),
                group: 0,
            });
            p.ctors.push(Ctor {
                induct: 5,
                idx,
                params: 0,
                fields: 0,
            });
        }
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = 4;
        c.prim.ops.insert(1, Op::Pow);
        let mut m = Machine::new(&c);
        let run = |m: &mut Machine<'_>, flag| {
            let start = m.fuel;
            m.args.push(flag);
            let result = m.run(SYM | 2, &mut Args::new(), false);
            assert!(result == Some(Scalar::Big(BigUint::ONE << 32768usize)));
            m.fuel - start
        };
        m.alloc(Cell::Wide(99));
        let cost = run(&mut m, SYM | 3);
        assert_eq!(m.calls.len(), 1);
        m.collect(&mut Atom(NUM)).unwrap();
        let alias = m.alloc(Cell::Alias(SYM | 3));
        assert!(run(&mut m, alias) < cost);
        assert_eq!(run(&mut m, SYM | 4), cost);
        assert_eq!(m.calls.len(), 2);
        let lazy = m.alloc(Cell::Thunk(0, 0));
        assert_eq!(run(&mut m, lazy), cost);
        assert!(matches!(m.cells[lazy as usize], Cell::Thunk(..)));
        assert_eq!(m.calls.len(), 2);
        assert!(naturals.store.lock().unwrap().1.is_empty());
    }

    #[test]
    fn only_a_closed_flag_keeps_a_table_across_temporary_allocation_pressure() {
        let mut p = two_symbols();
        for (i, d) in p.decls.iter_mut().enumerate() {
            d.kind = Kind::Ctor(i as u32);
            p.ctors.push(Ctor {
                induct: 3,
                idx: i as u32,
                params: 0,
                fields: 0,
            });
        }
        p.exprs
            .extend([Expr::new(BVAR, 0, 0), Expr::new(APP, 0, 0)]);
        p.uses.extend([1, 1]);
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let flag = SYM | 1;
        let other = SYM | 2;
        let alias = m.alloc(Cell::Alias(flag));
        let env = m.alloc(Cell::Slot(alias, 0));
        let first = m.suspend(1, env).unwrap();
        m.cells[first as usize] = Cell::Alias(NUM | 9);
        let ordinary = m.alloc(Cell::Slot(NUM | 7, 0));
        m.suspend(1, ordinary).unwrap();
        assert_eq!(m.captured.len(), 2);
        m.big_bytes = 80 << 20;
        m.collect(&mut Atom(NUM)).unwrap();
        assert_eq!(m.captured.len(), 1);
        let env = m.alloc(Cell::Slot(flag, 0));
        let moved = m.suspend(1, env).unwrap();
        assert_eq!(m.deref(moved), NUM | 9);
        let env = m.alloc(Cell::Slot(other, 0));
        assert_ne!(m.suspend(1, env), Some(moved));
        m.big_bytes = 128 << 20;
        m.collect(&mut Atom(NUM)).unwrap();
        assert!(m.captured.is_empty());
        assert_eq!(m.cells.len(), 1);
    }

    #[test]
    fn a_unary_table_shares_distinct_entries_without_suppressing_inner_calls() {
        // f i = 3^i, small enough to miss the ordinary wide-result cache.
        let mut p = two_symbols();
        p.decls[0].kind = Kind::Def { rhs: 0, height: 1 };
        p.decls[1].kind = Kind::Def { rhs: 5, height: 1 };
        p.exprs.extend([
            Expr::new(CONST, 1, 0),
            Expr::new(NAT, 0, 3),
            Expr::new(BVAR, 0, 0),
            Expr::new(APP, 0, 1),
            Expr::new(APP, 3, 2),
            Expr::new(LAM, 0, 4),
        ]);
        p.uses.extend([0, 0, 1, 0, 1, 0]);
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = 2;
        c.prim.ops.insert(1, Op::Pow);
        let mut m = Machine::new(&c);
        let run = |m: &mut Machine<'_>, i: u32| {
            let start = m.fuel;
            m.args.push(NUM | i);
            let result = m.run(SYM | 2, &mut Args::new(), false);
            assert!(result == Some(Scalar::Big(BigUint::from(3u32).pow(i as usize))));
            m.fuel - start
        };
        let cold = run(&mut m, 100);
        m.collect(&mut Atom(NUM)).unwrap();
        assert_eq!(run(&mut m, 101), cold);
        assert!(run(&mut m, 100) < cold);
        assert_eq!(m.calls.len(), 2);
        assert!(!m.worth_sharing.contains_key(&2));
        assert!(naturals.store.lock().unwrap().1.is_empty());
    }

    #[test]
    fn closure_applications_use_exact_keys_only_until_collection() {
        // Two instances of the same body, fun i => x + i.
        let mut p = two_symbols();
        p.exprs.extend([
            Expr::new(CONST, 1, 0),
            Expr::new(BVAR, 0, 1),
            Expr::new(BVAR, 0, 0),
            Expr::new(APP, 0, 1),
            Expr::new(APP, 3, 2),
        ]);
        p.uses.extend([0, 2, 1, 2, 3]);
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.prim.ops.insert(1, Op::Add);
        c.limit = 2;
        let mut m = Machine::new(&c);
        let closure = |m: &mut Machine<'_>, x| {
            let env = m.alloc(Cell::Slot(NUM | x, 0));
            m.alloc(Cell::Lam(4, env))
        };
        let call = |m: &mut Machine<'_>, f, i, expected| {
            m.args.push(i);
            let before = m.fuel;
            assert!(m.run(f, &mut Args::new(), false) == Some(Scalar::Number(expected)));
            m.fuel - before
        };
        let f = closure(&mut m, 3);
        let g = closure(&mut m, 8);
        let cost = call(&mut m, f, NUM | 4, 7);
        let alias = m.alloc(Cell::Alias(NUM | 4));
        assert!(call(&mut m, f, alias, 7) < cost);
        assert_eq!(call(&mut m, g, NUM | 4, 12), cost);
        assert_eq!(call(&mut m, f, NUM | 5, 8), cost);
        let pending = m.alloc(Cell::Thunk(2, 0));
        m.args.push(pending);
        assert_eq!(m.application(f), None);
        assert!(matches!(m.cells[pending as usize], Cell::Thunk(..)));
        m.args.pop();
        m.args.push(NUM | 9);
        assert_eq!(m.application(f), None);
        assert_eq!(m.application(f), None);
        m.args.pop();
        m.update = 0;
        m.collect(&mut Atom(NUM)).unwrap();
        assert!(m.applications.is_empty());
        assert_eq!(m.cells.len(), 1);
        let recycled = closure(&mut m, 12);
        assert_eq!(recycled, f);
        assert_eq!(call(&mut m, recycled, NUM | 4, 16), cost);
    }

    #[test]
    fn indexed_computation_shares_only_the_same_call_across_collections() {
        // f x y i = x - (y - i). Reversing x and y changes the answer.
        let mut p = two_symbols();
        // The inner subtraction is suspended, so it must not be an opaque axiom.
        p.decls[0].kind = Kind::Def { rhs: 0, height: 1 };
        p.decls[1].kind = Kind::Def { rhs: 10, height: 1 };
        p.exprs.extend([
            Expr::new(CONST, 1, 0),
            Expr::new(BVAR, 0, 2),
            Expr::new(BVAR, 0, 1),
            Expr::new(BVAR, 0, 0),
            Expr::new(APP, 0, 2),
            Expr::new(APP, 4, 3),
            Expr::new(APP, 0, 1),
            Expr::new(APP, 6, 5),
            Expr::new(LAM, 0, 7),
            Expr::new(LAM, 0, 8),
            Expr::new(LAM, 0, 9),
        ]);
        p.uses.extend([0, 4, 2, 1, 2, 3, 4, 7, 3, 1, 0]);
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.prim.ops.insert(1, Op::Sub);
        c.limit = 2;
        let mut m = Machine::new(&c);
        let call = |m: &mut Machine<'_>, x, y, i, expected| {
            m.args.extend([NUM | i, y, x]);
            let before = m.fuel;
            assert!(m.run(SYM | 2, &mut Args::new(), false) == Some(Scalar::Number(expected)));
            m.fuel - before
        };
        let x = m.alloc(Cell::Wide(11));
        let y = m.alloc(Cell::Wide(7));
        let unshared = call(&mut m, x, y, 3, 7);
        m.args.extend([x, y]);
        m.collect(&mut Atom(NUM)).unwrap();
        let y = m.args.pop().unwrap();
        let x = m.args.pop().unwrap();
        assert_eq!(call(&mut m, x, y, 3, 7), unshared);
        m.args.extend([y, x]);
        m.collect(&mut Atom(NUM)).unwrap();
        let moved_x = m.args.pop().unwrap();
        let moved_y = m.args.pop().unwrap();
        assert_ne!(x, moved_x);
        assert!(call(&mut m, moved_x, moved_y, 3, 7) < unshared);
        assert_eq!(call(&mut m, moved_y, moved_x, 3, 0), unshared);
        assert_eq!(call(&mut m, moved_x, moved_y, 2, 6), unshared);
    }

    #[test]
    fn shared_applications_and_projections_are_forced_once() {
        let p = symbols_with_wrapper();
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = 2;
        c.prim.ops.insert(1, Op::Add);
        let add = c.v(Const(1, 0));
        let wrap = c.v(Const(2, 0));
        let mut x = c.v(Small(1));
        // Each level uses the same projection twice. Tree evaluation would
        // double the work per level even though the input grows linearly.
        for _ in 0..12 {
            let record = c.app(wrap, x);
            let field = c.v(Proj(2, 0, record));
            x = c.apps(add, &[field, field]);
        }
        let mut m = Machine::new(&c);
        let mut inputs = Map::default();
        let root = m.input(&c, x, &mut inputs, &mut Map::default(), 0).unwrap();
        assert!(m.run(root, &mut Args::new(), false) == Some(Scalar::Number(4096)));
        assert!(m.fuel < 256, "shared input expanded in {} steps", m.fuel);
        for (v, t) in inputs {
            if matches!(c.node(v), App(..) | Proj(..)) {
                assert!(matches!(m.cells[t as usize], Cell::Alias(_)));
            }
        }
        // The first constructor allocation triggers a collection while both
        // a projection and its surrounding applications are awaiting results.
        let mut m = Machine::new(&c);
        m.alloc(Cell::Wide(99)); // Dead cell, so the live IDs must move.
        let root = m
            .input(&c, x, &mut Map::default(), &mut Map::default(), 0)
            .unwrap();
        m.threshold = m.cells.len();
        assert!(m.run(root, &mut Args::new(), false) == Some(Scalar::Number(4096)));
        assert_eq!(m.gc_count, 1);

        // Another observation can use the checker's computed scalar directly.
        let n = c.compute(x).unwrap().unwrap();
        assert_eq!(c.node(n), Small(4096));
        let mut m = Machine::new(&c);
        let t = m.input(&c, x, &mut Map::default(), &mut Map::default(), 0);
        assert_eq!(t, Some(NUM | 4096));
    }

    #[test]
    fn a_shared_function_does_not_capture_its_callers_arguments() {
        let p = symbols_with_wrapper();
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = 2;
        c.prim.ops.insert(1, Op::Add);
        let mut m = Machine::new(&c);
        let add = SYM | 1;
        let partial = m.alloc(Cell::App(add, NUM | 10));
        let record = m.data(2, &[partial]);
        let f = m.alloc(Cell::Proj(0, record));
        let a = m.alloc(Cell::App(f, NUM | 1));
        let b = m.alloc(Cell::App(f, NUM | 2));
        let sum = m.alloc(Cell::Apply2(add, a, b));
        assert!(m.run(sum, &mut Args::new(), false) == Some(Scalar::Number(23)));
    }

    #[test]
    fn a_shared_closure_retains_the_let_but_not_its_callers_argument() {
        // f := (fun seed => let table := seed + 1; fun i => table + i) 39
        // f 1 + f 2 must share the table and still use two different indices.
        let mut p = two_symbols();
        // A deferred call to an axiom would be opaque to the machine.
        p.decls[0].kind = Kind::Def { rhs: 4, height: 1 };
        p.exprs.extend([
            Expr::new(CONST, 1, 0),
            Expr::new(BVAR, 0, 0),
            Expr::new(BVAR, 0, 1),
            Expr::new(APP, 0, 1),
            Expr::new(NAT, 0, 1),
            Expr::new(APP, 3, 4),
            Expr::new(APP, 0, 2),
            Expr::new(APP, 6, 1),
            Expr::new(LAM, 0, 7),
            Expr::new(LET, 0, 8),
            Expr::new(LAM, 0, 9),
        ]);
        p.lets.push((0, 5));
        p.uses.extend([0, 1, 2, 1, 0, 1, 2, 3, 1, 1, 0]);
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = 2;
        c.prim.ops.insert(1, Op::Add);
        for collect in [false, true] {
            let mut m = Machine::new(&c);
            m.alloc(Cell::Wide(99));
            let f = m.alloc(Cell::App(RAW | 10, NUM | 39));
            let a = m.alloc(Cell::App(f, NUM | 1));
            let b = m.alloc(Cell::App(f, NUM | 2));
            let sum = m.alloc(Cell::Apply2(SYM | 1, a, b));
            if collect {
                // Move the marked function after binding seed, before the let.
                m.threshold = m.cells.len();
            }
            assert!(m.run(sum, &mut Args::new(), false) == Some(Scalar::Number(83)));
            assert_eq!(m.gc_count, u32::from(collect));
            let mut closures = m.cells.iter().filter_map(|cell| match cell {
                Cell::Lam(7, env) => Some(*env),
                _ => None,
            });
            let table = m.slot(closures.next().unwrap(), 0).unwrap();
            assert_eq!(m.deref(table), NUM | 40);
            assert_eq!(closures.next(), None);
        }
    }

    #[test]
    fn a_pending_function_update_does_not_keep_a_dead_capture_alive() {
        let p = two_symbols();
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let capture = m.alloc(Cell::Wide(42));
        let f = m.alloc(Cell::App(SYM | 1, capture));
        m.args.push(NUM | 7);
        m.args.mark(f);
        m.collect(&mut Atom(NUM | 1)).unwrap();
        assert_eq!(m.cells.len(), 1);
        m.alloc(Cell::Wide(3));
        let reused = m.alloc(Cell::Wide(4));
        assert_eq!(reused, f);
        assert_eq!(m.args.bind(&mut m.cells, 9, 0), Some(NUM | 7));
        assert!(matches!(m.cells[reused as usize], Cell::Wide(4)));
    }

    #[test]
    fn replacing_an_argument_cannot_publish_an_unrelated_lambda() {
        for truncate in [true, false] {
            let mut cells = [Cell::Empty, Cell::Thunk(9, 0)];
            let mut args = Spine::default();
            args.push(NUM | 1);
            args.mark(1);
            if truncate {
                args.truncate(0);
            } else {
                args.pop();
            }
            args.push(NUM | 2);
            assert_eq!(args.bind(&mut cells, 5, 0), Some(NUM | 2));
            assert!(matches!(cells[1], Cell::Thunk(9, 0)));
        }
    }

    #[test]
    fn batched_calls_preserve_slots_and_caller_arguments() {
        // (fun a₀ ... aₙ => aᵢ) 1 ... (n+1), around the run boundary.
        // The probe follows the original one-dispatch-at-a-time path.
        for arity in [1, 2, 7, 8, 9, 13] {
            for index in 0..arity {
                let mut p = two_symbols();
                p.exprs.push(Expr::new(BVAR, 0, index));
                p.uses.push(1 << index);
                let mut root = 0;
                for _ in 0..arity {
                    p.exprs.push(Expr::new(LAM, 0, root));
                    p.uses.push(p.uses[root as usize] >> 1);
                    root += 1;
                }
                for n in 1..=arity {
                    p.exprs.push(Expr::new(NAT, 0, n));
                    p.exprs.push(Expr::new(APP, root, root + 1));
                    p.uses.extend([0, 0]);
                    root += 2;
                }
                let naturals = Naturals::default();
                let c = Check::for_test(&p, &naturals);
                for probe in [false, true] {
                    let mut m = Machine::new(&c);
                    m.args.push(NUM | 99);
                    m.base = 1;
                    assert!(
                        m.run(RAW | root, &mut Args::new(), probe)
                            == Some(Scalar::Number(u64::from(arity - index)))
                    );
                    assert_eq!(*m.args, [NUM | 99]);
                    // Removing the last argument cannot consume the caller's.
                    let mut partial = Machine::new(&c);
                    partial.args.push(NUM | 99);
                    partial.base = 1;
                    assert!(
                        partial
                            .run(RAW | (root - 2), &mut Args::new(), probe)
                            .is_none()
                    );
                    assert_eq!(*partial.args, [NUM | 99]);
                }
            }
        }
    }

    #[test]
    fn symbolic_call_must_preserve_both_arguments_in_order() {
        // Three wrappers around subtraction: f x y, f y x, and f x x.
        for (left, right, identity, result) in [(1, 0, true, 5), (0, 1, false, 0), (1, 1, false, 0)]
        {
            let mut p = two_symbols();
            p.exprs.extend([
                Expr::new(CONST, 1, 0),
                Expr::new(BVAR, 0, left),
                Expr::new(BVAR, 0, right),
                Expr::new(APP, 0, 1),
                Expr::new(APP, 3, 2),
                Expr::new(LAM, 0, 4),
                Expr::new(LAM, 0, 5),
            ]);
            let uses = (1 << left) | (1 << right);
            p.uses
                .extend([0, 1 << left, 1 << right, 1 << left, uses, uses >> 1, 0]);
            let naturals = Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            c.prim.ops.insert(1, Op::Sub);
            c.limit = 2;
            let mut m = Machine::new(&c);
            assert_eq!(matches!(m.resolve_binary(6), Some(Op::Sub)), identity);
            m.args.extend([NUM | 2, NUM | 7]);
            assert!(m.run(RAW | 6, &mut Args::new(), false) == Some(Scalar::Number(result)));
        }
    }

    #[test]
    fn selector_requires_one_final_projection_of_the_record() {
        // fun A r i => r.2. Substituting A for r, adding a projection or
        // applying the result must prevent specialization.
        for (slot, outer, field) in [
            (1, Expr::new(PROJ, 0, 4), Some(1)),
            (2, Expr::new(PROJ, 0, 4), None),
            (1, Expr::new(APP, 5, 0), None),
            (1, Expr::new(PROJ, 0, 5), None),
        ] {
            let mut p = two_symbols();
            p.decls[0].ty = 3;
            p.decls[0].kind = Kind::Def { rhs: 9, height: 1 };
            p.projections.push((2, 1));
            p.exprs.extend([
                Expr::new(CONST, 2, 0),
                Expr::new(PI, 0, 0),
                Expr::new(PI, 0, 1),
                Expr::new(PI, 0, 2),
                Expr::new(BVAR, 0, slot),
                Expr::new(PROJ, 0, 4),
                outer,
                Expr::new(LAM, 0, 6),
                Expr::new(LAM, 0, 7),
                Expr::new(LAM, 0, 8),
            ]);
            let b = 1 << slot;
            p.uses.extend([0, 0, 0, 0, b, b, b, b >> 1, b >> 2, 0]);
            let naturals = Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            c.limit = 2;
            c.prim.nat = 2;
            let mut m = Machine::new(&c);
            assert_eq!(m.selector(1, NUM | 3), field);
            assert_eq!(m.selector(1, NUM | 64), None);
            assert_eq!(m.selector(1, 0), None);
            assert_eq!(m.selectors.len(), 1);
        }
    }

    #[test]
    fn a_completed_observation_is_available_after_a_long_reduction() {
        let p = Program::default();
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        m.fuel = 16_000_000_000;
        assert!(m.run(NUM | 42, &mut Args::new(), true).is_none());
        m.speculative = true;
        assert!(m.run(NUM | 42, &mut Args::new(), false).is_none());
        m.speculative = false;
        assert!(matches!(
            m.run(NUM | 42, &mut Args::new(), false),
            Some(Scalar::Number(42))
        ));
    }

    #[test]
    fn dependent_branch_forwards_its_evidence_without_forcing_the_other_branch() {
        let mut p = two_symbols();
        for (name, fields) in [(3, 2), (4, 0), (5, 0)] {
            p.by_name.push(p.decls.len() as u32);
            p.decls.push(Decl {
                name,
                params: 0,
                ty: 0,
                kind: Kind::Ctor(p.ctors.len() as u32),
                group: 0,
            });
            p.ctors.push(Ctor {
                induct: 0,
                idx: 0,
                params: 0,
                fields,
            });
        }
        p.exprs
            .extend([Expr::new(BVAR, 0, 0), Expr::new(LAM, 0, 0)]);
        p.uses.extend([1, 0]);
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = 5;
        c.prim.ite = 1;
        c.prim.dite = 2;
        c.prim.yes = 4;
        c.prim.no = 5;
        for op in [1, 2] {
            for tag in [4, 5] {
                let mut m = Machine::new(&c);
                let h = m.data(3, &[NUM | 8, SYM | tag]);
                let good = if op == 1 { NUM | 7 } else { RAW | 1 };
                let (yes, no) = if tag == 4 { (good, 0) } else { (0, good) };
                m.args.extend([no, yes, h, 0, 0]);
                assert!(
                    m.run(SYM | op, &mut Args::new(), false)
                        == Some(Scalar::Number(6 + u64::from(op)))
                );
            }
        }
    }

    #[test]
    fn log2_requires_a_numeral_and_respects_word_boundaries() {
        let p = two_symbols();
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = 2;
        c.prim.log2 = 1;
        for (n, want) in [(0, 0), (1, 0), (2, 1), (3, 1), (4, 2), (u64::MAX, 63)] {
            let mut m = Machine::new(&c);
            let arg = m.num(n);
            m.args.push(arg);
            assert!(m.run(SYM | 1, &mut Args::new(), false) == Some(Scalar::Number(want)));
        }
        let mut m = Machine::new(&c);
        m.args.push(SYM | 2);
        assert!(m.run(SYM | 1, &mut Args::new(), false).is_none());
    }

    #[test]
    #[ignore = "requires a trusted, complete export of the pinned Lean Init"]
    fn log2_matches_ordinary_reduction() {
        let path = std::env::var("LECK_REFERENCE_EXPORT").unwrap();
        let p = Program::read(std::path::Path::new(&path)).unwrap();
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let log2 = p.names.lookup("Nat.log2").unwrap();
        assert_eq!(c.prim.log2, log2);
        for bits in [0usize, 1, 2, 29, 30, 31, 63, 64, 65, 257, 4096] {
            let x = BigUint::ONE << bits;
            for n in [&x - 1u32, x.clone(), &x + 1u32] {
                let mut eval = |enabled| {
                    c.prim.log2 = if enabled { log2 } else { NONE };
                    let mut m = Machine::new(&c);
                    let arg = m.bigint(n.clone()).unwrap();
                    m.args.push(arg);
                    let result = m.run(SYM | log2, &mut Args::new(), false).unwrap();
                    (result, m.fuel)
                };
                let (fast, steps) = eval(true);
                let (ordinary, baseline) = eval(false);
                assert!(fast == ordinary);
                if bits >= 64 {
                    assert!(steps < baseline);
                }
            }
        }
    }

    #[test]
    fn list_observations_follow_the_spine_and_stop_on_unknown_data() {
        let p = two_symbols();
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = 2;
        c.prim.length = 1;
        c.prim.get = 2;
        c.prim.list_nil = 3;
        c.prim.list_cons = 4;
        c.prim.fin_mk = 5;
        for (op, index, want) in [
            (1, 0, Some(3)),
            (2, 0, Some(7)),
            (2, 2, Some(9)),
            (2, 3, None),
            (2, 4, None),
        ] {
            let mut m = Machine::new(&c);
            let mut xs = m.data(3, &[]);
            for n in [9, 8, 7] {
                xs = m.data(4, &[xs, NUM | n]);
            }
            if op == 2 {
                let fin = m.data(if index == 4 { 6 } else { 5 }, &[0, NUM | index]);
                m.args.push(fin);
            }
            m.args.extend([xs, 0]);
            assert!(m.run(SYM | op, &mut Args::new(), false) == want.map(Scalar::Number));
        }
    }

    #[test]
    fn optional_lookup_distinguishes_absence_from_stuck_data() {
        let mut p = two_symbols();
        for (name, fields) in [(3, 0), (4, 2), (5, 0), (6, 1)] {
            p.by_name.push(p.decls.len() as u32);
            p.decls.push(Decl {
                name,
                params: 0,
                ty: 0,
                kind: Kind::Ctor(p.ctors.len() as u32),
                group: 0,
            });
            p.ctors.push(Ctor {
                induct: 0,
                idx: 0,
                params: 0,
                fields,
            });
        }
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = 6;
        c.prim.lookup = 1;
        c.prim.last = 2;
        c.prim.list_nil = 3;
        c.prim.list_cons = 4;
        c.prim.none = 5;
        c.prim.some = 6;
        // None at the outer level means the machine itself declined.
        let run = |op, index, len, closed| -> Option<Option<u64>> {
            let mut m = Machine::new(&c);
            let mut list = if closed { m.data(3, &[]) } else { 0 };
            for i in (0..len).rev() {
                list = m.data(4, &[list, NUM | (10 + i)]);
            }
            if op == 1 {
                m.args.push(NUM | index);
            }
            m.args.extend([list, 0]);
            let root = m.alloc(Cell::Busy);
            m.update = root;
            m.run(SYM | op, &mut Args::new(), false);
            let answer = m.deref(root);
            match m.fields(answer)?.0 {
                5 => Some(None),
                6 => Some(Some(m.small(m.project(answer, 0)?)?)),
                _ => panic!("unexpected option constructor"),
            }
        };
        assert_eq!(run(1, 0, 0, true), Some(None));
        assert_eq!(run(1, 1, 3, true), Some(Some(11)));
        assert_eq!(run(1, 3, 3, true), Some(None));
        assert_eq!(run(1, 1, 3, false), Some(Some(11)));
        assert_eq!(run(1, 3, 3, false), None);
        assert_eq!(run(2, 0, 0, true), Some(None));
        assert_eq!(run(2, 0, 3, true), Some(Some(12)));
        assert_eq!(run(2, 0, 3, false), None);
    }

    #[test]
    fn oversized_counts_are_checked_in_both_evaluators() {
        let p = Program::default();
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let one = c.v(Small(1));
        for (op, count) in [
            (Op::Pow, 1u64 << 32),
            (Op::Shl, 1 << 32),
            (Op::Shl, 256 << 23),
        ] {
            let b = c.v(Small(count));
            assert_eq!(
                c.binary(op, one, b).unwrap_err().kind(),
                crate::ErrorKind::Invalid
            );
            let mut machine = Machine::new(&c);
            let n = machine.num(count);
            assert_eq!(machine.op(op, NUM | 1, n), None);
        }
        let zero = c.v(Small(0));
        let huge = c.v(Small(1 << 32));
        assert_eq!(c.binary(Op::Shl, zero, huge).unwrap(), zero);
        assert!(c.binary(Op::Pow, zero, huge).is_err());
        let mut machine = Machine::new(&c);
        let n = machine.num(1 << 32);
        assert_eq!(machine.op(Op::Shl, NUM, n), Some(NUM));
        assert_eq!(machine.op(Op::Pow, NUM, n), None);
    }

    #[test]
    fn copying_unions_disjoint_slot_demands_in_either_order() {
        let mut p = Program::default();
        p.exprs
            .extend([Expr::new(BVAR, 0, 0), Expr::new(BVAR, 0, 2)]);
        p.uses.extend([1, 4]);
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        for first in [0, 1] {
            let mut m = Machine::new(&c);
            let last = m.alloc(Cell::Wide(73));
            let last = m.alloc(Cell::Slot(last, 0));
            let dead = m.alloc(Cell::Wide(123));
            let middle = m.alloc(Cell::Slot(dead, last));
            let env = m.alloc(Cell::Slot(NUM | 42, middle));
            let thunk = m.alloc(Cell::Thunk(1 - first, env));
            m.args.push(thunk);
            let mut root = Code(first, env);
            for _ in 0..3 {
                m.collect(&mut root).unwrap();
                let Code(_, top) = root else {
                    panic!("missing environment")
                };
                let Cell::Thunk(_, shared) = m.cells[m.args[0] as usize] else {
                    panic!("missing closure")
                };
                assert_eq!(top, shared);
                assert_eq!(m.slot(top, 0), Some(NUM | 42));
                assert_eq!(m.slot(top, 1), Some(0));
                assert_eq!(m.small(m.slot(top, 2).unwrap()), Some(73));
                assert!(!m.cells.iter().any(|v| matches!(v, Cell::Wide(123))));
            }
        }
    }

    #[test]
    fn packed_fields_and_pending_projections_move_together() {
        let mut p = two_symbols();
        p.decls[1].kind = Kind::Ctor(0);
        p.ctors.push(Ctor {
            induct: 1,
            idx: 0,
            params: 0,
            fields: 4,
        });
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        for shrink in [false, true] {
            let mut m = Machine::new(&c);
            m.data(2, &[NUM | 99; 4]);
            let v = m.alloc(Cell::Wide(77));
            let r = m.data(2, &[NUM | 8, v, NUM | 2, NUM | 1]);
            let a = m.alloc(Cell::Alias(r));
            let mut root = Atom(m.alloc(Cell::Proj(2, a)));
            m.threshold = if shrink { 1 << 21 } else { 1 << 20 };
            m.collect(&mut root).unwrap();
            assert_eq!(m.packed.len(), if shrink { 0 } else { 4 });
            if !shrink {
                let Atom(id) = root else { unreachable!() };
                assert_eq!(m.projections, [id]);
                m.threshold = 1 << 21;
                m.collect(&mut root).unwrap();
                assert!(m.packed.is_empty());
            }
            assert!(m.projections.is_empty());
            let Atom(t) = root else { unreachable!() };
            assert!(m.run(t, &mut Args::new(), false) == Some(Scalar::Number(77)));
        }
    }

    #[test]
    fn deferred_field_map_matches_ordinary_reduction() {
        // (fun A r => r.1) at two records, under a noncommutative operation.
        for (binder, limit, specializes) in [(0, 3, true), (1, 3, false), (0, 0, false)] {
            let mut p = two_symbols();
            p.decls[0].kind = Kind::Def { rhs: 6, height: 1 };
            p.decls[1].kind = Kind::Ctor(0);
            p.ctors.push(Ctor {
                induct: 0,
                idx: 0,
                params: 0,
                fields: 2,
            });
            p.by_name.push(2);
            p.decls.push(Decl {
                name: 3,
                params: 0,
                ty: 0,
                kind: Kind::Axiom,
                group: 0,
            });
            p.projections.push((2, 0));
            p.exprs.extend([
                Expr::new(SORT, 0, 0),
                Expr::new(BVAR, 0, 0),
                Expr::new(BVAR, 0, 1),
                Expr::new(BVAR, 0, 2),
                Expr::new(PROJ, 0, 1 + binder),
                Expr::new(LAM, 0, 4),
                Expr::new(LAM, 0, 5),
                Expr::new(CONST, 1, 0),
                Expr::new(APP, 7, 0),
                Expr::new(APP, 8, 2),
                Expr::new(APP, 8, 1),
                Expr::new(APP, 3, 9),
                Expr::new(APP, 11, 10),
            ]);
            let b = 1 << binder;
            p.uses.extend([0, 1, 2, 4, b, b >> 1, 0, 0, 0, 2, 1, 6, 7]);
            let naturals = Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            c.limit = limit;
            c.prim.ops.insert(3, Op::Sub);
            for optimize in [false, true] {
                let mut m = Machine::new(&c);
                let a = m.data(2, &[NUM | 40, NUM | 8]);
                let b = m.data(2, &[NUM | 30, NUM | 3]);
                let f = m.alloc(Cell::Slot(SYM | 3, 0));
                let f = m.alloc(Cell::Slot(a, f));
                let env = m.alloc(Cell::Slot(b, f));
                if optimize {
                    m.threshold = 1 << 21;
                }
                let t = m.suspend(12, env).unwrap();
                assert_eq!(
                    matches!(m.cells[t as usize], Cell::Apply2(..)),
                    optimize && specializes
                );
                let mut root = Atom(t);
                m.collect(&mut root).unwrap();
                let Atom(t) = root else { unreachable!() };
                let got = m.run(t, &mut Args::new(), false);
                if specializes {
                    assert!(got == Some(Scalar::Number(5)));
                } else {
                    assert!(got.is_none());
                }
            }
        }
    }

    #[test]
    fn captured_argument_moves_with_its_thunk() {
        let mut p = Program::default();
        p.exprs
            .extend([Expr::new(BVAR, 0, 0), Expr::new(APP, 0, 0)]);
        p.uses.extend([1, 1]);
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        // A dead cell makes both the argument and the thunk move.
        m.alloc(Cell::Wide(10));
        let x = m.alloc(Cell::Wide(11));
        let env = m.alloc(Cell::Slot(x, 0));
        let thunk = m.suspend(1, env).unwrap();
        assert_eq!(m.suspend(1, env), Some(thunk));
        let mut control = Code(1, env);
        m.collect(&mut control).unwrap();
        let Code(_, env) = control else {
            unreachable!()
        };
        let x = m.slot(env, 0).unwrap();
        let moved = m.captured[&(1, x)];
        assert_ne!(thunk, moved);
        assert_eq!(m.suspend(1, env), Some(moved));
        let other = m.alloc(Cell::Slot(NUM | 12, 0));
        assert_ne!(m.suspend(1, other), Some(moved));
        m.threshold = 1 << 21;
        m.collect(&mut control).unwrap();
        assert!(m.captured.is_empty());
    }

    // A sparse, hand-expandable square. At 4001 64-bit limbs the NTT
    // implementation in dashu-int 0.6.2 dropped a carry worth 2^192.
    // The reference only needs a two-limb product and shifts.
    #[test]
    fn sparse_products_keep_the_top_carry() {
        super::super::on_worker_stack(|| {
            let p = Program::default();
            let naturals = Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            let lo = (BigUint::from((1u64 << 63) + 1) << 64usize) + (u64::MAX - 1);
            for shift in [3999usize * 64, 4000 * 64, 4096 * 64] {
                let x = (BigUint::ONE << shift) + &lo;
                let expected = (BigUint::ONE << (shift * 2)) + (&lo << (shift + 1)) + &lo * &lo;
                let wrong = &expected - (BigUint::ONE << 192usize);
                let a = c.intern_big(x.clone()).unwrap();
                let two = c.v(Small(2));
                let want = c.intern_big(expected.clone()).unwrap();
                let defect = c.intern_big(wrong.clone()).unwrap();
                for (op, b) in [(Op::Mul, a), (Op::Pow, two)] {
                    let r = c.binary(op, a, b).unwrap();
                    assert!(c.eq(want, r).unwrap());
                    assert!(!c.eq(defect, r).unwrap());
                    let mut machine = Machine::new(&c);
                    let v = machine.bigint(x.clone()).unwrap();
                    let arg = if matches!(op, Op::Pow) { NUM | 2 } else { v };
                    let actual = machine.op(op, v, arg).unwrap();
                    let n = machine.large(actual).unwrap();
                    assert!(n == expected);
                    assert!(n != wrong);
                }
            }
        });
    }

    #[test]
    fn word_ops_above_2048_bits_match_exact_naturals_and_gc() {
        let p = Program::default();
        let naturals = Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let a_val = (BigUint::ONE << 2500usize) + (BigUint::ONE << 1000usize) + 0x1234_5678u64;
        let b_val = (BigUint::ONE << 2300usize) + (BigUint::ONE << 64usize) + 0x9abc_def0u64;

        let ops = [
            (Op::Add, &a_val + &b_val),
            (Op::Sub, &a_val - &b_val),
            (Op::Or, &a_val | &b_val),
            (Op::Xor, &a_val ^ &b_val),
            (Op::And, &a_val & &b_val),
        ];

        // Direct word_op paths (>= 2048 bits): Add, Sub, Or, Xor, And, Shl, Mul (wide*small & small*wide).
        {
            let mut m = Machine::new(&c);
            let a = m.bigint(a_val.clone()).unwrap();
            let b = m.bigint(b_val.clone()).unwrap();

            for (op, expected) in &ops {
                let r = m.op(*op, a, b).unwrap();
                assert_eq!(m.large(r).unwrap(), *expected, "{op:?}");
            }
            // Saturating Sub when left < right.
            assert_eq!(m.op(Op::Sub, b, a), Some(NUM));

            // Wide * small and small * wide, plus wide << k.
            let factor = 37u64;
            let f_num = m.num(factor);
            let r1 = m.op(Op::Mul, a, f_num).unwrap();
            let r2 = m.op(Op::Mul, f_num, a).unwrap();
            assert_eq!(m.large(r1).unwrap(), &a_val * factor);
            assert_eq!(m.large(r2).unwrap(), &a_val * factor);

            let s131 = m.num(131);
            let shl = m.op(Op::Shl, a, s131).unwrap();
            assert_eq!(m.large(shl).unwrap(), &a_val << 131usize);

            // Shifted AND on both sides: a & (b >> 73) and (b >> 73) & a.
            let s73 = m.num(73);
            let b_shr = m.op(Op::Shr, b, s73).unwrap();
            let and_r = m.op(Op::And, a, b_shr).unwrap();
            let and_l = m.op(Op::And, b_shr, a).unwrap();
            let want_and = &a_val & (&b_val >> 73usize);
            assert_eq!(m.large(and_r).unwrap(), want_and);
            assert_eq!(m.large(and_l).unwrap(), want_and);

            // Verify Wide::Digits survives GC intact.
            let mut control = Atom(shl);
            m.collect(&mut control).unwrap();
            let Atom(moved) = control else { unreachable!() };
            assert_eq!(m.large(moved).unwrap(), &a_val << 131usize);
        }

        // Also compare against Check::binary.
        let ca = c.intern_big(a_val).unwrap();
        let cb = c.intern_big(b_val).unwrap();
        for (op, expected) in ops {
            let cr = c.binary(op, ca, cb).unwrap();
            let want = c.intern_big(expected).unwrap();
            assert!(c.eq(cr, want).unwrap());
        }
    }
}
