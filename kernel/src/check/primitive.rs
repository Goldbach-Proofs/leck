//! The kernel's literal reductions. Small computations stay unboxed.
use super::*;
use num_traits::{ToPrimitive, Zero};

#[derive(Clone, Copy, Debug)]
pub(super) enum Op {
    Add,
    Sub,
    Mul,
    Pow,
    Div,
    Mod,
    Gcd,
    Beq,
    Ble,
    And,
    Or,
    Xor,
    Shl,
    Shr,
}
use Op::*;

// The original evaluation and a cache miss must use identical Lean
// semantics, including division by zero and truncated subtraction.
#[derive(Clone, Copy)]
pub(super) enum Calculation {
    Binary(Op),
    MaskedShift(u32),
}
pub(super) fn eval_nat(calc: Calculation, x: &BigUint, y: &BigUint) -> R<BigUint> {
    let op = match calc {
        Calculation::Binary(op) => op,
        Calculation::MaskedShift(s) => {
            let ws = compute::band::<false>(y.as_words(), x.as_words(), s);
            return Ok(BigUint::from_words(&ws));
        }
    };
    Ok(match op {
        Add => x + y,
        Sub => {
            if x > y {
                x - y
            } else {
                BigUint::zero()
            }
        }
        Mul => arithmetic::multiply(x, y),
        Div => arithmetic::quotient(x, y),
        Mod => arithmetic::remainder(x, y),
        Pow => {
            // The count must fit even when the base is 0 or 1.
            let exp = y
                .to_u32()
                .and_then(|k| arithmetic::power_count(x.bit_len(), k))
                .ok_or_else(|| Error::invalid("Nat.pow limit"))?;
            if x.is_zero() {
                BigUint::from(u8::from(exp == 0))
            } else if x.bit_len() == 1 {
                x.clone()
            } else {
                arithmetic::power(x, exp)
            }
        }
        Gcd => arithmetic::gcd(x, y),
        And => x & y,
        Or => x | y,
        Xor => x ^ y,
        Shl if x.is_zero() => x.clone(),
        Shl => {
            let bits = y
                .to_u64()
                .and_then(|k| arithmetic::shift_count(x.bit_len(), k))
                .ok_or_else(|| Error::invalid("Nat.shiftLeft limit"))?;
            x << (bits as usize)
        }
        Shr => match y.to_usize() {
            Some(k) if (k as u64) < (x.bit_len() as u64) => x >> k,
            _ => BigUint::zero(),
        },
        Beq | Ble => unreachable!("boolean result"),
    })
}

#[derive(Clone)]
pub(super) struct Primitives {
    pub(super) nat: Name,
    pub(super) ite: Name,
    pub(super) dite: Name,
    pub(super) length: Name,
    pub(super) get: Name,
    pub(super) log2: Name,
    pub(super) lookup: Name,
    pub(super) last: Name,
    pub(super) some: Name,
    pub(super) none: Name,
    pub(super) list_nil: Name,
    pub(super) list_cons: Name,
    pub(super) fin_mk: Name,

    pub(super) string: Name,
    pub(super) zero: Name,
    pub(super) succ: Name,
    pub(super) yes: Name,
    pub(super) no: Name,
    pub(super) ops: Map<Name, Op>,
    pub(super) refl: Name,
}
impl Primitives {
    pub(super) fn new(p: &Program) -> Self {
        let n = |s| p.names.lookup(s).unwrap_or(0);
        let ops = [
            ("add", Add),
            ("sub", Sub),
            ("mul", Mul),
            ("pow", Pow),
            ("div", Div),
            ("mod", Mod),
            ("gcd", Gcd),
            ("beq", Beq),
            ("ble", Ble),
            ("land", And),
            ("lor", Or),
            ("xor", Xor),
            ("shiftLeft", Shl),
            ("shiftRight", Shr),
        ]
        .into_iter()
        .filter_map(|(s, op)| {
            // An absent namespace must never fall back to the root scope.
            let nat = p.names.lookup("Nat")?;
            p.names.get(nat, s).map(|k| (k, op))
        })
        .collect();
        let refl = n("Eq.refl");
        let eq = n("Eq");
        let identity = || -> Option<Name> {
            let ctor = p.ctor(refl)?;
            if ctor.induct != eq || ctor.params != 2 || ctor.fields != 0 {
                return None;
            }
            let mut t = p.get(refl)?.ty;
            for _ in 0..2 {
                let pi = p.expr(t);
                if pi.tag() != PI {
                    return None;
                }
                t = pi.b();
            }
            for var in [0, 0, 1] {
                let node = p.expr(t);
                if node.tag() != APP || p.expr(node.b()) != Expr::new(BVAR, 0, var) {
                    return None;
                }
                t = node.a();
            }
            let head = p.expr(t);
            (head.tag() == CONST && head.a() == eq).then_some(refl)
        };
        // Optional library shortcuts. A missing or changed declaration (including
        // any of its dependencies) always uses ordinary reduction instead.
        let [ite, dite, length, lookup, last, get, log2] = crate::prelude::library_operations(p);
        Self {
            list_nil: n("List.nil"),
            list_cons: n("List.cons"),
            fin_mk: n("Fin.mk"),
            ite,
            dite,
            length,
            get,
            log2,
            lookup,
            last,
            some: n("Option.some"),
            none: n("Option.none"),
            refl: identity().unwrap_or(0),
            nat: n("Nat"),
            zero: n("Nat.zero"),
            succ: n("Nat.succ"),
            string: n("String"),
            yes: n("Bool.true"),
            no: n("Bool.false"),
            ops,
        }
    }
}
impl Check<'_> {
    pub(super) fn validate_nat(&self) -> R<()> {
        let d = self.decl(self.prim.nat)?;
        let Some(info) = self.p.ind(d.name) else {
            invalid!("literal requires the natural numbers")
        };
        require!(
            info.ctors == [self.prim.zero, self.prim.succ]
                && info.params == 0
                && info.indices == 0
                && d.params == 0,
            "invalid Nat shape"
        );
        Ok(())
    }
    pub(super) fn intern_big(&mut self, n: BigUint) -> R<V> {
        self.store_nat(n, None)
    }
    fn store_nat(&mut self, n: BigUint, recipe: Option<(bigint::Recipe, u64)>) -> R<V> {
        if (n.bit_len() as u64) > arithmetic::MAX_BITS {
            invalid!("numeral size limit");
        }
        if let Some(k) = n.to_u64() {
            return Ok(self.v(Small(k)));
        }
        let idx = self.keep_big(n, recipe);
        Ok(self.v(Big(idx)))
    }
    fn number(&mut self, x: V) -> R<Option<V>> {
        // Even during a congruence attempt, reduce a closed definition
        // on the scalar machine. It collects temporary naturals and
        // memoizes only the result in the checker's WHNF table.
        let n = if let Const(k, _) = self.node(x)
            && self.h.memo[x as usize].wh == 0
            && self.top(x) == 0
            && matches!(self.p.get(k).map(|d| d.kind), Some(Kind::Def { .. }))
            && let Some(t) = self.compute(x)?
        {
            t
        } else {
            self.whnf(x)?
        };
        Ok(match self.node(n) {
            Small(_) | Big(_) => Some(n),
            Const(k, _) if k == self.prim.zero => Some(self.v(Small(0))),
            _ => None,
        })
    }
    #[cfg(test)]
    fn as_big(&self, n: V) -> BigUint {
        self.digits(n).clone()
    }
    pub(super) fn boolean(&mut self, b: bool) -> R<V> {
        let n = if b { self.prim.yes } else { self.prim.no };
        let d = self.decl(n)?;
        require!(matches!(d.kind, Kind::Ctor(_)), "expected Bool constructor");
        Ok(self.v(Const(n, 0)))
    }
    fn big_op(&mut self, calc: Calculation, a: V, b: V) -> R<V> {
        let x = self.digits(a);
        let y = self.digits(b);
        match calc {
            Calculation::Binary(Beq) => return self.boolean(*x == *y),
            Calculation::Binary(Ble) => return self.boolean(*x <= *y),
            _ => {}
        }
        let timed = self.h.big.fixed.pool.is_some()
            && (x.bit_len().max(y.bit_len()) >= bigint::MIN_BYTES * 4
                || matches!(calc, Calculation::Binary(Shl | Pow)));
        let start = timed.then(std::time::Instant::now);
        let n = eval_nat(calc, &x, &y)?;
        let recipe = start.map(|start| {
            (
                bigint::Recipe { calc, args: [a, b] },
                start.elapsed().as_nanos() as u64,
            )
        });
        drop((x, y));
        self.store_nat(n, recipe)
    }
    pub(super) fn binary(&mut self, op: Op, a: V, b: V) -> R<V> {
        let (Small(x), Small(y)) = (self.node(a), self.node(b)) else {
            return self.big_op(Calculation::Binary(op), a, b);
        };
        let r = match op {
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
            Shl => {
                if y <= x.leading_zeros() as u64 && y < 64 {
                    Some(x << y)
                } else {
                    None
                }
            }
            Shr => Some(if y >= 64 { 0 } else { x >> y }),
            Beq => return self.boolean(x == y),
            Ble => return self.boolean(x <= y),
        };
        if let Some(z) = r {
            Ok(self.v(Small(z)))
        } else {
            self.big_op(Calculation::Binary(op), a, b)
        }
    }
    pub(super) fn numeric(&self, v: V) -> bool {
        let App(f, _, n) = self.node(v) else {
            return false;
        };
        matches!(self.node(f),Const(k,0) if (n==1&&k==self.prim.succ)||(n==2&&self.prim.ops.contains_key(&k)))
    }
    // Computing (x >> s) & mask must not keep every shifted copy of
    // x in the WHNF table until the end of the declaration. Match only
    // a saturated primitive, and force all three operands as usual.
    fn masked_shift(&mut self, a: V, b: V) -> R<Option<V>> {
        let App(f, _, 2) = self.node(a) else {
            return Ok(None);
        };
        let Const(k, 0) = self.node(f) else {
            return Ok(None);
        };
        if !matches!(self.prim.ops.get(&k), Some(Shr)) {
            return Ok(None);
        }
        let Some(x) = self.number(self.slice(a)[0])? else {
            return Ok(None);
        };
        let Big(_) = self.node(x) else {
            return Ok(None);
        };
        let Some(shift) = self.number(self.slice(a)[1])? else {
            return Ok(None);
        };
        let Small(s) = self.node(shift) else {
            return Ok(None);
        };
        let Ok(s) = u32::try_from(s) else {
            return Ok(None);
        };
        let Some(mask) = self.number(b)? else {
            return Ok(None);
        };
        let Big(_) = self.node(mask) else {
            return Ok(None);
        };
        self.big_op(Calculation::MaskedShift(s), x, mask).map(Some)
    }

    pub(super) fn reduce_nat(&mut self, v: V) -> R<Option<V>> {
        let App(f, _, len) = self.node(v) else {
            return Ok(None);
        };
        match (self.node(f), len) {
            (Const(n, 0), 1) if n == self.prim.succ => {
                let b = self.slice(v)[0];
                // A successor already exposes its constructor. Trying to
                // normalize an open predecessor can force every remaining
                // step of a recursion on a known number. The scalar machine
                // can still find a numeral when the free input is discarded.
                if !locals::closed(self.top(b)) {
                    return self.compute(v);
                }
                let Some(y) = self.number(b)? else {
                    return Ok(None);
                };
                if let Small(k) = self.node(y)
                    && k != u64::MAX
                {
                    return Ok(Some(self.v(Small(k + 1))));
                }
                let one = self.v(Small(1));
                self.binary(Add, y, one).map(Some)
            }
            (Const(n, 0), 2) => {
                let a = self.slice(v)[0];
                let b = self.slice(v)[1];
                let Some(&op) = self.prim.ops.get(&n) else {
                    return Ok(None);
                };
                if matches!(op, And)
                    && let Some(result) = self.masked_shift(a, b)?
                {
                    return Ok(Some(result));
                }
                let Some(x) = self.number(a)? else {
                    return Ok(None);
                };
                let Some(y) = self.number(b)? else {
                    return Ok(None);
                };
                Ok(Some(self.binary(op, x, y)?))
            }
            _ => Ok(None),
        }
    }
    fn builtin(&mut self, name: &str, us: List) -> R<V> {
        let n = self
            .p
            .names
            .lookup(name)
            .ok_or_else(|| Error::invalid(format!("missing primitive {name}")))?;
        self.decl(n)?;
        Ok(self.v(Const(n, us)))
    }
    pub(super) fn expand_literal(&mut self, v: V) -> R<V> {
        let pred = match self.node(v) {
            Small(0) => return Ok(self.v(Const(self.prim.zero, 0))),
            Small(k) => self.v(Small(k - 1)),
            Big(_) => {
                let one = self.v(Small(1));
                self.binary(Sub, v, one)?
            }
            Str(i) => {
                let ch = self.builtin("Char", 0)?;
                let of_nat = self.builtin("Char.ofNat", 0)?;
                let level = self.h.levels.lists.intern(&[0]);
                let nil = self.builtin("List.nil", level)?;
                let cons = self.builtin("List.cons", level)?;
                let mk = self.builtin("String.ofList", 0)?;
                let mut tail = self.app(nil, ch);
                for c in self.p.strings[i as usize].chars().rev() {
                    let n = self.v(Small(c as u64));
                    let value = self.app(of_nat, n);
                    tail = self.apps(cons, &[ch, value, tail]);
                }
                let s = self.app(mk, tail);
                return self.whnf(s);
            }
            _ => return Ok(v),
        };
        let succ = self.v(Const(self.prim.succ, 0));
        Ok(self.app(succ, pred))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bool_and_nat_program() -> Program {
        let src = br#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Nat"}}
{"in":2,"str":{"pre":1,"str":"zero"}}
{"in":3,"str":{"pre":1,"str":"succ"}}
{"in":4,"str":{"pre":1,"str":"add"}}
{"in":5,"str":{"pre":1,"str":"pow"}}
{"in":6,"str":{"pre":0,"str":"Bool"}}
{"in":7,"str":{"pre":6,"str":"false"}}
{"in":8,"str":{"pre":6,"str":"true"}}
{"in":9,"str":{"pre":0,"str":"Char"}}
{"in":10,"str":{"pre":9,"str":"ofNat"}}
{"in":11,"str":{"pre":0,"str":"List"}}
{"in":12,"str":{"pre":11,"str":"nil"}}
{"in":13,"str":{"pre":11,"str":"cons"}}
{"in":14,"str":{"pre":0,"str":"String"}}
{"in":15,"str":{"pre":14,"str":"ofList"}}
{"in":16,"str":{"pre":0,"str":"opaqueNat"}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":6,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":7,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":8,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":9,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":10,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":11,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":12,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":13,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":14,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":15,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":16,"type":0}}
"#;
        let mut p = Program::decode(&src[..], src.len() as u64).unwrap();
        // Mark Bool.false and Bool.true as constructors so boolean() accepts them.
        for (i, name) in [7u32, 8u32].into_iter().enumerate() {
            let idx = p.by_name[name as usize] as usize;
            let cid = p.ctors.len() as u32;
            p.ctors.push(Ctor {
                induct: 6,
                idx: i as u32,
                params: 0,
                fields: 0,
            });
            p.decls[idx].kind = Kind::Ctor(cid);
        }
        p
    }

    #[test]
    fn all_binary_ops_agree_across_word_boundaries_and_evaluators() {
        let p = bool_and_nat_program();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;

        // Include zero, one, 32-bit/33-bit/63-bit/64-bit/65-bit/128-bit boundaries
        // and lean-0017's 2^65 % (2^33 + 1) == 2^32 + 1.
        let vals: Vec<BigUint> = vec![
            BigUint::ZERO,
            BigUint::ONE,
            BigUint::from(2u32),
            BigUint::from((1u64 << 31) - 1),
            BigUint::from(1u64 << 32),
            BigUint::from((1u64 << 32) + 1),
            BigUint::from((1u64 << 33) + 1),
            BigUint::from(1u64 << 63),
            BigUint::from(u64::MAX),
            BigUint::ONE << 64usize,
            (BigUint::ONE << 64usize) + 1u32,
            BigUint::ONE << 65usize,
            (BigUint::ONE << 128usize) - 1u32,
            BigUint::ONE << 128usize,
        ];

        // Explicit lean-0017 regression: 2^65 % (2^33 + 1) = 2^32 + 1.
        let a65 = c.intern_big(BigUint::ONE << 65usize).unwrap();
        let d33 = c.intern_big(BigUint::from((1u64 << 33) + 1)).unwrap();
        let rem = c.binary(Mod, a65, d33).unwrap();
        assert_eq!(c.as_big(rem), BigUint::from((1u64 << 32) + 1));

        let ops = [
            Add, Sub, Mul, Div, Mod, Gcd, Beq, Ble, And, Or, Xor, Shl, Shr, Pow,
        ];
        for x in &vals {
            for y in &vals {
                let vx = c.intern_big(x.clone()).unwrap();
                let vy = c.intern_big(y.clone()).unwrap();
                for &op in &ops {
                    if matches!(op, Pow | Shl) && *y > BigUint::from(65u32) {
                        continue;
                    }
                    let got_v = c.binary(op, vx, vy).unwrap();
                    let mut m = compute::Machine::new(&c);
                    let mx = m.bigint(x.clone()).unwrap();
                    let my = m.bigint(y.clone()).unwrap();
                    let got_m = m.op(op, mx, my).unwrap();
                    match op {
                        Beq | Ble => {
                            let expected = if matches!(op, Beq) { x == y } else { x <= y };
                            let want_name = if expected { c.prim.yes } else { c.prim.no };
                            assert_eq!(c.node(got_v), Const(want_name, 0), "{op:?} {x} {y}");
                            assert_eq!(got_m, compute::SYM | want_name, "{op:?} {x} {y}");
                        }
                        _ => {
                            let bn = c.as_big(got_v);
                            let mn = m.large(got_m).unwrap();
                            assert_eq!(bn, mn, "general vs machine mismatch for {op:?}({x}, {y})");
                            match op {
                                Div => {
                                    if y.is_zero() {
                                        assert!(bn.is_zero());
                                    } else {
                                        let rv = c.binary(Mod, vx, vy).unwrap();
                                        let r = c.as_big(rv);
                                        assert!(r < *y);
                                        assert_eq!(&bn * y + r, *x);
                                    }
                                }
                                Mod if y.is_zero() => assert_eq!(bn, *x),
                                Gcd => {
                                    if y.is_zero() {
                                        assert_eq!(bn, *x);
                                    } else if x.is_zero() {
                                        assert_eq!(bn, *y);
                                    } else {
                                        assert!((x % &bn).is_zero() && (y % &bn).is_zero());
                                        let rev_v = c.binary(Gcd, vy, vx).unwrap();
                                        let rev = c.as_big(rev_v);
                                        assert_eq!(bn, rev);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn wide_gcd_and_division_agree_on_live_inputs_in_both_evaluators() {
        let p = bool_and_nat_program();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let mut check = |op, x: &BigUint, y: &BigUint, expected: &BigUint| {
            let vx = c.intern_big(x.clone()).unwrap();
            let vy = c.intern_big(y.clone()).unwrap();
            let result = c.binary(op, vx, vy).unwrap();
            assert_eq!(c.as_big(result), *expected, "ordinary {op:?}");
            let mut m = compute::Machine::new(&c);
            let a = m.bigint(x.clone()).unwrap();
            let b = m.bigint(y.clone()).unwrap();
            let result = m.op(op, a, b).unwrap();
            assert_eq!(m.large(result).unwrap(), *expected, "scalar {op:?}");
        };

        // Consecutive Fibonacci numbers force a long chain of unit quotients.
        // Multiplying both by the same factor gives a known, nontrivial gcd.
        let (mut a, mut b) = (BigUint::ONE, BigUint::ONE);
        while a.bit_len() < 8192 {
            (a, b) = (&a + &b, a);
        }
        let factor = BigUint::from(15u8) << 193usize;
        let x = &a * &factor;
        let y = &b * &factor;
        check(Gcd, &a, &b, &BigUint::ONE);
        check(Gcd, &x, &y, &factor);
        check(Gcd, &y, &x, &factor);
        check(Gcd, &x, &x, &x);
        check(Gcd, &x, &BigUint::ZERO, &x);
        check(Gcd, &BigUint::ZERO, &x, &x);
        check(Div, &x, &BigUint::ZERO, &BigUint::ZERO);
        check(Mod, &x, &BigUint::ZERO, &x);

        // Construct the dividend without using either division backend.
        for divisor_bits in [4095usize, 4096, 4097] {
            let d = (BigUint::ONE << (divisor_bits - 1)) + 5u8;
            let r = &d - 1u8;
            for shift in [1usize, 4095, 4096, 4097, 65536] {
                let q = BigUint::ONE << shift;
                let n = (&d << shift) + &r;
                check(Div, &n, &d, &q);
                check(Mod, &n, &d, &r);
                check(Div, &d, &n, &BigUint::ZERO);
                check(Mod, &d, &n, &d);
            }
        }
    }

    #[test]
    fn an_open_successor_does_not_force_a_symbolic_predecessor() {
        let bytes = include_bytes!("../input/fixtures/open-arithmetic.ndjson");
        let p = Program::decode(&bytes[..], bytes.len() as u64).unwrap();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let nat = c.v(Const(c.prim.nat, 0));
        let x = c.local(nat);
        let add = c.v(Const(p.names.lookup("Nat.add").unwrap(), 0));
        let n = c.v(Small(256));
        let sum = c.apps(add, &[x, n]);
        let head = c.whnf(sum).unwrap();
        let succ = c.v(Const(c.prim.succ, 0));
        assert_eq!(c.head(head), succ);
        let pred = c.slice(head)[0];
        assert_eq!(c.h.memo[pred as usize].wh, 0);
        assert!(c.steps < 512, "forced the predecessor in {} steps", c.steps);

        // The same local in a discarded field still permits arithmetic.
        let levels = c.h.levels.lists.intern(&[1, 1]);
        let mk = c.v(Const(p.names.lookup("PProd.mk").unwrap(), levels));
        let pair = c.apps(mk, &[nat, nat, n, x]);
        let first = c.v(Proj(p.names.lookup("PProd").unwrap(), 0, pair));
        let value = c.app(succ, first);
        let expected = c.v(Small(257));
        assert_eq!(c.number(value).unwrap(), Some(expected));
    }

    #[test]
    fn speculative_number_keeps_only_the_result_of_a_closed_definition() {
        let mut p = bool_and_nat_program();
        let left = p.names.lookup("Nat.add").unwrap();
        let right = p.names.lookup("Nat.pow").unwrap();
        let name = p.names.lookup("opaqueNat").unwrap();
        // Mock the two shift primitives. Compute (1 << 8192) >> 8188.
        let base = p.exprs.len() as u32;
        p.exprs.extend([
            Expr::new(CONST, left, 0),
            Expr::new(NAT, 0, 1),
            Expr::new(NAT, 0, 8192),
            Expr::new(APP, base, base + 1),
            Expr::new(APP, base + 3, base + 2),
            Expr::new(CONST, right, 0),
            Expr::new(NAT, 0, 8188),
            Expr::new(APP, base + 5, base + 4),
            Expr::new(APP, base + 7, base + 6),
        ]);
        p.uses.resize(p.exprs.len(), 0);
        p.decls[p.by_name[name as usize] as usize].kind = Kind::Def {
            rhs: base + 8,
            height: 1,
        };
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        c.prim.ops.insert(left, Shl);
        c.prim.ops.insert(right, Shr);
        c.budget = 3072;
        let term = c.v(Const(name, 0));
        let expected = c.v(Small(16));
        assert_eq!(c.number(term).unwrap(), Some(expected));
        assert_eq!(c.h.memo[term as usize].wh, expected);
        assert!(c.h.big.is_empty());
        c.budget = u64::MAX;
        assert_eq!(c.whnf(term).unwrap(), expected);
    }

    #[test]
    fn ordinary_masked_shift_does_not_materialize_the_shifted_input() {
        let p = bool_and_nat_program();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;
        let shr = p.names.lookup("Nat.add").unwrap();
        let and = p.names.lookup("Nat.pow").unwrap();
        c.prim.ops.insert(shr, Shr);
        c.prim.ops.insert(and, And);
        let shr = c.v(Const(shr, 0));
        let and = c.v(Const(and, 0));
        let x = (BigUint::ONE << 8193usize) - 1357u32;
        let mask = (BigUint::ONE << 431usize) + 91u32;
        let a = c.intern_big(x.clone()).unwrap();
        let m = c.intern_big(mask.clone()).unwrap();
        for k in [0, 1, 63, 64, 65, 7911, 8193, 9001] {
            let s = c.v(Small(k));
            let shifted = c.apps(shr, &[a, s]);
            let term = c.apps(and, &[shifted, m]);
            let got = c.reduce_nat(term).unwrap().unwrap();
            assert_eq!(c.as_big(got), (&x >> k as usize) & &mask);
            assert_eq!(c.h.memo[shifted as usize].wh, 0);
        }
    }

    #[test]
    fn reduce_nat_handles_succ_overflow_partial_apps_and_non_literals() {
        let p = bool_and_nat_program();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;

        // Nat.succ Nat.zero -> 1; Nat.succ u64::MAX -> Big(2^64).
        let succ = c.v(Const(c.prim.succ, 0));
        let zero = c.v(Const(c.prim.zero, 0));
        let one = c.app(succ, zero);
        assert_eq!(c.reduce_nat(one).unwrap(), Some(c.v(Small(1))));

        let max_u64 = c.v(Small(u64::MAX));
        let wrap = c.app(succ, max_u64);
        let next = c.reduce_nat(wrap).unwrap().unwrap();
        assert_eq!(c.as_big(next), BigUint::ONE << 64usize);

        // Partial application of Nat.add stays stuck.
        let add = c.v(Const(p.names.lookup("Nat.add").unwrap(), 0));
        let three = c.v(Small(3));
        let partial = c.app(add, three);
        assert_eq!(c.reduce_nat(partial).unwrap(), None);

        // Non-literal operand in Nat.pow stays stuck (lean-0022).
        let pow = c.v(Const(p.names.lookup("Nat.pow").unwrap(), 0));
        let sym = c.v(Const(p.names.lookup("opaqueNat").unwrap(), 0));
        let two = c.v(Small(2));
        let stuck_pow = c.apps(pow, &[sym, two]);
        assert_eq!(c.reduce_nat(stuck_pow).unwrap(), None);

        // Demanding a power through a local still checks both the allocation
        // estimate and the exponent range, just like a literal exponent.
        let nat = c.v(Const(c.prim.nat, 0));
        for exponent in [(1 << 24) + 1, u64::from(u32::MAX) + 1] {
            let value = c.v(Small(exponent));
            let local = c.v(LetDef(nat, value));
            let term = c.apps(pow, &[two, local]);
            assert!(c.compute(term).unwrap().is_none());
            let err = c.reduce_nat(term).unwrap_err();
            assert!(err.to_string().contains("Nat.pow limit"), "{err}");
        }

        // validate_nat rejects a non-inductive Nat.
        let err = c.validate_nat().unwrap_err();
        assert_eq!(err.kind(), crate::ErrorKind::Invalid);
        assert!(
            err.to_string()
                .contains("literal requires the natural numbers")
        );

        // intern_big rejects numerals above MAX_BITS (lean-0015).
        let too_big = BigUint::ONE << (arithmetic::MAX_BITS as usize);
        let err = c.intern_big(too_big).unwrap_err();
        assert_eq!(err.kind(), crate::ErrorKind::Invalid);
        assert!(err.to_string().contains("numeral size limit"));
    }

    #[test]
    fn expand_literal_handles_zero_small_big_and_utf8_strings() {
        let mut p = bool_and_nat_program();
        p.strings.push("".into());
        p.strings.push("π🌱".into());
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.limit = p.decls.len() as u32;

        // 0 -> Nat.zero; 5 -> Nat.succ 4; 2^64 -> Nat.succ u64::MAX.
        let z = c.v(Small(0));
        let want_z = c.v(Const(c.prim.zero, 0));
        assert_eq!(c.expand_literal(z).unwrap(), want_z);
        let five = c.v(Small(5));
        let succ = c.v(Const(c.prim.succ, 0));
        let four = c.v(Small(4));
        let want_five = c.app(succ, four);
        assert_eq!(c.expand_literal(five).unwrap(), want_five);
        let two64 = c.intern_big(BigUint::ONE << 64usize).unwrap();
        let max_u64 = c.v(Small(u64::MAX));
        let want_two64 = c.app(succ, max_u64);
        assert_eq!(c.expand_literal(two64).unwrap(), want_two64);

        // Empty and multi-byte UTF-8 string expansion into String.ofList [Char.ofNat ...].
        let s_empty = c.v(Str(0));
        let expanded_empty = c.expand_literal(s_empty).unwrap();
        let of_list = c.v(Const(p.names.lookup("String.ofList").unwrap(), 0));
        assert_eq!(c.head(expanded_empty), of_list);

        let s_utf8 = c.v(Str(1));
        let expanded_utf8 = c.expand_literal(s_utf8).unwrap();
        assert_eq!(c.head(expanded_utf8), of_list);
        assert_ne!(expanded_empty, expanded_utf8);
        // Inspect the two Unicode scalar values: 'π' = 960, '🌱' = 127793.
        let list = c.slice(expanded_utf8)[0];
        let cons = p.names.lookup("List.cons").unwrap();
        assert!(matches!(c.node(c.head(list)), Const(k, _) if k == cons));
        let first_char = c.slice(list)[1];
        let first_val = c.slice(first_char)[0];
        let want_pi = c.v(Small('π' as u64));
        assert_eq!(first_val, want_pi);
        let tail = c.slice(list)[2];
        let second_char = c.slice(tail)[1];
        let second_val = c.slice(second_char)[0];
        let want_seedling = c.v(Small('🌱' as u64));
        assert_eq!(second_val, want_seedling);
    }

    #[test]
    fn masked_shift_rebuilds_without_an_intermediate_shift() {
        let p = bool_and_nat_program();
        let ns = compute::Naturals::default();
        let mut c = Check::for_test(&p, &ns);
        c.h.big.fixed.pool = Some(bigint::Pool::new(1));
        let n = (BigUint::ONE << 200000usize) + (BigUint::ONE << 1025usize);
        let mask = (BigUint::ONE << 190000usize) - 1u32;
        let a = c.intern_big(n.clone()).unwrap();
        let m = c.intern_big(mask.clone()).unwrap();
        let y = c.big_op(Calculation::MaskedShift(12000), a, m).unwrap();
        assert_eq!(c.as_big(y), (n >> 12000usize) & mask);
    }
}
