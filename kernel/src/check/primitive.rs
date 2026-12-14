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

#[derive(Clone)]
pub(super) struct Primitives {
    pub(super) nat: Name,
    pub(super) ite: Name,
    pub(super) dite: Name,
    pub(super) length: Name,
    pub(super) get: Name,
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
        let [ite, dite, length, lookup, last, get] = crate::prelude::library_operations(p);
        Self {
            list_nil: n("List.nil"),
            list_cons: n("List.cons"),
            fin_mk: n("Fin.mk"),
            ite,
            dite,
            length,
            get,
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
        if (n.bit_len() as u64) > arithmetic::MAX_BITS {
            invalid!("numeral size limit");
        }
        if let Some(k) = n.to_u64() {
            return Ok(self.v(Small(k)));
        }
        let idx = self.h.big.len() as u32;
        self.h.big_bytes += n.bit_len().div_ceil(8);
        self.h.big.push(n);
        Ok(self.v(Big(idx)))
    }
    fn number(&mut self, x: V) -> R<Option<V>> {
        let n = if self.budget == u64::MAX
            && self.top(x) == 0
            && self.h.memo[x as usize].wh == 0
            && let Const(k, _) = self.node(x)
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
    fn as_big(&self, n: V) -> BigUint {
        match self.node(n) {
            Small(x) => x.into(),
            Big(i) => self.big(i).clone(),
            _ => unreachable!(),
        }
    }
    pub(super) fn boolean(&mut self, b: bool) -> R<V> {
        let n = if b { self.prim.yes } else { self.prim.no };
        let d = self.decl(n)?;
        require!(matches!(d.kind, Kind::Ctor(_)), "expected Bool constructor");
        Ok(self.v(Const(n, 0)))
    }
    fn big_op(&mut self, op: Op, a: V, b: V) -> R<V> {
        let x = self.as_big(a);
        let y = self.as_big(b);
        let n = match op {
            Add => x + y,
            Sub => {
                if x > y {
                    x - y
                } else {
                    BigUint::zero()
                }
            }
            Mul => arithmetic::multiply(&x, &y),
            Div => {
                if y.is_zero() {
                    BigUint::zero()
                } else {
                    x / y
                }
            }
            Mod => {
                if y.is_zero() {
                    x
                } else {
                    x % y
                }
            }
            Pow => {
                // The count must fit even when the base is 0 or 1.
                let exp = y
                    .to_u32()
                    .and_then(|k| arithmetic::power_count(x.bit_len(), k))
                    .ok_or_else(|| Error::invalid("Nat.pow limit"))?;
                if x.is_zero() {
                    BigUint::from(u8::from(exp == 0))
                } else if x.bit_len() == 1 {
                    x
                } else {
                    arithmetic::power(&x, exp)
                }
            }
            Gcd => {
                let (mut x, mut y) = (x, y);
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
            Shl if x.is_zero() => x,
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
            Beq => return self.boolean(x == y),
            Ble => return self.boolean(x <= y),
        };
        self.intern_big(n)
    }
    pub(super) fn binary(&mut self, op: Op, a: V, b: V) -> R<V> {
        let (Small(x), Small(y)) = (self.node(a), self.node(b)) else {
            return self.big_op(op, a, b);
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
            self.big_op(op, a, b)
        }
    }
    pub(super) fn numeric(&self, v: V) -> bool {
        let App(f, _, n) = self.node(v) else {
            return false;
        };
        matches!(self.node(f),Const(k,0) if (n==1&&k==self.prim.succ)||(n==2&&self.prim.ops.contains_key(&k)))
    }
    pub(super) fn reduce_nat(&mut self, v: V) -> R<Option<V>> {
        let App(f, _, len) = self.node(v) else {
            return Ok(None);
        };
        match (self.node(f), len) {
            (Const(n, 0), 1) if n == self.prim.succ => {
                let b = self.slice(v)[0];
                let Some(y) = self.number(b)? else {
                    return Ok(None);
                };
                if let Small(k) = self.node(y)
                    && k != u64::MAX
                {
                    return Ok(Some(self.v(Small(k + 1))));
                }
                Ok(Some(self.intern_big(self.as_big(y) + 1u32)?))
            }
            (Const(n, 0), 2) => {
                let a = self.slice(v)[0];
                let b = self.slice(v)[1];
                let Some(&op) = self.prim.ops.get(&n) else {
                    return Ok(None);
                };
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
            Big(i) => self.intern_big(self.big(i) - 1u32)?,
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
