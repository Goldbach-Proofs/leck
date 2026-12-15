//! Compact representations for powers of two, ranges of one bits and
//! bounded complements. They are exact naturals. In particular an
//! inverted value is *not* assumed to be nonzero or wider than a word.
use super::digits::band;
use super::*;

// For n=qk+r and k>=2, both 2^n and 2^n-1 have quotient
// 2^r (the sum of the first q powers of 2^k) on division by 2^k-1.
fn repeated_bit(n: u32, k: u32) -> Vec<dashu_int::Word> {
    use dashu_int::Word;
    debug_assert!(k >= 2);
    let w = Word::BITS;
    if n < k {
        return Vec::new();
    }
    let top = n - k;
    let mut ws = vec![0 as Word; (top / w) as usize + 1];
    for j in ((n % k)..=top).step_by(k as usize) {
        ws[(j / w) as usize] |= (1 as Word) << (j % w);
    }
    ws
}

fn mask(n: u32) -> BigUint {
    (BigUint::ONE << (n as usize)) - 1u32
}

impl Machine<'_> {
    // The pinned Nat.log2 counts divisions by two until n < 2.
    // A right shift discards that many low bits, including at zero.
    pub(super) fn log2(&self, t: T) -> Option<u64> {
        if let Some(n) = self.small(t) {
            return Some(u64::from(n.checked_ilog2().unwrap_or(0)));
        }
        if let Some((x, shift)) = self.wide_ref(t) {
            return Some((x.bit_len() as u64).saturating_sub(u64::from(shift) + 1));
        }
        if t & KIND != 0 {
            return None;
        }
        match self.cells[t as usize] {
            Cell::Power(n) => Some(u64::from(n)),
            Cell::Ones(n) => Some(u64::from(n.saturating_sub(1))),
            // A bounded complement can have any number of leading zeros.
            _ => Some(self.materialize_bits(t)?.bit_len().saturating_sub(1) as u64),
        }
    }

    pub(super) fn materialize_bits(&self, t: T) -> Option<BigUint> {
        if t & KIND != 0 {
            return None;
        }
        let (base, shift) = match self.cells[t as usize] {
            Cell::Shifted(k, s) => (k, s),
            _ => (t, 0),
        };
        let x = match self.cells[base as usize] {
            Cell::Power(n) => BigUint::ONE << (n as usize),
            Cell::Ones(n) => mask(n),
            Cell::Inverted(x, n) => mask(n) ^ self.wide_ref(x)?.0.number().as_ref(),
            _ => return None,
        };
        Some(x >> (shift as usize))
    }

    // Above the compact threshold 2^k has its own cell. For an ordinary
    // divisor check every limb, not just the leading word.
    fn power_exponent(&self, t: T) -> Option<u32> {
        if let Some(n) = self.small(t) {
            return n.is_power_of_two().then(|| n.trailing_zeros());
        }
        if t & KIND != 0 {
            return None;
        }
        if let Cell::Power(k) = self.cells[t as usize] {
            return Some(k);
        }
        let (v, 0) = self.wide_ref(t)? else {
            return None;
        };
        let (&hi, rest) = v.as_words().split_last()?;
        if !hi.is_power_of_two() || rest.iter().any(|&x| x != 0) {
            return None;
        }
        (v.bit_len() - 1).try_into().ok()
    }

    // x % 2^k and x & (2^k - 1) read the same window. Avoid materializing
    // a shifted dividend or a mask as large as the original number.
    fn low_bits(&mut self, operand: T, width: u32) -> Option<T> {
        if let Some((x, start)) = self.wide_ref(operand) {
            if width < 64 {
                return Some(self.num(Self::word(x, start) & ((1u64 << width) - 1)));
            }
            // Preserve the canonical result of remainder. Returning a shifted
            // view for a no-op truncation would hide it from branch sharing.
            if x.bit_len() <= width as usize
                && !matches!(self.cells[operand as usize], Cell::Shifted(..))
            {
                return Some(operand);
            }
            return self.digits(digits::window::<false>(x.as_words(), start, width as usize));
        }
        // A bounded complement can have either leading zeroes or a run of
        // ones beyond the explicit digits. Complement just the requested
        // bits and never extend past the original mask.
        let (base, start) = match self.cells[operand as usize] {
            Cell::Shifted(k, s) => (k, s),
            _ => (operand, 0),
        };
        let Cell::Inverted(t, n) = self.cells[base as usize] else {
            return None;
        };
        let width = width.min(n.checked_sub(start)?);
        let (x, 0) = self.wide_ref(t)? else {
            return None;
        };
        self.digits(digits::window::<true>(x.as_words(), start, width as usize))
    }

    pub(super) fn bit_op(&mut self, op: Op, a: T, b: T) -> Option<T> {
        if matches!(op, Op::Mod) && a & KIND == 0 {
            let k = self.power_exponent(b)?;
            return self.low_bits(a, k);
        }
        if matches!(op, Op::Div)
            && a & KIND == 0
            && b & KIND == 0
            && let Cell::Ones(k) = self.cells[b as usize]
            && k >= 4096
            && let Cell::Power(n) | Cell::Ones(n) = self.cells[a as usize]
        {
            return self.digits(repeated_bit(n, k));
        }
        if matches!(op, Op::Shl) && a == NUM | 1 {
            let n = self.small(b)?;
            if n >= 4096 {
                let k = arithmetic::shift_count(1, n)?;
                return Some(self.alloc(Cell::Power(k)));
            }
        }
        if matches!(op, Op::And) && a & KIND == 0 && b & KIND == 0 {
            let pair = match (self.cells[a as usize], self.cells[b as usize]) {
                (_, Cell::Ones(n)) => Some((a, n)),
                (Cell::Ones(n), _) => Some((b, n)),
                _ => None,
            };
            if let Some((operand, width)) = pair {
                return self.low_bits(operand, width);
            }
        }
        if a & KIND != 0 {
            return None;
        }
        match (op, self.cells[a as usize]) {
            (Op::Sub, Cell::Power(n)) if b == NUM | 1 => Some(self.alloc(Cell::Ones(n))),
            (Op::Xor, Cell::Ones(n)) => {
                let (x, s) = self.wide_ref(b)?;
                if s != 0 || x.bit_len() > n as usize {
                    return None;
                }
                Some(self.alloc(Cell::Inverted(b, n)))
            }
            (Op::Shr, Cell::Inverted(_, n)) => {
                let s = self.small(b)?;
                if s >= u64::from(n) {
                    return Some(NUM);
                }
                Some(self.alloc(Cell::Shifted(a, s as u32)))
            }
            (Op::And, Cell::Big(_)) if b & KIND == 0 => {
                let (k, shift) = match self.cells[b as usize] {
                    Cell::Shifted(k, s) => (k, s),
                    _ => (b, 0),
                };
                let Cell::Inverted(y, n) = self.cells[k as usize] else {
                    return None;
                };
                let x = self.wide_ref(a)?.0;
                let y = self.wide_ref(y)?.0;
                if x.bit_len() > (n - shift) as usize {
                    return None;
                }
                self.digits(band::<true>(x.as_words(), y.as_words(), shift))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn repeated_bit_quotient() {
        for k in [
            2u32, 3, 14, 58, 63, 64, 65, 77, 99, 127, 257, 4096, 4097, 65536,
        ] {
            for n in [
                0,
                1,
                k - 1,
                k,
                k + 1,
                k * 2 - 1,
                k * 2,
                k * 2 + 3,
                k * 3 - 1,
                k * 4 + 1,
            ] {
                let got = BigUint::from_words(&repeated_bit(n, k));
                assert_eq!(got, mask(n) / mask(k));
                assert_eq!(got, (BigUint::ONE << (n as usize)) / mask(k));
            }
        }
    }
    #[test]
    fn remainder_reads_only_the_selected_bits() {
        let p = Program::default();
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);
        let x = (BigUint::ONE << 4099usize) | mask(137);
        let wide = m.bigint(x.clone()).unwrap();
        let complement = m.alloc(Cell::Inverted(wide, 8193));
        for (a, exact) in [(wide, x.clone()), (complement, mask(8193) ^ x)] {
            for s in [0, 1, 63, 64, 65, 4000, 4200, 8192] {
                if s != 0 && a == wide && s + 64 >= 4100 {
                    continue;
                }
                let v = if s == 0 {
                    a
                } else {
                    m.alloc(Cell::Shifted(a, s))
                };
                let value = &exact >> s as usize;
                for k in [
                    0, 1, 31, 32, 63, 64, 65, 127, 128, 129, 1024, 4095, 4096, 8192,
                ] {
                    let y = BigUint::ONE << k as usize;
                    let b = if k >= 4096 {
                        m.alloc(Cell::Power(k))
                    } else {
                        m.bigint(y.clone()).unwrap()
                    };
                    let r = m.bit_op(Op::Mod, v, b).unwrap();
                    assert_eq!(m.large(r).unwrap(), &value % &y, "s={s} k={k}");
                }
            }
        }
        // A power in the high limb does not suffice. Non-power and zero
        // divisors must still use the ordinary natural-number rules.
        for y in [BigUint::ZERO, (BigUint::ONE << 2048usize) + 1u32, mask(129)] {
            let b = m.bigint(y.clone()).unwrap();
            assert!(m.bit_op(Op::Mod, complement, b).is_none());
            let got = m.op(Op::Mod, complement, b).unwrap();
            let a = m.large(complement).unwrap();
            let expected = if y == BigUint::ZERO { a } else { a % y };
            assert_eq!(m.large(got).unwrap(), expected);
        }
    }

    #[test]
    fn shifted_complement() {
        for i in [1, 31, 32, 63, 64, 65, 128, 147, 202] {
            let x = mask(i);
            for j in [1, 63, 64, 65, 134, 300] {
                let y = mask(j) * 33u8 + 5u32;
                for n in [0u32, 1, 31, 32, 63, 64, 65, 97, 128, 2048] {
                    let want = &x ^ (&x & (&y >> (n as usize)));
                    assert_eq!(
                        BigUint::from_words(&band::<true>(x.as_words(), y.as_words(), n)),
                        want
                    )
                }
            }
        }
    }

    #[test]
    fn compact_bit_ops_and_gc_match_exact_naturals() {
        let p = Program::default();
        let naturals = Naturals::default();
        let c = Check::for_test(&p, &naturals);
        let mut m = Machine::new(&c);

        // 1 << 4096 -> Cell::Power(4096)
        let pow = m.bit_op(Op::Shl, NUM | 1, NUM | 4096).unwrap();
        assert!(matches!(m.cells[pow as usize], Cell::Power(4096)));
        assert_eq!(m.log2(pow), Some(4096));
        assert_eq!(m.materialize_bits(pow).unwrap(), BigUint::ONE << 4096usize);

        // (1 << 4096) - 1 -> Cell::Ones(4096)
        let ones = m.bit_op(Op::Sub, pow, NUM | 1).unwrap();
        assert!(matches!(m.cells[ones as usize], Cell::Ones(4096)));
        assert_eq!(m.log2(ones), Some(4095));
        assert_eq!(m.materialize_bits(ones).unwrap(), mask(4096));

        // Mask XOR wide -> Cell::Inverted(y, 4096)
        let y_val = (BigUint::ONE << 3000usize) + (BigUint::ONE << 127usize) + 0xdead_beefu64;
        let y_cell = m.bigint(y_val.clone()).unwrap();
        let part = m.alloc(Cell::Shifted(y_cell, 31));
        assert_eq!(m.log2(part), Some(y_val.bit_len() as u64 - 32));
        let inv = m.bit_op(Op::Xor, ones, y_cell).unwrap();
        assert!(matches!(m.cells[inv as usize], Cell::Inverted(_, 4096)));
        assert_eq!(m.materialize_bits(inv).unwrap(), mask(4096) ^ &y_val);

        // Overflowing y (> 4096 bits) declines Cell::Inverted.
        let y_too_wide = m.bigint(BigUint::ONE << 4096usize).unwrap();
        assert_eq!(m.bit_op(Op::Xor, ones, y_too_wide), None);

        // Shifting Inverted by s >= n returns 0 (NUM).
        assert_eq!(m.bit_op(Op::Shr, inv, NUM | 4096), Some(NUM));
        assert_eq!(m.bit_op(Op::Shr, inv, NUM | 5000), Some(NUM));

        // Shifting Inverted by s < n produces Cell::Shifted(inv, s).
        let s = 131u32;
        let shifted = m.bit_op(Op::Shr, inv, NUM | s).unwrap();
        assert!(matches!(m.cells[shifted as usize], Cell::Shifted(_, 131)));
        let want_shifted = (mask(4096) ^ &y_val) >> (s as usize);
        assert_eq!(m.materialize_bits(shifted).unwrap(), want_shifted);
        assert_eq!(m.log2(shifted), Some(want_shifted.bit_len() as u64 - 1));

        // AND with x fitting within (n - s) bits uses fast path; wider x returns None and falls back.
        let x_fit = mask(4096 - s);
        let x_fit_cell = m.bigint(x_fit.clone()).unwrap();
        let fast = m.bit_op(Op::And, x_fit_cell, shifted).unwrap();
        assert_eq!(m.large(fast).unwrap(), &x_fit & &want_shifted);

        // Unshifted AND with Inverted.
        let x_small = (BigUint::ONE << 4095usize) + 99u32;
        let x_small_cell = m.bigint(x_small.clone()).unwrap();
        let fast0 = m.bit_op(Op::And, x_small_cell, inv).unwrap();
        assert_eq!(m.large(fast0).unwrap(), &x_small & (mask(4096) ^ &y_val));

        // x wider than (n - s) declines bit_op, so op_big falls back to materialize_bits.
        let x_over = BigUint::ONE << ((4096 - s) as usize);
        let x_over_cell = m.bigint(x_over.clone()).unwrap();
        assert_eq!(m.bit_op(Op::And, x_over_cell, shifted), None);
        let fallback = m.op(Op::And, x_over_cell, shifted).unwrap();
        assert_eq!(m.large(fallback).unwrap(), &x_over & &want_shifted);

        // Inverted value equal to zero (mask ^ mask == 0) materializes to zero.
        let full_cell = m.bigint(mask(4096)).unwrap();
        let zero_inv = m.bit_op(Op::Xor, ones, full_cell).unwrap();
        assert_eq!(m.log2(zero_inv), Some(0));
        assert_eq!(m.materialize_bits(zero_inv).unwrap(), BigUint::ZERO);

        // Trigger GC with a live shifted inverted cell and verify exact value survives movement.
        let mut control = Atom(shifted);
        m.collect(&mut control).unwrap();
        let Atom(moved) = control else { unreachable!() };
        assert_eq!(m.materialize_bits(moved).unwrap(), want_shifted);
    }
}
