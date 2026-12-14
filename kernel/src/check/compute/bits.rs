//! Compact representations for powers of two, ranges of one bits and
//! bounded complements. They are exact naturals. In particular an
//! inverted value is *not* assumed to be nonzero or wider than a word.
use super::digits::band;
use super::*;

fn mask(n: u32) -> BigUint {
    (BigUint::ONE << (n as usize)) - 1u32
}

impl Machine<'_> {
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

    pub(super) fn bit_op(&mut self, op: Op, a: T, b: T) -> Option<T> {
        if matches!(op, Op::Shl) && a == NUM | 1 {
            let n = self.small(b)?;
            if n >= 4096 {
                let k = arithmetic::shift_count(1, n)?;
                return Some(self.alloc(Cell::Power(k)));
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
}
