//! Exact arithmetic shared by ordinary conversion and the scalar machine.
//! Small operands stay in Dashu, even in builds with the optional accelerator.
use super::BigUint;
#[cfg(feature = "malachite")]
use dashu_base::{BitTest, PowerOfTwo};
#[cfg(feature = "malachite")]
use malachite_base::num::arithmetic::traits::{Pow, Square};

// Match Lean 4.36's default LEAN_NAT_MAX_SIZE on the pinned 64-bit
// toolchain. Both the scalar evaluator and regular conversion use these
// bounds. Lean counts 64-bit limbs, with at least one for a scalar.
const MAX_BYTES: u64 = 128 << 20;
pub(super) const MAX_BITS: u64 = 8 * MAX_BYTES;

fn size_bytes(bits: usize) -> u64 {
    (bits as u64).div_ceil(64).max(1) * 8
}

pub(super) fn shift_count(bits: usize, count: u64) -> Option<u32> {
    if bits == 0 {
        return Some(0);
    }
    let k = u32::try_from(count).ok()?;
    (size_bytes(bits) + count / 8 < MAX_BYTES).then_some(k)
}

pub(super) fn power_count(bits: usize, count: u32) -> Option<u32> {
    (bits <= 1 || count == 0 || size_bytes(bits) <= MAX_BYTES / u64::from(count)).then_some(count)
}

// If m divides B - 1 (B is the limb radix), a zero input word
// leaves the remainder r unchanged and emits r * ((B - 1) / m).
// Batch the zero suffix of long division of a shifted scalar.
pub(super) fn shifted_quotient(ws: &[dashu_int::Word], m: u64) -> Option<Vec<dashu_int::Word>> {
    use dashu_int::{DoubleWord, Word};
    let m = Word::try_from(m).ok()?;
    if ws.len() < 32 || m <= 1 || !Word::MAX.is_multiple_of(m) {
        return None;
    }
    let (zeros, top) = ws.split_at(ws.len() - 2);
    if zeros.iter().any(|&w| w != 0) {
        return None;
    }
    let n = (DoubleWord::from(top[1]) << Word::BITS) | DoubleWord::from(top[0]);
    let q = n / DoubleWord::from(m);
    let r = (n % DoubleWord::from(m)) as Word;
    let mut out = Vec::with_capacity(ws.len());
    out.resize(zeros.len(), r * (Word::MAX / m));
    out.push(q as Word);
    out.push((q >> Word::BITS) as Word);
    Some(out)
}

// Write B = 2^Word::BITS and d = B - 1. Modulo d we may sum
// all the limbs. Modulo d² the binomial expansion gives
// B^i = 1 + i*d. Reduce the two sums before recombining them.
pub(super) fn folded_rem(ws: &[dashu_int::Word], m: u128) -> Option<u128> {
    let d = u128::from(dashu_int::Word::MAX);
    if ws.len() < 32 || m <= 1 {
        return None;
    }
    if d.is_multiple_of(m) {
        return Some(ws.iter().map(|&w| u128::from(w)).sum::<u128>() % m);
    }
    // At most 2^32 limbs of at most 64 bits. The weighted sum
    // fits in 128 bits even when every limb is maximal.
    if ws.len() > u32::MAX as usize || !(d * d).is_multiple_of(m) {
        return None;
    }
    let (mut sum, mut weighted) = (0u128, 0u128);
    for (i, &word) in ws.iter().enumerate() {
        let w = u128::from(word);
        sum += w;
        weighted += w * (i as u128);
    }
    Some((sum % d + ((sum / d + weighted) % d) * d) % m)
}

#[cfg(feature = "malachite")]
mod large {
    use super::BigUint;
    use dashu_base::BitTest;
    use dashu_int::Word;
    use malachite_base::num::conversion::traits::VecFromOtherTypeSlice;
    use malachite_nz::{natural::Natural, platform::Limb};

    pub(super) const THRESHOLD: usize = 4096;

    // A wide dividend alone is a poor predictor of division cost. Keep
    // single-word divisors and short quotients on the original limbs.
    pub(super) fn division(x: &BigUint, y: &BigUint) -> Option<(Natural, Natural)> {
        let bits = y.bit_len();
        (bits >= THRESHOLD && x.bit_len().saturating_sub(bits) >= THRESHOLD)
            .then(|| (expand(x), expand(y)))
    }

    // Both number formats use least-significant words first. Avoid assuming
    // the two crates picked the same word width on this target.
    pub(super) fn expand(n: &BigUint) -> Natural {
        Natural::from_owned_limbs_asc(Limb::vec_from_other_type_slice(n.as_words()))
    }
    pub(super) fn compact(n: Natural) -> BigUint {
        let limbs = n.into_limbs_asc();
        // When the widths agree, borrow the buffer directly. The type test
        // folds to a constant and needs no pointer casts.
        if let Some(words) = (&limbs as &dyn std::any::Any).downcast_ref::<Vec<Word>>() {
            BigUint::from_words(words)
        } else {
            BigUint::from_words(&Word::vec_from_other_type_slice(&limbs))
        }
    }
}

pub(super) fn multiply(x: &BigUint, y: &BigUint) -> BigUint {
    #[cfg(feature = "malachite")]
    if x.bit_len().min(y.bit_len()) >= large::THRESHOLD {
        let n = large::expand(x);
        return large::compact(if x == y {
            n.square()
        } else {
            n * large::expand(y)
        });
    }
    if x == y { x.sqr() } else { x * y }
}

pub(super) fn quotient(x: &BigUint, y: &BigUint) -> BigUint {
    if *y == BigUint::ZERO {
        return BigUint::ZERO;
    }
    #[cfg(feature = "malachite")]
    if let Some((a, b)) = large::division(x, y) {
        return large::compact(a / b);
    }
    x / y
}

pub(super) fn remainder(x: &BigUint, y: &BigUint) -> BigUint {
    if *y == BigUint::ZERO {
        return x.clone();
    }
    #[cfg(feature = "malachite")]
    if let Some((a, b)) = large::division(x, y) {
        return large::compact(a % b);
    }
    x % y
}

pub(super) fn gcd(x: &BigUint, y: &BigUint) -> BigUint {
    use dashu_base::Gcd;
    if *y == BigUint::ZERO {
        return x.clone();
    }
    if *x == BigUint::ZERO {
        return y.clone();
    }
    // Both backends can batch Euclidean steps instead of repeatedly
    // allocating a full-width remainder for each small quotient.
    #[cfg(feature = "malachite")]
    if x.bit_len().min(y.bit_len()) >= large::THRESHOLD {
        use malachite_base::num::arithmetic::traits::Gcd;
        return large::compact(large::expand(x).gcd(large::expand(y)));
    }
    x.gcd(y)
}

pub(super) fn power(x: &BigUint, k: u32) -> BigUint {
    if k == 2 {
        return multiply(x, x);
    }
    #[cfg(feature = "malachite")]
    if k > 2 && x.bit_len().saturating_mul(k as usize) >= large::THRESHOLD && !x.is_power_of_two() {
        return large::compact(large::expand(x).pow(u64::from(k)));
    }
    x.pow(k as usize)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn limb_folding_and_shifted_quotients_match_long_division() {
        use dashu_int::Word;
        let d = u128::from(Word::MAX);
        for count in [32, 33, 63, 64, 513, 4097] {
            let mut words = vec![0 as Word; count];
            for m in [3, 5, 255, 65535, d, d * d, d * d / 3] {
                for (lo, hi) in [(0, 1), (17, 2), (Word::MAX, Word::MAX), (1, 0)] {
                    words[count - 2..].copy_from_slice(&[lo, hi]);
                    let x = BigUint::from_words(&words);
                    let y = BigUint::from(m);
                    if m <= d {
                        let q = shifted_quotient(&words, m as u64).unwrap();
                        assert_eq!(BigUint::from_words(&q), &x / &y);
                    }
                    assert_eq!(BigUint::from(folded_rem(&words, m).unwrap()), &x % &y);
                }
            }
            for (i, w) in words.iter_mut().enumerate() {
                *w = Word::MAX.wrapping_sub((i as Word).wrapping_mul(0xb0a5));
            }
            assert!(shifted_quotient(&words, 3).is_none());
            for m in [d, d * d, d * d / 3] {
                assert_eq!(
                    BigUint::from(folded_rem(&words, m).unwrap()),
                    BigUint::from_words(&words) % BigUint::from(m)
                );
            }
        }
        for m in [0u64, 1, 2, 4, 100] {
            assert!(shifted_quotient(&[0; 64], m).is_none());
            assert!(folded_rem(&[0; 64], u128::from(m)).is_none());
        }
    }

    #[test]
    fn shifts_bound_the_result_before_allocating() {
        assert_eq!(shift_count(0, u64::MAX), Some(0));
        assert_eq!(shift_count(1, u64::MAX), None);
        assert_eq!(shift_count(1, 1 << 32), None);
        assert_eq!(shift_count(1, 256 << 23), None);
        assert_eq!(
            shift_count(4096, MAX_BITS - 4096 - 1),
            Some((MAX_BITS - 4097) as u32)
        );
        assert_eq!(shift_count(4096, MAX_BITS - 4096), None);
        assert_eq!(shift_count(32, 64), Some(64));
        assert_eq!(power_count(1, u32::MAX), Some(u32::MAX));
        assert_eq!(power_count(2, 1 << 24), Some(1 << 24));
        assert_eq!(power_count(2, (1 << 24) + 1), None);
        assert_eq!(power_count(65, (1 << 23) + 1), None);
    }

    #[cfg(feature = "malachite")]
    #[test]
    fn differential_arithmetic() {
        // Exercise both libraries directly, including the NTT crossover
        // in Dashu. A fixed seed makes every CI failure reproducible.
        super::super::on_worker_stack(|| {
            use dashu_base::{DivRem, Gcd};
            use malachite_base::num::arithmetic::traits::{DivMod, Gcd as MalGcd};

            let mut seed = 0x6a09_e667_f3bc_c909u64;
            let mut operand = |bits: usize, sparse: bool| {
                let mut bytes = vec![0u8; bits.div_ceil(8)];
                let top = bytes.len() - 1;
                for (i, byte) in bytes.iter_mut().enumerate() {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    if !sparse || i < 16 || i == top / 2 {
                        *byte = seed as u8;
                    }
                }
                let msb = 1u8 << ((bits - 1) % 8);
                bytes[top] = (bytes[top] & (msb - 1)) | msb;
                BigUint::from_le_bytes(&bytes)
            };
            for bits in [127, 4095, 4096, 4097, 65537, 255936, 256000, 256001, 524287] {
                for sparse in [false, true] {
                    let x = operand(bits, sparse);
                    let y = operand(bits - 1, sparse);
                    let a = large::expand(&x);
                    let b = large::expand(&y);
                    let product = &x * &y;
                    let equal =
                        |ok: bool, op: &str| assert!(ok, "{op} at {bits} bits, sparse={sparse}");
                    equal(large::compact(a.clone()) == x, "conversion");
                    equal(product == large::compact(&a * &b), "product");
                    equal(x.sqr() == large::compact((&a).square()), "square");
                    equal(x.pow(3) == large::compact((&a).pow(3)), "cube");

                    let dividend = &product + &x;
                    let (q, r) = (&dividend).div_rem(&y);
                    let (mq, mr) = large::expand(&dividend).div_mod(&b);
                    equal(
                        q == large::compact(mq) && r == large::compact(mr),
                        "div_rem",
                    );
                    equal(r < y && &q * &y + &r == dividend, "Euclidean division");
                    equal(quotient(&dividend, &y) == q, "quotient dispatch");
                    equal(remainder(&dividend, &y) == r, "remainder dispatch");
                    let expected = (&x).gcd(&y);
                    equal(expected == large::compact(a.gcd(b)), "gcd");
                    equal(gcd(&x, &y) == expected, "gcd dispatch");
                }
            }
        });
    }

    #[test]
    fn dense_products_across_fft_boundaries() {
        // Malachite 0.14 switches algorithms near 389 and 1000 64-bit limbs.
        // Force long carries and derive each result using only shifts and subtraction.
        super::super::on_worker_stack(|| {
            for limbs in [388usize, 389, 390, 999, 1000, 1001] {
                let bits = limbs * 64;
                let x = (BigUint::ONE << bits) - 1u32;
                for k in [bits - 1, bits, bits + 1] {
                    let y = (BigUint::ONE << k) - 1u32;
                    let expected = (&x << k) - &x;
                    assert!(multiply(&x, &y) == expected, "{bits} by {k} bits");
                }
            }
        });
    }

    #[test]
    fn same_results_across_digit_boundaries() {
        super::super::on_worker_stack(|| {
            for bits in [
                31, 63, 64, 65, 127, 128, 129, 4095, 4096, 4097, 30723, 90003,
            ] {
                let a = (BigUint::ONE << bits) + 13u32;
                let b = (BigUint::ONE << (bits + 35)) + 9u32;
                assert_eq!(multiply(&a, &b), &a * &b);
                assert_eq!(multiply(&b, &a), &a * &b);
                assert_eq!(multiply(&a, &a), &a * &a);
                for k in [0, 1, 2, 3, 5] {
                    assert_eq!(power(&a, k), a.pow(k as usize));
                }
            }
        });
    }
}
