//! Exact arithmetic shared by ordinary conversion and the scalar machine.
//! Small operands stay in Dashu, even in builds with the optional accelerator.
use super::BigUint;
#[cfg(feature = "malachite")]
use dashu_base::{BitTest, PowerOfTwo};
#[cfg(feature = "malachite")]
use malachite_base::num::arithmetic::traits::{Pow, Square};

// The fast evaluator can decline an observation and return control to
// ordinary conversion. Enforce each path's result limit *before* allocating.
pub(super) const VM_BITS: u64 = 1 << 31;
pub(super) const MAX_BITS: u64 = 1 << 33;

pub(super) fn shift_count(bits: usize, count: u64, limit: u64) -> Option<u32> {
    if bits == 0 {
        return Some(0);
    }
    let result = (bits as u64).checked_add(count)?;
    if result > limit || result > usize::MAX as u64 {
        return None;
    }
    u32::try_from(count).ok()
}

#[cfg(feature = "malachite")]
mod large {
    use super::BigUint;
    use dashu_int::Word;
    use malachite_base::num::conversion::traits::VecFromOtherTypeSlice;
    use malachite_nz::{natural::Natural, platform::Limb};

    pub(super) const THRESHOLD: usize = 4096;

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
    fn shifts_bound_the_result_before_allocating() {
        for limit in [VM_BITS, MAX_BITS] {
            assert_eq!(shift_count(0, u64::MAX, limit), Some(0));
            assert_eq!(shift_count(1, u64::MAX, limit), None);
            assert_eq!(shift_count(4096, limit, limit), None);
        }
        assert_eq!(
            shift_count(4096, VM_BITS - 4096, VM_BITS),
            Some((VM_BITS - 4096) as u32)
        );
        assert_eq!(shift_count(4096, VM_BITS - 4095, VM_BITS), None);
        assert_eq!(shift_count(1, 1 << 32, MAX_BITS), None);
        // Lean uses a 32-bit count for a nonzero left operand.
        assert_eq!(shift_count(32, 64, MAX_BITS), Some(64));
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
                    equal((&x).gcd(&y) == large::compact(a.gcd(b)), "gcd");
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
