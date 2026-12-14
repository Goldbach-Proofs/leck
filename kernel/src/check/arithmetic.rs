//! Exact arithmetic shared by ordinary conversion and the scalar machine.
//! Small operands stay in Dashu, even in builds with the optional accelerator.
use super::BigUint;
#[cfg(feature = "malachite")]
use dashu_base::{BitTest, PowerOfTwo};
#[cfg(feature = "malachite")]
use malachite_base::num::arithmetic::traits::{Pow, Square};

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
