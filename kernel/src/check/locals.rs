//! A conservative set of free local identifiers, including identifiers in
//! types and captured environments. The empty set is represented by zero.
//!
//! Small sets record occupied slots 0..31. Above this range a tagged maximum
//! represents *all* slots up to that index. In particular a saturated binder
//! prefix is deterministic: falling back to globally fresh tokens here
//! prevents memoization under shared, deeply nested binders.
//!
//! A separate class of unconditionally unique tokens (used by inductive
//! validation and alpha-renaming) shares some bits. Those collisions only
//! make the summary more conservative and never identify two local values.

use super::ABS;

#[inline(always)]
pub(super) fn merge(a: u32, b: u32) -> u32 {
    let both = a | b;
    if both >= ABS { a.max(b) } else { both }
}

#[inline(always)]
pub(super) fn mark(i: u32) -> u32 {
    if i & ABS != 0 {
        return 1 << (i & 15);
    }
    if i < 31 { 1 << i } else { ABS + (i - 31) }
}

#[inline]
pub(super) fn absent(m: u32, i: u32) -> bool {
    if m >= ABS {
        return i < ABS && i > m - ABS + 31;
    }
    mark(i) & m == 0
}

/// Pick an unoccupied slot. The preferred starting slot is a hint only.
/// Rotating the bitset lets binders of unrelated types reuse their preferred
/// identifiers in different contexts without capturing a free variable.
#[inline]
pub(super) fn fresh(used: u32, domain: u32) -> u32 {
    if used >= ABS - 1 {
        used - (ABS - 1) + 31
    } else {
        let off = domain & 31;
        (off + (used | ABS).rotate_right(off).trailing_ones()) & 31
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn deep_weakening_is_fresh_and_deterministic() {
        for hint in 0..32 {
            let mut set = 0;
            for i in 0..2048 {
                let x = fresh(set, hint);
                assert!(absent(set, x));
                if i >= 31 {
                    assert_eq!(i, x)
                }
                set = merge(set, mark(x));
                assert!(!absent(set, x));
            }
            for k in 0..2048 {
                assert!(!absent(set, k))
            }
        }
    }
    #[test]
    fn merging_never_drops_a_token() {
        let ids = [
            0,
            1,
            15,
            16,
            29,
            30,
            31,
            32,
            100,
            2300,
            ABS | 1,
            ABS | 31,
            ABS | 20000,
        ];
        for x in ids {
            for y in ids {
                let combined = merge(mark(x), mark(y));
                assert!(!absent(combined, x));
                assert!(!absent(combined, y));
                for hint in 0..32 {
                    assert!(absent(combined, fresh(combined, hint)));
                }
            }
        }
    }
}
