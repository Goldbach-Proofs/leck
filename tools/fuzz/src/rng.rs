//! Deterministic SplitMix64 PRNG for reproducible fuzzing campaigns.

#[derive(Debug, Clone)]
pub struct Rng {
    state: u64,
}

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9e37_79b9_7f4a_7c15,
        }
    }

    pub fn fork(&self, salt: u64) -> Self {
        let mut r = Self::new(
            self.state
                .wrapping_add(salt.wrapping_mul(0xbf58_476d_1ce4_e5b9)),
        );
        let _ = r.next_u64();
        r
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn gen_range(&mut self, upper: usize) -> usize {
        if upper <= 1 {
            return 0;
        }
        (self.next_u64() % (upper as u64)) as usize
    }

    #[inline]
    pub fn gen_range_u64(&mut self, lo: u64, hi_exclusive: u64) -> u64 {
        if hi_exclusive <= lo {
            return lo;
        }
        lo + (self.next_u64() % (hi_exclusive - lo))
    }

    #[inline]
    pub fn gen_bool(&mut self, num: u32, den: u32) -> bool {
        debug_assert!(den > 0);
        (self.next_u64() % u64::from(den)) < u64::from(num)
    }

    #[inline]
    pub fn choose<'a, T>(&mut self, slice: &'a [T]) -> Option<&'a T> {
        if slice.is_empty() {
            None
        } else {
            Some(&slice[self.gen_range(slice.len())])
        }
    }
}
