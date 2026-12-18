//! Small hash tables for one bounded-lived checker heap. Hashes and cache
//! tags are lookup hints only. A hit always compares the full key.
use super::Val::*;
use super::{V, Val};

pub(super) trait Fingerprint: Eq {
    fn fingerprint(self) -> u32;
}

#[inline(always)]
pub(super) fn fold(x: u32, y: u32) -> u32 {
    x.wrapping_mul(0x9e37_79b1).rotate_left(11) ^ y
}

#[inline(always)]
pub(super) fn mix(x: u32, y: u32) -> u32 {
    fold(x, y).wrapping_mul(0x85eb_ca6b)
}

impl Fingerprint for Val {
    #[inline(always)]
    fn fingerprint(self) -> u32 {
        let (x, y) = match self {
            App(..) => unreachable!(),
            Pi(d, s) => (fold(d, s.0) ^ 0x172d_7111, s.1),
            Lam(d, s) => (fold(d, s.0) ^ 0x537a_dc47, s.1),
            Let(d, s) => (fold(d, s.0) ^ 0xed4e_7789, s.1),
            LetDef(d, x) => (d ^ 0xa6fb_8443, x),
            Proj(n, i, x) => (fold(n, i) ^ 0xfb77_836d, x),
            Const(n, l) => (n ^ 0x615b_e7ab, l),
            Local(i, t) => (i ^ 0x3972_5e09, t),
            Small(n) => ((n >> 32) as u32 ^ 0x1423_3e5d, n as u32),
            Big(i) => (2, i),
            Str(i) => (3, i),
            Sort(i) => (4, i),
        };
        mix(x, y)
    }
}

/// A key lives once in its backing vector. Each bucket holds a hash and
/// an index, so resizing needs no key visits. Index zero is reserved.
#[derive(Default)]
pub(super) struct Index {
    entries: Vec<u64>,
    shift: u32,
}
impl Index {
    #[cold]
    fn grow(&mut self) {
        let n = (self.entries.len() * 2).max(16384);
        let mut dest = vec![0; n];
        let shift = n.leading_zeros() + 1 - (usize::BITS - 32);
        for &slot in &self.entries {
            if slot == 0 {
                continue;
            }
            let mut j = ((slot as u32) >> shift) as usize;
            while dest[j] != 0 {
                j = (j + 1) & (n - 1)
            }
            dest[j] = slot
        }
        self.entries = dest;
        self.shift = shift
    }

    pub fn clear(&mut self) {
        self.entries.fill(0)
    }

    // Insert a reference to the next element, or return an existing one.
    #[inline]
    pub(super) fn insert<T: Fingerprint + Copy>(&mut self, keys: &[T], k: T) -> Option<u32> {
        self.register(keys.len(), k.fingerprint(), |id| keys[id] == k)
    }
    #[inline]
    pub(super) fn register(
        &mut self,
        len: usize,
        hash: u32,
        same: impl Fn(usize) -> bool,
    ) -> Option<u32> {
        if len * 4 >= self.entries.len() * 3 {
            self.grow()
        }
        let mut pos = (hash >> self.shift) as usize;
        loop {
            let slot = self.entries[pos];
            if slot == 0 {
                self.entries[pos] = u64::from(hash) | ((len as u64) << 32);
                return None;
            }
            if slot as u32 == hash && same((slot >> 32) as usize) {
                return Some((slot >> 32) as u32);
            }
            pos = (pos + 1) & (self.entries.len() - 1)
        }
    }
}

pub(super) struct ValueCache {
    slots: Box<[(u64, V); 1 << Self::BITS]>,
    writes: usize,
}
impl Default for ValueCache {
    fn default() -> Self {
        Self {
            slots: vec![(0, 0); 1 << Self::BITS]
                .into_boxed_slice()
                .try_into()
                .expect("fixed probe table size"),
            writes: 0,
        }
    }
}
impl ValueCache {
    const BITS: u32 = 18;
    #[inline(always)]
    fn pos(a: u32, b: u32) -> usize {
        (((a as u64) << 32 | b as u64).wrapping_mul(0x9e3779b97f4a7c15) >> (64 - Self::BITS))
            as usize
    }
    #[inline(always)]
    pub(super) fn get(&self, a: u32, b: u32) -> V {
        let (k, v) = self.slots[Self::pos(a, b)];
        if (a as u64) << 32 | b as u64 == k {
            v
        } else {
            0
        }
    }
    #[inline(always)]
    pub(super) fn put(&mut self, a: u32, b: u32, v: V) {
        self.writes += 1;
        self.slots[Self::pos(a, b)] = ((a as u64) << 32 | b as u64, v)
    }
    pub fn clear(&mut self) {
        self.slots.fill((0, 0));
        self.writes = 0
    }
    pub(super) fn len(&self) -> usize {
        self.writes
    }
}
