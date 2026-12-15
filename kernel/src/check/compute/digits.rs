//! Word operations for the wide naturals used by computational proofs.
//! Keep long bitwise chains in little-endian limbs. Shifts are consumed
//! directly by AND so a long suffix needs no intermediate allocation.
//! Other arithmetic can always use dashu's canonical natural numbers.
use super::*;
use dashu_int::{DoubleWord, Word};
const W: u32 = Word::BITS;

pub(super) enum Wide {
    Natural(BigUint),
    Digits(Vec<Word>),
    Runs(Box<Runs>),
}

#[derive(Copy, Clone)]
pub(super) enum View<'a> {
    Natural(&'a BigUint),
    Digits(&'a [Word]),
}
// A run begins where a limb changes. Up to the first run all limbs
// are zero. Length is explicit so leading zero *runs at the low end*
// and repeated high words survive exactly. Only live values are packed.
pub(super) struct Runs {
    len: usize,
    data: Box<[(u32, Word)]>,
    scratch: std::cell::OnceCell<Vec<Word>>,
}
impl Wide {
    pub(super) fn dense(&self) -> Option<View<'_>> {
        match self {
            Self::Natural(n) => Some(View::Natural(n)),
            Self::Digits(n) => Some(View::Digits(n)),
            Self::Runs(_) => None,
        }
    }
    pub(super) fn pack(self, high: bool) -> Self {
        if let Self::Runs(mut r) = self {
            r.scratch.take();
            return Self::Runs(r);
        }
        if !high {
            return self;
        }
        let Some(view) = self.dense() else {
            return self;
        };
        let w = view.as_words();
        if w.len() < 4096 || w.len() > u32::MAX as usize {
            return self;
        }
        // Even with alignment a run costs at most two words. Decline
        // dense data early and require at least a threefold saving.
        // Avoid scanning a multi-megabyte random number on every
        // collection. Sampling can only decline compression. Every
        // accepted representation is built from all of the words.
        let stride = w.len() / 64;
        let mut changes = 0;
        for i in 0..64 {
            let pos = i * stride;
            if w[pos] != w[pos + 1] {
                changes += 1;
                if changes >= 15 {
                    return self;
                }
            }
        }
        let limit = w.len() / 6;
        let mut runs = Vec::new();
        let mut last = 0;
        for (i, x) in w.iter().copied().enumerate() {
            if x != last {
                if runs.len() == limit {
                    return self;
                }
                runs.push((i as u32, x));
                last = x;
            }
        }
        Self::Runs(Box::new(Runs {
            len: w.len(),
            data: runs.into_boxed_slice(),
            scratch: std::cell::OnceCell::new(),
        }))
    }

    // Arithmetic still sees the original little-endian words. Account
    // for a dense copy at most once and free it at the next collection.
    pub fn view(&self, bytes: &std::cell::Cell<usize>) -> View<'_> {
        match self {
            Self::Natural(n) => View::Natural(n),
            Self::Digits(n) => View::Digits(n),
            Self::Runs(r) => View::Digits(r.scratch.get_or_init(|| {
                let mut out = Vec::with_capacity(r.len);
                let mut word = 0;
                for &(idx, x) in r.data.iter() {
                    out.resize(idx as usize, word);
                    word = x;
                }
                out.resize(r.len, word);
                bytes.set(bytes.get() + out.capacity() * size_of::<Word>());
                out
            })),
        }
    }
    pub fn bytes(&self) -> usize {
        match self {
            Self::Natural(n) => n.bit_len().div_ceil(8),
            Self::Runs(r) => size_of::<Runs>() + std::mem::size_of_val(&*r.data),
            Self::Digits(words) => words.capacity() * std::mem::size_of::<Word>(),
        }
    }
}
impl<'a> View<'a> {
    pub fn as_words(self) -> &'a [Word] {
        match self {
            Self::Natural(x) => x.as_words(),
            Self::Digits(x) => x,
        }
    }
    pub fn bit_len(self) -> usize {
        let w = self.as_words();
        w.len() * W as usize - w.last().map_or(0, |n| n.leading_zeros() as usize)
    }
    pub fn shift_right(self, bits: u32) -> BigUint {
        let src = self
            .as_words()
            .get((bits / W) as usize..)
            .unwrap_or_default();
        BigUint::from_words(src) >> ((bits % W) as usize)
    }
    pub fn number(self) -> Cow<'a, BigUint> {
        match self {
            Self::Natural(x) => Cow::Borrowed(x),
            Self::Digits(x) => Cow::Owned(BigUint::from_words(x)),
        }
    }
}

// Given a, b, compute a & ((b >> s) ^ f) with an infinite sign extension
// of f. For a bounded complement, the caller has checked a's bit length.
pub(in crate::check) fn band<const INVERT: bool>(a: &[Word], b: &[Word], s: u32) -> Vec<Word> {
    let b = b.get((s / W) as usize..).unwrap_or_default();
    let n = a.len().min(b.len());
    let mut result = Vec::with_capacity(if INVERT { a.len() } else { n });
    let k = s % W;
    let flip = if INVERT { Word::MAX } else { 0 };
    if k == 0 {
        result.extend(a[..n].iter().zip(b).map(|(&x, &y)| x & (y ^ flip)));
    } else if n > 0 {
        result.extend(
            a[..n - 1]
                .iter()
                .zip(&b[..n - 1])
                .zip(&b[1..])
                .map(|((&x, &y), &z)| x & (((y >> k) | (z << (W - k))) ^ flip)),
        );
        let last = (b[n - 1] >> k) | (b.get(n).copied().unwrap_or(0) << (W - k));
        result.push(a[n - 1] & (last ^ flip))
    }
    if INVERT {
        result.extend_from_slice(&a[n..])
    }
    result
}

// Little-endian digits of (x >> start) mod 2^width, optionally complemented
// inside that window. Missing high digits are zeros before inversion.
pub(super) fn window<const INVERT: bool>(x: &[Word], start: u32, width: usize) -> Vec<Word> {
    let x = x.get((start / W) as usize..).unwrap_or_default();
    let count = width.div_ceil(W as usize);
    let n = x.len().min(count);
    let k = start % W;
    let mut out = Vec::with_capacity(if INVERT { count } else { n });
    if k == 0 {
        out.extend_from_slice(&x[..n]);
    } else if n > 0 {
        out.extend(
            x[..n - 1]
                .iter()
                .zip(&x[1..])
                .map(|(a, b)| (a >> k) | (b << (W - k))),
        );
        out.push((x[n - 1] >> k) | (x.get(n).copied().unwrap_or_default() << (W - k)));
    }
    if INVERT {
        for digit in &mut out {
            *digit = !*digit;
        }
        out.resize(count, Word::MAX);
    }
    if out.len() == count && !width.is_multiple_of(W as usize) {
        out[count - 1] &= Word::MAX >> (W - (width % W as usize) as u32);
    }
    out
}

// Exact OR of two right-shifted arrays. The whole-word portions have already been sliced.
fn shifted_or(a: &[Word], s: u32, b: &[Word], t: u32) -> Vec<Word> {
    let (a, s, b, t) = if a.len() >= b.len() {
        (a, s, b, t)
    } else {
        (b, t, a, s)
    };
    #[inline(always)]
    fn pair(lo: Word, hi: Word, k: u32) -> Word {
        if k == 0 {
            lo
        } else {
            (lo >> k) | (hi << (W - k))
        }
    }
    let mut dst = Vec::with_capacity(a.len());
    let n = b.len();
    if n != 0 {
        dst.extend(
            a.windows(2)
                .zip(b.windows(2))
                .map(|(x, y)| pair(x[0], x[1], s) | pair(y[0], y[1], t)),
        );
        dst.push(pair(a[n - 1], a.get(n).copied().unwrap_or_default(), s) | (b[n - 1] >> t));
    }
    if a.len() > n {
        dst.extend(a[n..].windows(2).map(|x| pair(x[0], x[1], s)));
        dst.push(a[a.len() - 1] >> s);
    }
    dst
}

fn combine(op: Op, x: &[Word], y: &[Word]) -> Option<Vec<Word>> {
    use Op::*;
    if matches!(op, Sub) && x.len() < y.len() {
        return Some(vec![]);
    }
    let (a, b) = if x.len() >= y.len() { (x, y) } else { (y, x) };
    let mut out = Vec::with_capacity(a.len() + 1);
    let (low, high) = a.split_at(b.len());
    let pairs = low.iter().zip(b);
    match op {
        Add => {
            let mut carry = false;
            out.extend(pairs.map(|(&x, &y)| {
                let (digit, next) = x.carrying_add(y, carry);
                carry = next;
                digit
            }));
            let mut rest = high.iter();
            while carry {
                let Some(&x) = rest.next() else {
                    out.push(1);
                    break;
                };
                let (digit, next) = x.overflowing_add(1);
                out.push(digit);
                carry = next;
            }
            out.extend_from_slice(rest.as_slice());
        }
        Sub => {
            // a = x because the opposite length case was handled above.
            let mut borrow = false;
            out.extend(pairs.map(|(&x, &y)| {
                let (digit, next) = x.borrowing_sub(y, borrow);
                borrow = next;
                digit
            }));
            let mut rest = high.iter();
            while borrow {
                let Some(&x) = rest.next() else {
                    return Some(Vec::new());
                };
                let (digit, next) = x.overflowing_sub(1);
                out.push(digit);
                borrow = next;
            }
            out.extend_from_slice(rest.as_slice());
        }
        Or | Xor => {
            if matches!(op, Or) {
                out.extend(pairs.map(|(x, y)| x | y))
            } else {
                out.extend(pairs.map(|(x, y)| x ^ y))
            }
            out.extend_from_slice(high);
        }
        _ => return None,
    }
    Some(out)
}
fn shift(x: &[Word], s: u32) -> Vec<Word> {
    let mut out = Vec::with_capacity(x.len() + (s / W) as usize + 1);
    out.resize((s / W) as usize, 0);
    let k = s % W;
    if k == 0 {
        out.extend_from_slice(x)
    } else {
        out.push(x[0] << k);
        out.extend(
            x.iter()
                .zip(&x[1..])
                .map(|(a, b)| (a >> (W - k)) | (b << k)),
        );
        out.push(x[x.len() - 1] >> (W - k))
    }
    out
}
// Multiply a right-shifted natural by one limb. Carry starts at the
// first retained bit, so no discarded bit can affect the product.
fn times_word(x: &[Word], shift: u32, y: Word) -> Vec<Word> {
    let x = x.get((shift / W) as usize..).unwrap_or_default();
    let mut out = Vec::with_capacity(x.len() + 1);
    let mut carry = 0;
    let mut digit = |a: Word| {
        let z = DoubleWord::from(a) * DoubleWord::from(y) + carry;
        carry = z >> W;
        z as Word
    };
    let k = shift % W;
    if k == 0 {
        out.extend(x.iter().copied().map(digit));
    } else if let Some(&last) = x.last() {
        out.extend(x.windows(2).map(|w| digit((w[0] >> k) | (w[1] << (W - k)))));
        out.push(digit(last >> k));
    }
    if carry != 0 {
        out.push(carry as Word)
    }
    out
}
impl Machine<'_> {
    #[allow(
        clippy::unnecessary_cast,
        reason = "dashu Word can be narrower than u64"
    )]
    pub(super) fn digits(&mut self, mut ws: Vec<Word>) -> Option<T> {
        while ws.last() == Some(&0) {
            ws.pop();
        }
        let bits = (ws.len() as u64).saturating_mul(u64::from(W));
        if bits <= 64 {
            let n = ws
                .iter()
                .enumerate()
                .fold(0u64, |acc, (i, &w)| acc | ((w as u64) << (i * W as usize)));
            return Some(self.num(n));
        }
        if bits > arithmetic::MAX_BITS {
            return None;
        }
        self.adopt(Wide::Digits(ws))
    }
    pub(super) fn word_op(&mut self, op: Op, a: T, b: T) -> Option<T> {
        use Op::*;
        if !matches!(op, Add | Sub | Mul | And | Or | Xor | Shl) {
            return None;
        }
        if let Some((x, s)) = self.wide_ref(a)
            && let Some(y) = self.small(b)
        {
            if x.bit_len().saturating_sub(s as usize) < 2048 {
                return None;
            }
            if matches!(op, Shl) && s == 0 {
                let k = arithmetic::shift_count(x.bit_len(), y)?;
                return self.digits(shift(x.as_words(), k));
            }
            if matches!(op, Mul) && y > 1 {
                return self.digits(times_word(x.as_words(), s, Word::try_from(y).ok()?));
            }
            return None;
        }
        if matches!(op, Mul)
            && let Some((y, s)) = self.wide_ref(b)
            && let Some(x) = self.small(a)
            && y.bit_len().saturating_sub(s as usize) >= 2048
            && x > 1
        {
            return self.digits(times_word(y.as_words(), s, Word::try_from(x).ok()?));
        }
        let (x, s) = self.wide_ref(a)?;
        let (y, t) = self.wide_ref(b)?;
        if x.bit_len().max(y.bit_len()) < 2048 {
            return None;
        }
        // Whole-word shifts change only the start of a slice. In
        // particular x ^ (x >> k) needs just one output allocation.
        let x = x.as_words().get((s / W) as usize..)?;
        let y = y.as_words().get((t / W) as usize..)?;
        let words = match (op, s % W, t % W) {
            (And, 0, _) => band::<false>(x, y, t % W),
            (And, _, 0) => band::<false>(y, x, s % W),
            (Add | Sub | Or | Xor, 0, 0) => combine(op, x, y)?,
            (Or, si, ti) => shifted_or(x, si, y, ti),
            _ => return None,
        };
        self.digits(words)
    }
}

#[cfg(test)]
mod test {
    use super::*;
    #[test]
    fn fused_shift_or_vs_big_nat() {
        let seed = [0 as Word, 1, Word::MAX, 0x9192382, 0, 1, 0x7ffe, Word::MAX];
        for a in 0..=seed.len() {
            for b in 0..=seed.len() {
                let x = &seed[..a];
                let y = &seed[seed.len() - b..];
                for i in 0..W {
                    for j in [0, 1, 2, 17, W - 2, W - 1, i] {
                        let want = (BigUint::from_words(x) >> (i as usize))
                            | (BigUint::from_words(y) >> (j as usize));
                        let got = BigUint::from_words(&shifted_or(x, i, y, j));
                        assert_eq!(want, got);
                    }
                }
            }
        }
    }
    #[test]
    fn sparse_words_survive_eviction_and_repeated_expansion() {
        for len in [4096, 4097, 16385] {
            let mut words = vec![0 as Word; len];
            words[39..260].fill(Word::MAX);
            words[260..512].fill(1);
            words[len - 2..].fill(0x35);
            let value = BigUint::from_words(&words);
            for mut x in [Wide::Digits(words.clone()), Wide::Natural(value.clone())] {
                x = x.pack(false);
                assert!(x.dense().is_some());
                for _ in 0..3 {
                    x = x.pack(true);
                    assert!(x.dense().is_none());
                    assert!(x.bytes() < 512);
                    let bytes = std::cell::Cell::new(0);
                    assert_eq!(x.view(&bytes).as_words(), words);
                    let n = bytes.get();
                    assert!(n >= words.len() * size_of::<Word>());
                    assert_eq!(x.view(&bytes).number().as_ref(), &value);
                    assert_eq!(x.view(&bytes).shift_right(75), &value >> 75usize);
                    assert_eq!(bytes.get(), n);
                }
            }
        }
        let alternating = Wide::Digits((1..8193).map(|i| i as Word).collect());
        assert!(alternating.pack(true).dense().is_some());
    }

    #[test]
    fn shifted_words_and_masks_preserve_only_requested_bits() {
        let p = Program::default();
        let ns = Naturals::default();
        let c = Check::for_test(&p, &ns);
        let mut m = Machine::new(&c);
        let x = (BigUint::ONE << 11019usize) + (BigUint::ONE << 5055usize) + 99u32;
        let y = (BigUint::ONE << 10013usize) - 1u32;
        let a = m.bigint(x.clone()).unwrap();
        let b = m.bigint(y.clone()).unwrap();
        let ones = m.alloc(Cell::Ones(4097));
        let mask = (BigUint::ONE << 4097usize) - 1u32;
        for s in [0, 64, 128, 164, 2145, 6090, 11018] {
            let u = m.op(Op::Shr, a, NUM | s).unwrap();
            let v = m.op(Op::Shr, b, NUM | 128).unwrap();
            let l = &x >> (s as usize);
            let r = &y >> 128usize;
            let mut check = |op, i, j, expected: BigUint| {
                let out = m.op(op, i, j).unwrap();
                assert_eq!(m.large(out).unwrap(), expected);
            };
            check(Op::Xor, u, v, &l ^ &r);
            check(Op::Add, u, v, &l + &r);
            check(Op::Or, u, v, &l | &r);
            check(Op::Sub, u, v, if l < r { BigUint::ZERO } else { &l - &r });
            check(Op::And, u, v, &l & &r);
            check(Op::And, v, u, &l & &r);
            check(Op::And, u, ones, &l & &mask);
            check(Op::And, ones, u, &l & &mask);
            let factor = Word::MAX;
            let w = m.bigint(factor.into()).unwrap();
            for (a, b) in [(w, u), (u, w)] {
                let z = m.op(Op::Mul, a, b).unwrap();
                assert_eq!(m.large(z).unwrap(), &l * factor);
                if l.bit_len() >= 2048 {
                    // The product does not go through a dense shifted BigUint.
                    assert!(matches!(m.wide_ref(z), Some((View::Digits(_), 0))));
                }
            }
        }
    }

    #[test]
    fn wide_arithmetic_against_naturals() {
        let mut rnd = 0x9d1a_c0b3_e51a_f623u64;
        let mut sample = || {
            rnd ^= rnd << 13;
            rnd ^= rnd >> 7;
            rnd ^= rnd << 17;
            rnd as Word
        };
        for n in [1usize, 2, 3, 15, 16, 17, 31, 64, 129, 1024] {
            for k in 0..27 {
                let m = match k % 3 {
                    0 => n,
                    1 => n * 2,
                    _ => n.div_ceil(3),
                };
                let mut x: Vec<_> = (0..n).map(|_| sample()).collect();
                let mut y: Vec<_> = (0..m).map(|_| sample()).collect();
                if k < 3 {
                    x.fill(Word::MAX);
                    y.fill(Word::MAX)
                }
                if k == 3 {
                    x.fill(0);
                    x[n - 1] = 1;
                    y.fill(Word::MAX)
                }
                if k == 6 {
                    y.clone_from(&x)
                }
                *x.last_mut().unwrap() |= 1;
                *y.last_mut().unwrap() |= 1;
                let a = BigUint::from_words(&x);
                let b = BigUint::from_words(&y);
                let got = |op| BigUint::from_words(&combine(op, &x, &y).unwrap());
                assert_eq!(got(Op::Add), &a + &b);
                assert_eq!(got(Op::Sub), if a < b { BigUint::ZERO } else { &a - &b });
                assert_eq!(got(Op::Xor), &a ^ &b);
                assert_eq!(got(Op::Or), &a | &b);
                for s in [0, 1, W - 1, W, W + 1, 129, 197, 512, 2049] {
                    assert_eq!(BigUint::from_words(&shift(&x, s)), &a << (s as usize));
                    let r = &b >> (s as usize);
                    assert_eq!(View::Digits(&y).shift_right(s), r);
                    for width in [0, 1, W as usize - 1, W as usize, W as usize + 1, 251, 4200] {
                        let mask = (BigUint::ONE << width) - 1u32;
                        let want = &r & &mask;
                        assert_eq!(BigUint::from_words(&window::<false>(&y, s, width)), want);
                        assert_eq!(
                            BigUint::from_words(&window::<true>(&y, s, width)),
                            mask ^ want
                        );
                    }
                    assert_eq!(BigUint::from_words(&band::<false>(&x, &y, s)), &a & &r);
                    assert_eq!(
                        BigUint::from_words(&band::<true>(&x, &y, s)),
                        &a ^ (&a & &r)
                    );
                }
                for w in [0, 1, 2, sample(), Word::MAX] {
                    for s in [0, 1, W - 1, W, W + 1, 191, 2049] {
                        assert_eq!(
                            BigUint::from_words(&times_word(&x, s, w)),
                            (&a >> s as usize) * w
                        )
                    }
                }
            }
        }
    }
}
