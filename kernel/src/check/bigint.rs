//! A process-wide pool for large computed naturals. Only digit buffers are
//! evicted. Values and their operands keep their identity in the worker's
//! heap, and no judgment is ever shared through the pool.
use super::{
    primitive::{Calculation, eval_nat},
    *,
};
use std::sync::{Arc, Mutex, OnceLock};

pub(super) const MIN_BYTES: usize = 16 << 10;
const DEFAULT_BYTES: u64 = 24 << 30;
type Key = u64;
pub(super) type Shared = Option<Arc<Mutex<Pool>>>;

fn budget_bytes(value: Option<&std::ffi::OsStr>) -> R<usize> {
    let Some(s) = value else {
        // A 32-bit process cannot reach this threshold.
        return Ok(usize::try_from(DEFAULT_BYTES).unwrap_or(0));
    };
    s.to_str()
        .and_then(|s| s.parse::<usize>().ok())
        .and_then(|n| n.checked_mul(1 << 20))
        .ok_or_else(|| {
            Error::unsupported("LECK_KERNEL_BIGINT_MIB must be a nonnegative integer in MiB")
        })
}

pub(super) fn configured() -> R<Shared> {
    // All module lanes are threads of this process. Do not multiply the
    // allowance by the number of lanes or the threads in a lane.
    static BUDGET: OnceLock<R<Shared>> = OnceLock::new();
    BUDGET
        .get_or_init(|| {
            let bytes = budget_bytes(std::env::var_os("LECK_KERNEL_BIGINT_MIB").as_deref())?;
            Ok((bytes != 0).then(|| Pool::new(bytes)))
        })
        .clone()
}

#[derive(Clone, Copy)]
pub(super) struct Recipe {
    pub calc: Calculation,
    pub args: [V; 2],
}
#[derive(Clone, Copy)]
struct Step {
    recipe: Recipe,
    inputs: [Option<Key>; 2],
}
struct Entry {
    step: Step,
    cost: u64,
    last: u64,
    hits: u32,
    bytes: usize,
    slot: usize,
    value: Option<Arc<BigUint>>,
}

pub(super) struct Pool {
    limit: usize,
    live: usize,
    peak: usize,
    clock: u64,
    seed: u64,
    // Keys are unique for the life of the pool, including across heap clears.
    entries: Map<Key, Entry>,
    resident: Vec<Key>,
    evicted: u64,
    misses: u64,
    rebuilt: u64,
    rebuild_ns: u64,
}
impl Pool {
    pub(super) fn new(limit: usize) -> Arc<Mutex<Self>> {
        Arc::new(Mutex::new(Self {
            limit,
            live: 0,
            peak: 0,
            clock: 0,
            seed: 0x32618f46c572d945,
            entries: Map::default(),
            resident: Vec::new(),
            evicted: 0,
            misses: 0,
            rebuilt: 0,
            rebuild_ns: 0,
        }))
    }
    pub(super) fn report(&self) {
        if self.peak > 0 {
            eprintln!(
                "BIGINT limit={} peak={} live={} evicted={} misses={} rebuilt={} rebuild_ns={}",
                self.limit,
                self.peak,
                self.live,
                self.evicted,
                self.misses,
                self.rebuilt,
                self.rebuild_ns
            );
        }
    }

    // Estimate the missing part of the operand DAG. Bound only the cost
    // of sampling. Actual reconstruction visits every required operand.
    fn retention(&self, e: &Entry) -> f64 {
        let mut cost = e.cost;
        let mut visit = SmallVec::<[Key; 16]>::new();
        let mut seen = SmallVec::<[Key; 16]>::new();
        visit.extend(e.step.inputs.into_iter().flatten());
        while let Some(key) = visit.pop() {
            let parent = &self.entries[&key];
            if parent.value.is_none() && !seen.contains(&key) {
                cost = cost.saturating_add(parent.cost);
                seen.push(key);
                if seen.len() >= 32 {
                    break;
                }
                visit.extend(parent.step.inputs.into_iter().flatten());
            }
        }
        // Give a new result a chance to reach its first consumer. Bound
        // the bonus for repeated reads so an old hot value can age out.
        let weight = if e.hits == 0 {
            32.0
        } else {
            f64::from(e.hits.min(8))
        };
        let age = (self.clock - e.last + 1) as f64;
        cost as f64 * weight / (e.bytes as f64 * age.sqrt())
    }
    fn victim(&mut self) -> Option<Key> {
        let len = self.resident.len();
        if len == 0 {
            return None;
        }
        let mut worst = f64::INFINITY;
        let mut best = None;
        for i in 0..len.min(8) {
            let slot = if len <= 8 {
                i
            } else {
                self.seed ^= self.seed << 13;
                self.seed ^= self.seed >> 7;
                self.seed ^= self.seed << 17;
                self.seed as usize % len
            };
            let key = self.resident[slot];
            let e = &self.entries[&key];
            if e.pinned() {
                continue;
            }
            let score = self.retention(e);
            if score < worst {
                worst = score;
                best = Some(key)
            }
        }
        // A sample of pinned values does not mean every value is pinned.
        best.or_else(|| {
            self.resident
                .iter()
                .copied()
                .find(|key| !self.entries[key].pinned())
        })
    }
    fn unlink(&mut self, key: Key) {
        let e = self.entries.get_mut(&key).unwrap();
        if e.value.take().is_some() {
            self.live -= e.bytes;
            let slot = e.slot;
            self.resident.swap_remove(slot);
            if let Some(k) = self.resident.get(slot) {
                self.entries.get_mut(k).unwrap().slot = slot;
            }
        }
    }
    fn trim(&mut self) {
        while self.live > self.limit {
            let Some(key) = self.victim() else { break };
            self.unlink(key);
            self.evicted += 1;
        }
        self.peak = self.peak.max(self.live);
    }
    fn install(&mut self, key: Key, n: Arc<BigUint>) {
        let e = self.entries.get_mut(&key).unwrap();
        debug_assert!(e.value.is_none());
        e.value = Some(n);
        e.slot = self.resident.len();
        self.resident.push(key);
        self.live += e.bytes;
        self.trim();
    }
    fn read(&mut self, key: Key) -> Option<Arc<BigUint>> {
        let e = self.entries.get_mut(&key).unwrap();
        self.clock += 1;
        e.last = self.clock;
        e.hits = e.hits.saturating_add(1);
        e.value.clone()
    }
}
impl Entry {
    // A reader holds its own Arc while using the limbs outside the lock.
    fn pinned(&self) -> bool {
        Arc::strong_count(self.value.as_ref().unwrap()) > 1
    }
}

// Values without a recipe, including scalar-machine roots, are charged
// but cannot be evicted. Release the charge even on early error returns.
#[derive(Default)]
pub(super) struct Pinned {
    pub pool: Shared,
    pub(super) bytes: usize,
}
impl Pinned {
    pub(super) fn new(pool: Shared) -> Self {
        Self { pool, bytes: 0 }
    }
    pub(super) fn set(&mut self, bytes: usize) {
        let previous = std::mem::replace(&mut self.bytes, bytes);
        let Some(pool) = &self.pool else { return };
        // Reserve in pages so a run of small scalar operations rarely
        // needs a global lock. Round up rather than hide a partial page.
        let charge = |n: usize| n.next_multiple_of(MIN_BYTES);
        if charge(previous) == charge(bytes) {
            return;
        }
        let mut p = pool.lock().unwrap();
        p.live = p.live - charge(previous) + charge(bytes);
        p.trim();
    }
}
impl Drop for Pinned {
    fn drop(&mut self) {
        self.set(0)
    }
}

enum Number {
    Local(BigUint),
    Managed(Key),
}
#[derive(Default)]
pub(super) struct Numbers {
    values: Vec<Number>,
    pub fixed: Pinned,
    managed: usize,
}
impl Numbers {
    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.values.is_empty()
    }
    pub(super) fn clear(&mut self) {
        if self.managed != 0 {
            let mut pool = self.fixed.pool.as_ref().unwrap().lock().unwrap();
            for v in &self.values {
                if let Number::Managed(key) = v {
                    pool.unlink(*key);
                    pool.entries.remove(key);
                }
            }
            self.managed = 0;
        }
        self.values.clear();
        self.fixed.set(0);
    }
}
impl Drop for Numbers {
    fn drop(&mut self) {
        self.clear()
    }
}

pub(super) enum Digits<'a> {
    Inline(BigUint),
    Borrowed(&'a BigUint),
    Held(Arc<BigUint>),
}
impl std::ops::Deref for Digits<'_> {
    type Target = BigUint;
    fn deref(&self) -> &BigUint {
        match self {
            Self::Inline(n) => n,
            Self::Borrowed(n) => n,
            Self::Held(n) => n,
        }
    }
}

impl Check<'_> {
    pub(super) fn digits(&self, n: V) -> Digits<'_> {
        match self.node(n) {
            Small(x) => Digits::Inline(x.into()),
            Big(i) => self.big(i),
            _ => unreachable!(),
        }
    }
    fn managed(&self, v: V) -> Option<Key> {
        if let Big(i) = self.node(v)
            && i & ABS == 0
            && let Number::Managed(key) = self.h.big.values[i as usize]
        {
            Some(key)
        } else {
            None
        }
    }
    pub(super) fn keep_big(&mut self, n: BigUint, recipe: Option<(Recipe, u64)>) -> u32 {
        let bytes = std::mem::size_of_val(n.as_words());
        self.h.big_bytes += n.bit_len().div_ceil(8);
        let id = self.h.big.values.len();
        assert!(
            id < ABS as usize,
            "computed natural overlaps source literal"
        );
        let value = if bytes >= MIN_BYTES
            && let Some((recipe, cost)) = recipe
            && let Some(shared) = &self.h.big.fixed.pool
        {
            let inputs = recipe.args.map(|v| self.managed(v));
            let mut p = shared.lock().unwrap();
            p.clock += 1;
            let key = p.clock;
            p.entries.insert(
                key,
                Entry {
                    step: Step { recipe, inputs },
                    cost: cost.max(1),
                    last: key,
                    hits: 0,
                    bytes,
                    slot: 0,
                    value: None,
                },
            );
            p.install(key, Arc::new(n));
            self.h.big.managed += 1;
            Number::Managed(key)
        } else {
            let fixed = &mut self.h.big.fixed;
            fixed.set(fixed.bytes + bytes);
            Number::Local(n)
        };
        self.h.big.values.push(value);
        id as u32
    }

    #[inline]
    pub(super) fn big(&self, i: u32) -> Digits<'_> {
        if i & ABS != 0 {
            return Digits::Borrowed(
                self.p.big[(i & !ABS) as usize]
                    .ready()
                    .expect("evaluated literal"),
            );
        }
        match &self.h.big.values[i as usize] {
            Number::Local(n) => Digits::Borrowed(n),
            Number::Managed(key) => Digits::Held(self.recover(*key)),
        }
    }

    fn recover(&self, root: Key) -> Arc<BigUint> {
        let pool = self.h.big.fixed.pool.as_ref().unwrap();
        let mut p = pool.lock().unwrap();
        if let Some(value) = p.read(root) {
            return value;
        }
        p.misses += 1;
        // Walk only the missing portion. Holding a strong reference pins
        // its boundary until the last use. IDs grow in dependency order.
        let mut todo = vec![root];
        let mut plan = Vec::new();
        let mut pins = Map::<Key, (usize, Option<Arc<BigUint>>)>::default();
        while let Some(key) = todo.pop() {
            let (uses, value) = pins.entry(key).or_default();
            *uses += 1;
            if *uses > 1 {
                continue;
            }
            if key != root {
                *value = p.read(key)
            }
            if value.is_none() {
                let step = p.entries[&key].step;
                plan.push((key, step));
                todo.extend(step.inputs.into_iter().flatten());
            }
        }
        drop(p);
        plan.sort_unstable_by_key(|&(key, _)| key);
        for (key, step) in plan {
            let [a, b] = std::array::from_fn(|i| {
                if let Some(parent) = step.inputs[i] {
                    let (uses, hold) = pins.get_mut(&parent).unwrap();
                    let n = Digits::Held(hold.as_ref().unwrap().clone());
                    *uses -= 1;
                    if *uses == 0 {
                        *hold = None
                    }
                    n
                } else {
                    self.digits(step.recipe.args[i])
                }
            });
            // The exact same primitive on previously checked, immutable
            // operands must succeed. Failure here never yields a verdict.
            let start = std::time::Instant::now();
            let n =
                Arc::new(eval_nat(step.recipe.calc, &a, &b).expect("checked natural operation"));
            drop((a, b));
            let ns = start.elapsed().as_nanos() as u64;
            let mut p = pool.lock().unwrap();
            p.rebuild_ns += ns;
            p.rebuilt += 1;
            p.install(key, n.clone());
            pins.get_mut(&key).unwrap().1 = Some(n);
        }
        pins.remove(&root).unwrap().1.unwrap()
    }
}

#[cfg(test)]
mod tests {
    use super::super::primitive::Op::*;
    use super::*;

    #[test]
    fn default_budget_and_explicit_overrides() {
        let default = budget_bytes(None).unwrap();
        #[cfg(target_pointer_width = "64")]
        assert_eq!(default, 24_576 * (1 << 20));
        #[cfg(target_pointer_width = "32")]
        assert_eq!(default, 0);
        assert_eq!(budget_bytes(Some("0".as_ref())).unwrap(), 0);
        assert_eq!(budget_bytes(Some("8".as_ref())).unwrap(), 8 << 20);
        assert!(budget_bytes(Some("".as_ref())).is_err());
        assert!(budget_bytes(Some(usize::MAX.to_string().as_ref())).is_err());
    }

    fn checker<'a>(
        p: &'a Program,
        ns: &'a compute::Naturals,
        pool: &Arc<Mutex<Pool>>,
    ) -> Check<'a> {
        let mut c = Check::for_test(p, ns);
        c.h.big.fixed.pool = Some(pool.clone());
        c
    }
    fn evict(pool: &Mutex<Pool>) {
        let mut p = pool.lock().unwrap();
        while let Some(key) = p.victim() {
            p.unlink(key)
        }
    }
    fn large(c: &mut Check<'_>, bits: u64) -> V {
        let one = c.v(Small(1));
        let s = c.v(Small(bits));
        c.binary(Shl, one, s).unwrap()
    }

    #[test]
    fn recomputation_matches_unbudgeted_arithmetic() {
        let p = Program::default();
        let ns = compute::Naturals::default();
        let pool = Pool::new(8 * MIN_BYTES);
        let mut c = checker(&p, &ns, &pool);
        let mut plain = Check::for_test(&p, &ns);
        for op in [Add, Sub, Mul, Div, Mod, Pow, Gcd, And, Or, Xor, Shl, Shr] {
            let make = |c: &mut Check<'_>| {
                let lo = large(c, 144000);
                let hi = large(c, 148000);
                let sum = c.binary(Add, lo, hi).unwrap();
                let zero = c.v(Small(0));
                let two = c.v(Small(2));
                let (a, b) = match op {
                    Pow | Shl | Shr => (lo, two),
                    Mod => (sum, zero),
                    Div => (sum, two),
                    _ => (sum, lo),
                };
                c.binary(op, a, b).unwrap()
            };
            let original = make(&mut plain);
            let result = make(&mut c);
            let k = c
                .managed(result)
                .unwrap_or_else(|| panic!("not managed: {op:?}"));
            evict(&pool);
            let expected = plain.digits(original);
            assert_eq!(*c.digits(result), *expected, "{op:?}");
            let p = pool.lock().unwrap();
            assert!(p.entries[&k].value.is_some());
            drop(p);
            assert_eq!(*c.digits(result), *expected);
            c.h.clear();
            plain.h.clear();
            assert_eq!(pool.lock().unwrap().live, 0);
        }
    }

    #[test]
    fn tiny_budget_rebuilds_a_shared_chain_once_per_node() {
        let p = Program::default();
        let ns = compute::Naturals::default();
        let pool = Pool::new(2 * MIN_BYTES);
        let mut c = checker(&p, &ns, &pool);
        let mut x = large(&mut c, 140000);
        for _ in 0..256 {
            x = c.binary(Add, x, x).unwrap()
        }
        evict(&pool);
        let before = pool.lock().unwrap().rebuilt;
        assert_eq!(*c.digits(x), BigUint::ONE << 140256usize);
        let q = pool.lock().unwrap();
        assert_eq!(q.rebuilt - before, 257);
        assert!(q.live <= q.limit);
        assert!(q.evicted > 0);
    }

    #[test]
    fn across_workers_ids_are_local_and_pinned_values_stay_readable() {
        let pool = Pool::new(2 * MIN_BYTES);
        let gate = std::sync::Barrier::new(2);
        std::thread::scope(|s| {
            for bits in [145000, 152000] {
                let gate = &gate;
                let pool = &pool;
                s.spawn(move || {
                    let p = Program::default();
                    let ns = compute::Naturals::default();
                    let mut c = checker(&p, &ns, pool);
                    let x = large(&mut c, bits);
                    gate.wait();
                    let v = c.digits(x);
                    gate.wait();
                    assert_eq!(*v, BigUint::ONE << (bits as usize));
                    drop(v);
                    // An ordinary fallible check can leave without a heap clear.
                });
            }
        });
        let p = pool.lock().unwrap();
        assert!(p.evicted >= 1);
        assert_eq!(p.live, 0);
        assert!(p.entries.is_empty() && p.resident.is_empty());
    }

    #[test]
    fn scalar_charges_can_evict_a_checker_value() {
        let p = Program::default();
        let pool = Pool::new(2 * MIN_BYTES);
        let ns = compute::Naturals::with_pool(Some(pool.clone()));
        let mut c = checker(&p, &ns, &pool);
        let x = large(&mut c, 140000);
        {
            let mut m = compute::Machine::new(&c);
            m.bigint(BigUint::ONE << 150000usize).unwrap();
            let q = pool.lock().unwrap();
            assert_eq!(q.evicted, 1);
            assert!(q.live >= MIN_BYTES && q.live <= q.limit);
        }
        assert_eq!(pool.lock().unwrap().live, 0);
        assert_eq!(*c.digits(x), BigUint::ONE << 140000usize);
    }

    #[test]
    fn retention_counts_a_missing_operand_once() {
        let p = Program::default();
        let ns = compute::Naturals::default();
        let pool = Pool::new(8 * MIN_BYTES);
        let mut c = checker(&p, &ns, &pool);
        let a = large(&mut c, 140000);
        let b = c.binary(Add, a, a).unwrap();
        let parent = c.managed(a).unwrap();
        let child = c.managed(b).unwrap();
        let mut q = pool.lock().unwrap();
        q.entries.get_mut(&parent).unwrap().cost = 7;
        q.entries.get_mut(&child).unwrap().cost = 1;
        let score = q.retention(&q.entries[&child]);
        q.unlink(parent);
        assert_eq!(q.retention(&q.entries[&child]), 8.0 * score);
    }

    #[test]
    fn budget_pressure_never_changes_zero_or_equality() {
        let p = Program::default();
        let ns = compute::Naturals::default();
        let pool = Pool::new(MIN_BYTES);
        let mut c = checker(&p, &ns, &pool);
        let a = large(&mut c, 140000);
        let b = large(&mut c, 140000);
        let one = c.v(Small(1));
        let zero = c.v(Small(0));
        let next = c.binary(Add, a, one).unwrap();
        for _ in 0..3 {
            evict(&pool);
            assert_eq!(*c.digits(a), *c.digits(b));
            assert_ne!(*c.digits(a), *c.digits(next));
            assert_eq!(c.binary(Sub, a, next).unwrap(), zero);
            assert_eq!(c.binary(Div, next, zero).unwrap(), zero);
            let rem = c.binary(Mod, next, b).unwrap();
            assert_eq!(rem, one);
        }
        c.h.clear();
        let mut q = pool.lock().unwrap();
        assert_eq!(q.live, 0);
        // Fresh value IDs in the same heap cannot resolve to the old operands.
        q.limit = 4 * MIN_BYTES;
        drop(q);
        let new = large(&mut c, 145000);
        evict(&pool);
        assert_eq!(*c.digits(new), BigUint::ONE << 145000usize);
    }
}
