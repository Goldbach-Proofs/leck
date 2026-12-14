//! Kernel universes. Each worker interns level instances, independently of
//! the file's numbering. Comparison is universal over the free parameters.
use crate::{Error, R, syntax::*};
use rustc_hash::FxHashMap as Map;
use smallvec::SmallVec;

// Exceeds the maximum finite offset at the comparison depth limit (8192).
const HIGH_VALUE: u32 = 1 << 16;

#[derive(Default)]
pub struct Levels {
    nodes: Vec<Level>,
    depth: Vec<u16>,
    nz: Vec<bool>,
    ids: Map<Level, U>,
    pub lists: Lists,
    subs: Vec<(List, List)>,
    subs_map: Map<(List, List), u32>,
    done: Map<(U, u32), U>,
    lists_done: Map<(List, u32), List>,
    le: Map<(U, U), bool>,
}
impl Levels {
    pub fn new() -> Self {
        let mut s = Self::default();
        s.intern(Level::Zero, false);
        s.succ(0);
        s.lists.intern(&[]);
        s.bind(0, 0);
        s
    }
    #[inline]
    fn intern(&mut self, k: Level, nz: bool) -> U {
        if let Some(&id) = self.ids.get(&k) {
            return id;
        }
        let id = self.nodes.len() as U;
        let h = |u: U| self.depth[u as usize];
        let below = match k {
            Level::Succ(a) => h(a),
            Level::Max(a, b) | Level::IMax(a, b) => h(a).max(h(b)),
            _ => 0,
        };
        self.depth.push(below.saturating_add(1));
        self.nodes.push(k);
        self.nz.push(nz);
        self.ids.insert(k, id);
        id
    }
    #[inline]
    pub fn nonzero(&self, x: U) -> bool {
        self.nz[x as usize]
    }
    pub fn param(&mut self, n: Name) -> U {
        self.intern(Level::Param(n), false)
    }
    pub fn succ(&mut self, l: U) -> U {
        self.intern(Level::Succ(l), true)
    }
    pub fn max(&mut self, a: U, b: U) -> U {
        if a == 0 || a == b {
            return b;
        }
        if b == 0 {
            return a;
        }
        if let Level::Succ(x) = self.nodes[a as usize]
            && x == b
        {
            return a;
        }
        if let Level::Succ(x) = self.nodes[b as usize]
            && x == a
        {
            return b;
        }
        let nz = self.nonzero(a) || self.nonzero(b);
        self.intern(Level::Max(a.min(b), a.max(b)), nz)
    }
    pub fn imax(&mut self, a: U, b: U) -> U {
        if a == 0 || b == 0 || a == b {
            return b;
        }
        if self.nonzero(b) {
            return self.max(a, b);
        }
        self.intern(Level::IMax(a, b), false)
    }
    pub fn bind(&mut self, params: List, us: List) -> u32 {
        if params == 0 && us == 0 && !self.subs.is_empty() {
            return 0;
        }
        if let Some(&s) = self.subs_map.get(&(params, us)) {
            return s;
        }
        let s = self.subs.len() as u32;
        self.subs.push((params, us));
        self.subs_map.insert((params, us), s);
        s
    }
    pub fn fresh(&mut self, p: &Program, params: List) -> List {
        if params == 0 {
            return 0;
        }
        let args: SmallVec<[U; 4]> = p.lists.get(params).iter().map(|&n| self.param(n)).collect();
        self.lists.intern(&args)
    }
    pub fn instantiate(&mut self, p: &Program, l: U, s: u32) -> R<U> {
        if l == 0 {
            return Ok(0);
        }
        if let Some(&v) = self.done.get(&(l, s)) {
            return Ok(v);
        }
        let v = match p.levels[l as usize] {
            Level::Zero => 0,
            Level::Param(n) => {
                let (xs, vs) = self.subs[s as usize];
                let Some(i) = p.lists.get(xs).iter().position(|&m| m == n) else {
                    invalid!("undeclared universe {}", p.names.display(n))
                };
                self.lists.get(vs)[i]
            }
            Level::Succ(x) => {
                let a = self.instantiate(p, x, s)?;
                self.succ(a)
            }
            Level::Max(x, y) | Level::IMax(x, y) => {
                let a = self.instantiate(p, x, s)?;
                let b = self.instantiate(p, y, s)?;
                if matches!(p.levels[l as usize], Level::Max(..)) {
                    self.max(a, b)
                } else {
                    self.imax(a, b)
                }
            }
            Level::Absent => invalid!("missing universe level"),
        };
        self.done.insert((l, s), v);
        Ok(v)
    }
    pub fn apply(&mut self, p: &Program, xs: List, s: u32) -> R<List> {
        if xs == 0 {
            return Ok(0);
        }
        if let Some(&r) = self.lists_done.get(&(xs, s)) {
            return Ok(r);
        }
        let mut a: SmallVec<[U; 4]> = SmallVec::new();
        for &l in p.lists.get(xs) {
            a.push(self.instantiate(p, l, s)?)
        }
        let r = self.lists.intern(&a);
        self.lists_done.insert((xs, s), r);
        Ok(r)
    }
    pub fn same_args(&mut self, x: List, y: List) -> R<bool> {
        if x == y {
            return Ok(true);
        }
        let n = self.lists.get(x).len();
        if self.lists.get(y).len() != n {
            return Ok(false);
        }
        for i in 0..n {
            if !self.eq(self.lists.get(x)[i], self.lists.get(y)[i])? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    pub fn eq(&mut self, a: U, b: U) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        if a == 0 || b == 0 {
            return Ok(false);
        }
        if self.nonzero(a) != self.nonzero(b) {
            return Ok(false);
        }
        Ok(self.leq(a, b)? && self.leq(b, a)?)
    }
    pub fn leq(&mut self, a: U, b: U) -> R<bool> {
        if a == b || a == 0 {
            return Ok(true);
        }
        if b == 0 {
            return Ok(false);
        }
        if let Some(&r) = self.le.get(&(a, b)) {
            return Ok(r);
        }
        if self.depth[a as usize].max(self.depth[b as usize]) > 8192 {
            return Err(Error::unsupported("universe comparison depth"));
        }
        let r = match (self.nodes[a as usize], self.nodes[b as usize]) {
            (Level::Succ(x), Level::Succ(y)) => self.leq(x, y)?,
            (Level::Max(x, y), _) => self.leq(x, b)? && self.leq(y, b)?,
            (_, Level::Max(x, y)) if a == x || a == y => true,
            (_, Level::IMax(_, y)) if a == y => true,
            _ => self.decide(a, b, &mut Vec::new(), &mut 500_000)?,
        };
        self.le.insert((a, b), r);
        Ok(r)
    }
    // Under a fixed set of zero tests, every level is a maximum of
    // offsets and parameters + offsets. Only the right operand of imax
    // can require a case split. The positive branch substitutes v + 1.
    fn decide(&self, a: U, b: U, known: &mut Vec<(Name, bool)>, fuel: &mut usize) -> R<bool> {
        if *fuel == 0 || known.len() > 512 {
            return Err(Error::unsupported("universe comparison budget"));
        }
        *fuel -= 1;
        let mut need = 0;
        let mut left = Form::default();
        let mut right = Form::default();
        let mut seen = Map::default();
        self.flatten(a, 0, known, &mut left, &mut need, fuel, &mut seen)?;
        if need != 0 {
            known.push((need, false));
            let zero = self.decide(a, b, known, fuel)?;
            known.pop();
            if !zero {
                return Ok(false);
            }
            known.push((need, true));
            let pos = self.decide(a, b, known, fuel)?;
            known.pop();
            return Ok(pos);
        }
        seen.clear();
        self.flatten(b, 0, known, &mut right, &mut need, fuel, &mut seen)?;
        if need != 0 {
            // Left is a flat maximum. Its constant lower bound is hardest
            // to cover at the least assignment allowed by the guards.
            // For each x + k also check x above every finite offset, with
            // all other variables minimal. A right-hand term reaching this
            // large value must itself contain x with sufficient offset. Its
            // guards stay true when other variables grow. When x is zero
            // the constant check already covers k.
            //
            // Splitting on unrelated right-hand guards instead creates an
            // exponential search even for a sum of independent maxima.
            seen.clear();
            if self.at(b, known, NONE, fuel, &mut seen)? < left.min {
                return Ok(false);
            }
            for (n, k) in left.args {
                seen.clear();
                if self.at(b, known, n, fuel, &mut seen)? < HIGH_VALUE + k {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Ok(left.min <= right.min
            && left
                .args
                .iter()
                .all(|(x, k)| right.args.iter().any(|(y, j)| x == y && j >= k)))
    }
    // Evaluate the right side at a least assignment, optionally adding
    // HIGH_VALUE to one free variable. A known-positive variable denotes
    // a fresh natural plus one in the corresponding flattened left term.
    fn at(
        &self,
        a: U,
        known: &[(Name, bool)],
        high: Name,
        fuel: &mut usize,
        seen: &mut Map<U, u32>,
    ) -> R<u32> {
        if let Some(&n) = seen.get(&a) {
            return Ok(n);
        }
        if *fuel == 0 {
            return Err(Error::unsupported("level evaluation budget"));
        }
        *fuel -= 1;
        let v = match self.nodes[a as usize] {
            Level::Zero => 0,
            Level::Param(n) => {
                u32::from(known.contains(&(n, true))) + if n == high { HIGH_VALUE } else { 0 }
            }
            Level::Succ(x) => self.at(x, known, high, fuel, seen)? + 1,
            Level::Max(x, y) => self
                .at(x, known, high, fuel, seen)?
                .max(self.at(y, known, high, fuel, seen)?),
            Level::IMax(x, y) => {
                let r = self.at(y, known, high, fuel, seen)?;
                if r == 0 {
                    0
                } else {
                    r.max(self.at(x, known, high, fuel, seen)?)
                }
            }
            Level::Absent => unreachable!(),
        };
        seen.insert(a, v);
        Ok(v)
    }
    // 0: forced zero, NONE: positive, other: undecided parameter.
    fn positive(
        &self,
        a: U,
        known: &[(Name, bool)],
        fuel: &mut usize,
        seen: &mut Map<U, u32>,
    ) -> R<Name> {
        if a == 0 {
            return Ok(0);
        }
        if self.nonzero(a) {
            return Ok(NONE);
        }
        if let Some(&n) = seen.get(&a) {
            return Ok(n);
        }
        if *fuel == 0 {
            return Err(Error::unsupported("level guard budget"));
        }
        *fuel -= 1;
        let r = match self.nodes[a as usize] {
            Level::Param(n) => match known.iter().find(|x| x.0 == n) {
                None => n,
                Some((_, false)) => 0,
                Some((_, true)) => NONE,
            },
            Level::IMax(_, y) => self.positive(y, known, fuel, seen)?,
            Level::Max(x, y) => {
                let l = self.positive(x, known, fuel, seen)?;
                if l == NONE {
                    NONE
                } else {
                    l.max(self.positive(y, known, fuel, seen)?)
                }
            }
            _ => unreachable!(),
        };
        seen.insert(a, r);
        Ok(r)
    }
    #[allow(
        clippy::too_many_arguments,
        reason = "each traversal uses separate output and DAG memo with shared search fuel"
    )]
    fn flatten(
        &self,
        a: U,
        add: u32,
        known: &[(Name, bool)],
        out: &mut Form,
        need: &mut Name,
        fuel: &mut usize,
        seen: &mut Map<U, u32>,
    ) -> R<()> {
        // The same node may occur exponentially many times in a level DAG.
        // A maximum only needs its largest offset in this branch.
        if seen.get(&a).is_some_and(|&n| n >= add) {
            return Ok(());
        }
        seen.insert(a, add);
        if *fuel == 0 {
            return Err(Error::unsupported("level expression budget"));
        }
        *fuel -= 1;
        match self.nodes[a as usize] {
            Level::Zero => out.min = out.min.max(add),
            Level::Param(n) => match known.iter().find(|x| x.0 == n) {
                Some((_, false)) => out.min = out.min.max(add),
                k => {
                    let off = add + u32::from(k.is_some());
                    out.args.push((n, off));
                    out.min = out.min.max(off)
                }
            },
            Level::Succ(x) => self.flatten(x, add + 1, known, out, need, fuel, seen)?,
            Level::Max(x, y) => {
                self.flatten(x, add, known, out, need, fuel, seen)?;
                self.flatten(y, add, known, out, need, fuel, seen)?;
            }
            Level::IMax(x, y) => {
                let guard = self.positive(y, known, fuel, &mut Map::default())?;
                if guard == NONE {
                    self.flatten(x, add, known, out, need, fuel, seen)?;
                    self.flatten(y, add, known, out, need, fuel, seen)?;
                } else if guard != 0 {
                    *need = guard
                } else {
                    out.min = out.min.max(add)
                }
            }
            Level::Absent => unreachable!(),
        }
        Ok(())
    }
}
#[derive(Default)]
struct Form {
    min: u32,
    args: SmallVec<[(Name, u32); 4]>,
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn independent_imax_guards_do_not_need_a_cartesian_product() {
        let mut l = Levels::new();
        let (mut a, mut b, mut c) = (0, 0, 0);
        for i in 0..20 {
            let x = l.param(3 * i + 1);
            let y = l.param(3 * i + 2);
            let z = l.param(3 * i + 3);
            let yz = l.max(y, z);
            let u = l.imax(x, yz);
            let xy = l.imax(x, y);
            let xz = l.imax(x, z);
            let v = l.max(xy, xz);
            a = l.max(a, u);
            b = l.max(b, v);
            c = l.max(c, if i == 19 { xy } else { v });
        }
        assert!(l.eq(a, b).unwrap());
        assert!(!l.eq(a, c).unwrap());
    }

    #[test]
    fn compare_guarded_levels_against_concrete_assignments() {
        // Build the value table independently of the symbolic evaluator.
        // Check every pair on a grid including zero, one and separated large values.
        let mut l = Levels::new();
        let a = l.param(1);
        let b = l.param(2);
        let c = l.param(3);
        let grid = [0, 1, 2, 3, 4, 5, 6, 7, 8, 64];
        let mut rows = vec![Vec::new(); 4];
        for x in grid {
            for y in grid {
                for z in grid {
                    for (r, v) in rows.iter_mut().zip([0, x, y, z]) {
                        r.push(v);
                    }
                }
            }
        }
        let mut levels: Vec<_> = [0, a, b, c].into_iter().zip(rows).collect();
        let mut seed = 1u32;
        let mut pick = |n| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed as usize >> 8) % n
        };
        for _ in 0..6 {
            let n = levels.len();
            for _ in 0..18 {
                let (x, v) = &levels[pick(n)];
                let (y, w) = &levels[pick(n)];
                let pair = match pick(4) {
                    0 => (l.succ(*x), v.iter().map(|a| a + 1).collect()),
                    1 => (
                        l.max(*x, *y),
                        v.iter().zip(w).map(|(&a, &b)| a.max(b)).collect(),
                    ),
                    _ => (
                        l.imax(*x, *y),
                        v.iter()
                            .zip(w)
                            .map(|(&a, &b)| if b == 0 { 0 } else { a.max(b) })
                            .collect(),
                    ),
                };
                levels.push(pair);
            }
        }
        for (a, x) in &levels {
            for (b, y) in &levels {
                let expected = x.iter().zip(y).all(|(a, b)| a <= b);
                assert_eq!(l.leq(*a, *b).unwrap(), expected, "{a} <= {b}");
            }
        }
    }

    #[test]
    fn guarded_levels() {
        let mut l = Levels::new();
        let a = l.param(1);
        let b = l.param(2);
        let x = l.imax(a, b);
        let y = l.max(a, b);
        assert!(l.leq(x, y).unwrap());
        assert!(!l.leq(y, x).unwrap());
        let z = l.imax(y, b);
        assert!(l.eq(x, z).unwrap());
        let sb = l.succ(b);
        let m = l.max(a, sb);
        assert_eq!(m, l.imax(a, sb));
    }

    #[test]
    fn imax_offsets_same_args_and_depth_bounds() {
        let mut l = Levels::new();
        let a = l.param(1);
        let b = l.param(2);

        // lean-0018: succ offset around imax must never be dropped.
        let im = l.imax(a, b);
        let im_plus_1 = l.succ(im);
        assert!(!l.eq(im, im_plus_1).unwrap());
        assert!(l.leq(im, im_plus_1).unwrap());
        assert!(!l.leq(im_plus_1, im).unwrap());
        let im0 = l.imax(a, 0);
        assert_eq!(im0, 0);
        assert_eq!(l.succ(im0), 1);

        // eq with zero and nonzero mismatch.
        assert!(!l.eq(0, 1).unwrap());
        assert!(!l.eq(a, 1).unwrap());
        assert!(!l.eq(a, 0).unwrap());

        // same_args checks length and semantic equivalence of level lists.
        let ab = l.max(a, b);
        let ba = l.max(b, a);
        let im_ab = l.imax(ab, b);
        let x1 = l.lists.intern(&[ab, im]);
        let x2 = l.lists.intern(&[ba, im_ab]);
        let y = l.lists.intern(&[a]);
        let z = l.lists.intern(&[ab, im_plus_1]);
        assert!(l.same_args(x1, x2).unwrap());
        assert!(!l.same_args(x1, y).unwrap());
        assert!(!l.same_args(x1, z).unwrap());

        // Depth > 8192 reports Unsupported instead of overflowing.
        let mut deep = a;
        for _ in 0..8200 {
            deep = l.succ(deep);
        }
        let err = l.leq(deep, b).unwrap_err();
        assert_eq!(err.kind(), crate::ErrorKind::Unsupported);
        assert!(
            err.to_string().contains("universe comparison depth"),
            "{err}"
        );
    }
}
