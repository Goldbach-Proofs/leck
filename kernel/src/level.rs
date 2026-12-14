//! Kernel universes. Each worker interns level instances, independently of
//! the file's numbering. Comparison is universal over the free parameters.
use crate::{Error, R, syntax::*};
use rustc_hash::FxHashMap as Map;
use smallvec::SmallVec;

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
        seen.clear();
        self.flatten(b, 0, known, &mut right, &mut need, fuel, &mut seen)?;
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
        Ok(left.min <= right.min
            && left
                .args
                .iter()
                .all(|(x, k)| right.args.iter().any(|(y, j)| x == y && j >= k)))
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
}
