use dashu_int::UBig as BigUint;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::{collections::HashMap, sync::Arc};

pub type E = u32;
// OPEN_LEVELS marks universe parameters. HIGH represents all slots that
// do not fit in the low bits. Passing a binder shifts HIGH into the low
// mask as well as retaining it, so unknown dependencies are never lost.
pub type Uses = u16;
pub const OPEN_LEVELS: Uses = 1 << (Uses::BITS - 1);
pub const BVAR_MASK: Uses = OPEN_LEVELS - 1;
pub const HIGH: Uses = OPEN_LEVELS >> 1;
pub type Name = u32;
pub type U = u32;
pub type List = u32;
pub type GroupId = u32;
pub const NONE: u32 = u32::MAX;

pub const APP: u32 = 0;
pub const PI: u32 = 1;
pub const LAM: u32 = 2;
pub const LET: u32 = 3;
pub const BVAR: u32 = 4;
pub const SORT: u32 = 5;
pub const CONST: u32 = 6;
pub const NAT: u32 = 7;
pub const STR: u32 = 8;
pub const PROJ: u32 = 9;
pub const MISSING: u32 = 15;
pub const MAX: u32 = 1 << 28;

/// Shared read-only syntax. The common nodes are two words, including their tag.
/// Indices refer to earlier syntax. Binder names and binder info have no kernel effect.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Expr(pub u32, pub u32);
impl Expr {
    pub const BAD: Self = Self(MISSING << 28, 0);
    #[inline(always)]
    pub fn new(tag: u32, a: u32, b: u32) -> Self {
        debug_assert!(a < MAX);
        Self(tag << 28 | a, b)
    }
    #[inline(always)]
    pub fn tag(self) -> u32 {
        self.0 >> 28
    }
    #[inline(always)]
    pub fn a(self) -> u32 {
        self.0 & (MAX - 1)
    }
    #[inline(always)]
    pub fn b(self) -> u32 {
        self.1
    }
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum Level {
    Zero,
    Param(Name),
    Succ(U),
    Max(U, U),
    IMax(U, U),
    Absent,
}

#[derive(Default)]
pub struct Lists {
    data: Vec<SmallVec<[u32; 3]>>,
    keys: FxHashMap<SmallVec<[u32; 3]>, List>,
}
impl Lists {
    pub fn intern(&mut self, x: &[u32]) -> List {
        if let Some(&n) = self.keys.get(x) {
            return n;
        }
        let k = SmallVec::from_slice(x);
        let id = self.data.len() as u32;
        self.data.push(k.clone());
        self.keys.insert(k, id);
        id
    }
    #[inline]
    pub fn get(&self, n: List) -> &[u32] {
        &self.data[n as usize]
    }
    pub fn freeze(&mut self) {
        self.keys = FxHashMap::default();
    }
}

#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
pub enum Part {
    Text(u32),
    Num(u32),
    Large(u32),
}

#[derive(Default)]
pub struct Names {
    pub(crate) components: Vec<Arc<str>>,
    strings: HashMap<Arc<str>, u32>,
    pub(crate) numbers: Vec<u64>,
    large: FxHashMap<u64, u32>,
    pub nodes: Vec<(Name, Part)>,
    pub ids: FxHashMap<(Name, Part), Name>,
}
impl Names {
    pub fn num(&mut self, n: u64) -> Part {
        if let Ok(n) = u32::try_from(n) {
            return Part::Num(n);
        }
        if let Some(&id) = self.large.get(&n) {
            return Part::Large(id);
        }
        let id = self.numbers.len() as u32;
        self.numbers.push(n);
        self.large.insert(n, id);
        Part::Large(id)
    }
    pub fn text(&mut self, s: &str) -> Part {
        if let Some(&id) = self.strings.get(s) {
            return Part::Text(id);
        }
        let id = self.components.len() as u32;
        let part: Arc<str> = s.into();
        self.components.push(part.clone());
        self.strings.insert(part, id);
        Part::Text(id)
    }
    pub fn get(&self, p: Name, s: &str) -> Option<Name> {
        let id = *self.strings.get(s)?;
        self.ids.get(&(p, Part::Text(id))).copied()
    }
    pub fn freeze(&mut self, by_name: &[u32]) {
        // Only names of declarations and their prefixes need reverse
        // lookups. Binder spellings remain available for diagnostics.
        let mut declared = vec![false; self.nodes.len()];
        for (i, &d) in by_name.iter().enumerate() {
            if d == NONE {
                continue;
            }
            let mut n = i;
            while n != 0 && !declared[n] {
                declared[n] = true;
                n = self.nodes[n].0 as usize
            }
        }
        self.ids.retain(|_, id| declared[*id as usize]);
        self.ids.shrink_to_fit();
    }
    pub fn lookup(&self, s: &str) -> Option<Name> {
        s.split('.').try_fold(0, |n, a| self.get(n, a))
    }
    pub fn atomic_text(&self, n: Name) -> Option<&str> {
        match self.nodes[n as usize] {
            (0, Part::Text(id)) => Some(&self.components[id as usize]),
            _ => None,
        }
    }
    pub fn display(&self, mut n: Name) -> String {
        let mut v = Vec::new();
        while n != 0 && v.len() < 128 {
            let Some(&(p, part)) = self.nodes.get(n as usize) else {
                return format!("<name {n}>");
            };
            match part {
                Part::Text(t) => v.push(self.components[t as usize].to_string()),
                Part::Num(t) => v.push(t.to_string()),
                Part::Large(t) => v.push(self.numbers[t as usize].to_string()),
            }
            n = p
        }
        v.reverse();
        v.join(".")
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Kind {
    Axiom,
    Def { rhs: E, height: u32 },
    Thm(E),
    Opaque(E),
    Ind(u32),
    Ctor(u32),
    Rec(u32),
    Quot(u8),
}
#[derive(Clone, Copy, Debug)]
pub struct Decl {
    pub name: Name,
    pub params: List,
    pub ty: E,
    pub kind: Kind,
    pub group: GroupId,
}
#[derive(Debug)]
pub struct Ind {
    pub params: u32,
    pub indices: u32,
    pub ctors: Vec<Name>,
    pub nested: u32,
    pub rec: bool,
    pub reflexive: bool,
}
#[derive(Debug)]
pub struct Ctor {
    pub induct: Name,
    pub idx: u32,
    pub params: u32,
    pub fields: u32,
}
#[derive(Clone, Copy, Debug)]
pub struct Rule {
    pub ctor: Name,
    pub fields: u32,
    pub rhs: E,
}
#[derive(Debug)]
pub struct Rec {
    pub params: u32,
    pub indices: u32,
    pub motives: u32,
    pub minors: u32,
    pub rules: Vec<Rule>,
    pub k: bool,
}
impl Rec {
    pub fn major(&self) -> usize {
        (self.params + self.indices + self.motives + self.minors) as usize
    }
}
#[derive(Clone, Copy, Debug)]
pub struct Group {
    pub first: u32,
    pub end: u32,
}

#[derive(Default)]
pub struct Program {
    pub(crate) names: Names,
    pub(crate) levels: Vec<Level>,
    pub(crate) lists: Lists,
    pub(crate) exprs: Vec<Expr>,
    // Mask of free de Bruijn slots (saturated) and universe dependence.
    pub(crate) uses: Vec<Uses>,
    pub(crate) level_open: Vec<bool>,
    pub(crate) lets: Vec<(E, E)>,
    pub(crate) projections: Vec<(Name, u32)>,
    pub(crate) big: Vec<BigUint>,
    pub(crate) strings: Vec<Box<str>>,
    pub(crate) groups: Vec<Group>,
    pub(crate) decls: Vec<Decl>,
    pub(crate) by_name: Vec<u32>,
    pub(crate) inds: Vec<Ind>,
    pub(crate) ctors: Vec<Ctor>,
    pub(crate) recs: Vec<Rec>,
}
impl Program {
    // Sufficient, deliberately incomplete test. A sort variable may be
    // instantiated at zero, so it must never authorize a data-only shortcut.
    pub(crate) fn returns_type(&self, ty: E) -> bool {
        let mut ty = self.expr(ty);
        while ty.tag() == PI {
            ty = self.expr(ty.b());
        }
        ty.tag() == SORT && matches!(self.levels[ty.b() as usize], Level::Succ(_))
    }
    pub fn declarations(&self) -> usize {
        self.decls.len()
    }
    pub fn expressions(&self) -> usize {
        self.exprs.len()
    }
    pub fn groups(&self) -> usize {
        self.groups.len()
    }
    pub(crate) fn expr(&self, id: E) -> Expr {
        self.exprs[id as usize]
    }
    #[inline]
    pub(crate) fn get(&self, name: Name) -> Option<Decl> {
        let i = *self.by_name.get(name as usize)?;
        self.decls.get(i as usize).copied()
    }
    pub(crate) fn ind(&self, n: Name) -> Option<&Ind> {
        if let Kind::Ind(i) = self.get(n)?.kind {
            Some(&self.inds[i as usize])
        } else {
            None
        }
    }
    pub(crate) fn ctor(&self, n: Name) -> Option<&Ctor> {
        if let Kind::Ctor(i) = self.get(n)?.kind {
            Some(&self.ctors[i as usize])
        } else {
            None
        }
    }
}
