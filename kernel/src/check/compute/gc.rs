//! Copying collector for the scalar machine. IDs in the source heap
//! are valid only for the current generation. Never rewrite a cache key
//! using a physical address or reuse an ID without tracing its value.
use super::*;

const COPIED_ALL: T = 1 << 31;

// Root identity is observable in the sharing tables. Preserve the
// roots themselves, but bypass completed thunks on internal edges.
fn link(src: &mut [Cell], dest: &mut Vec<Cell>, t: &mut T) {
    while *t != 0 && *t & KIND == 0 {
        if let Cell::Alias(x) = src[*t as usize] {
            *t = x
        } else {
            break;
        }
    }
    forward(src, dest, t);
}
fn forward(src: &mut [Cell], dest: &mut Vec<Cell>, t: &mut T) {
    if *t == 0 || *t & KIND != 0 {
        return;
    }
    let old = *t as usize;
    if let Cell::Moved(id) = src[old] {
        *t = id;
        return;
    }
    *t = dest.len() as T;
    dest.push(std::mem::replace(&mut src[old], Cell::Moved(*t)));
}

impl Machine<'_> {
    // The stored use mask is conservative for distant binders. Refine
    // it when possible, otherwise retain the whole environment.
    fn mask(&mut self, e: E, depth: u8) -> u32 {
        if self.p.uses[e as usize] & HIGH == 0 {
            return (self.p.uses[e as usize] & BVAR_MASK) as u32;
        }
        if depth == 0 {
            return u32::MAX;
        }
        if let Some(&m) = self.mask_cache.get(&e) {
            return m;
        }
        let x = self.p.expr(e);
        let (a, b) = (x.a(), x.b());
        let bound = |m: u32| if m == u32::MAX { m } else { m >> 1 };
        let r = match x.tag() {
            BVAR => {
                if b < 31 {
                    1 << b
                } else {
                    u32::MAX
                }
            }
            APP => self.mask(a, depth - 1) | self.mask(b, depth - 1),
            PROJ => self.mask(b, depth - 1),
            LAM | PI => self.mask(a, depth - 1) | bound(self.mask(b, depth - 1)),
            LET => {
                let (ty, arg) = self.p.lets[a as usize];
                self.mask(ty, depth - 1)
                    | self.mask(arg, depth - 1)
                    | bound(self.mask(b, depth - 1))
            }
            _ => 0,
        };
        self.mask_cache.insert(e, r);
        r
    }
    // One pass accumulates the union of demands. Each visiting closure
    // may fill in previously unused slots of the same tail. Only an
    // all-bits mask guarantees that the rest of the chain is complete.
    fn copy_env(old: &mut [Cell], dest: &mut Vec<Cell>, mut env: T, mut mask: u32) -> Option<T> {
        let mut prev = 0u32;
        let mut head = 0;
        while mask != 0 && env != 0 {
            let (mut x, p, id) = match old[env as usize] {
                Cell::Slot(x, p) => {
                    let id = dest.len() as u32;
                    dest.push(Cell::Slot(0, 0));
                    (x, p, id)
                }
                Cell::Evacuated(x, p, id) => (x, p, id),
                _ => return None,
            };
            let idx = id & !COPIED_ALL;
            if prev == 0 {
                head = idx;
            } else {
                let Cell::Slot(_, ref mut slot) = dest[prev as usize] else {
                    return None;
                };
                *slot = idx;
            }
            if id & COPIED_ALL != 0 {
                break;
            }
            old[env as usize] = Cell::Evacuated(
                x,
                p,
                if mask == u32::MAX {
                    id | COPIED_ALL
                } else {
                    id
                },
            );
            if mask & 1 != 0 {
                link(old, dest, &mut x);
                let Cell::Slot(ref mut v, _) = dest[idx as usize] else {
                    return None;
                };
                *v = x;
            }
            if mask != u32::MAX {
                mask >>= 1;
            }
            prev = idx;
            env = p;
        }
        Some(head)
    }
    #[cold]
    pub(super) fn collect(&mut self, control: &mut Control) -> Option<()> {
        // A deferred projection whose record was forced in the meantime
        // can now point at the field alone. Do this before moving any ID.
        if self.threshold > 1 << 20 {
            for i in 1..self.cells.len() {
                if let Cell::Proj(k, r) = self.cells[i]
                    && let Some(v) = self.project(self.deref(r), k)
                {
                    self.cells[i] = Cell::Alias(v)
                }
            }
        }
        self.weak.clear();
        self.lengths.clear();
        if self.big_bytes > 1 << 20 || self.threshold > 1 << 20 {
            self.captured.clear();
        }
        self.intern.clear();
        let mut live = Vec::with_capacity(self.threshold / 2);
        let mut big = Vec::new();
        let mut packed = Vec::new();
        let mut bytes = 0;
        let mut from = std::mem::take(&mut self.cells);
        let old = &mut from;
        live.push(Cell::Empty);
        match control {
            Atom(t) => forward(old, &mut live, t),
            Code(e, t) => *t = Self::copy_env(old, &mut live, *t, self.mask(*e, 128))?,
        }
        for t in &mut self.args {
            forward(old, &mut live, t)
        }
        for f in &mut self.frames {
            forward(old, &mut live, &mut f.update);
            if let Need::Observe(_, ref mut x, ref mut y) = f.need {
                forward(old, &mut live, x);
                forward(old, &mut live, y)
            }
            if let Need::Right(_, ref mut t)
            | Need::KRight(ref mut t)
            | Need::Length(ref mut t, _)
            | Need::FieldLeft(ref mut t) = f.need
            {
                forward(old, &mut live, t)
            }
        }
        forward(old, &mut live, &mut self.update);
        self.origins.clear();
        for (&e, t) in &mut self.closed {
            forward(old, &mut live, t);
            self.origins.insert(*t, e);
        }
        let mut cap = Map::default();
        for ((e, mut x), mut t) in self.captured.drain() {
            forward(old, &mut live, &mut x);
            forward(old, &mut live, &mut t);
            cap.insert((e, x), t);
        }
        self.captured = cap;
        let mut calls = Map::default();
        for ((k, mut x, mut y), mut v) in self.calls.drain() {
            forward(old, &mut live, &mut x);
            forward(old, &mut live, &mut y);
            forward(old, &mut live, &mut v);
            calls.insert((k, x, y), v);
        }
        self.calls = calls;
        let mut i = 1;
        while i < live.len() {
            let mut node = live[i];
            match &mut node {
                Cell::Apply2(f, a, b) => {
                    link(old, &mut live, f);
                    link(old, &mut live, a);
                    link(old, &mut live, b);
                }
                Cell::Slot(..) => {}
                Cell::App(x, y) => {
                    link(old, &mut live, x);
                    link(old, &mut live, y);
                }
                Cell::Thunk(e, x) => *x = Self::copy_env(old, &mut live, *x, self.mask(*e, 128))?,
                Cell::Lam(e, x) => {
                    let m = self.mask(*e, 128);
                    *x =
                        Self::copy_env(old, &mut live, *x, if m == u32::MAX { m } else { m >> 1 })?;
                }
                Cell::Proj(_, x) | Cell::Family(_, x) | Cell::Alias(x) => link(old, &mut live, x),
                Cell::Data(_, span) => {
                    let xs = span.slice(&self.packed);
                    span.start = packed.len() as u32;
                    for mut t in xs.iter().copied() {
                        link(old, &mut live, &mut t);
                        packed.push(t);
                    }
                }
                Cell::Big(k) if *k & ABS != 0 => {}
                Cell::Shifted(x, _) | Cell::Inverted(x, _) => link(old, &mut live, x),
                Cell::Big(k) => {
                    // Short arithmetic chains can allocate many megabytes
                    // between collections while retaining just a few operands.
                    let compact = (self.threshold > 1 << 20 || bytes >= 96 << 20)
                        && self.big_bytes + self.expanded.get() > 96 << 20;
                    let x = self.wide[*k as usize].take()?.pack(compact);
                    if let Some(h) = Self::fingerprint(&x) {
                        self.intern.insert(h, i as T);
                    }
                    bytes += x.bytes();
                    *k = big.len() as u32;
                    big.push(Some(x));
                }
                Cell::Wide(_) | Cell::Busy | Cell::Saved(_) | Cell::Power(_) | Cell::Ones(_) => {}
                Cell::Empty | Cell::Moved(_) | Cell::Evacuated(..) => return None,
            }
            live[i] = node;
            i += 1
        }
        // Charge the packed pool to the same budget as ordinary cells.
        let used = live.len() + packed.len().div_ceil(4);
        if used > 8_000_000 || bytes > 384 << 20 {
            if std::env::var_os("LECK_MACHINE_PROFILE").is_some() {
                let mut freq = Map::default();
                for c in &live {
                    let k = match *c {
                        Cell::Data(n, _) => {
                            format!("ctor:{}", self.p.names.display(n))
                        }
                        Cell::Thunk(e, _) => format!("thunk:{e}"),
                        Cell::Slot(..) => "slot".to_string(),
                        Cell::Alias(_) => "alias".to_string(),
                        _ => "other".to_string(),
                    };
                    *freq.entry(k).or_insert(0usize) += 1;
                }
                let mut counts: Vec<_> = freq.into_iter().collect();
                counts.sort_by_key(|x| std::cmp::Reverse(x.1));
                eprintln!("live {} {:?}", live.len(), &counts[..counts.len().min(20)]);
            }
            return None;
        }
        self.threshold = (used * 2).max(1 << 20);
        self.cells = live;
        self.packed = packed;
        self.wide = big;
        self.big_bytes = bytes;
        self.expanded.set(0);
        // A large live graph is expensive to evacuate. Leave room for
        // short-lived bitwise intermediates without raising the live limit.
        let headroom = if self.cells.len() > 1 << 20 { 192 } else { 80 };
        self.byte_target = (bytes * 2).max(bytes + (headroom << 20));
        self.gc_count += 1;
        Some(())
    }
}
