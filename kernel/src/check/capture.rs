//! A closure needs just the free de Bruijn slots of its body, in their
//! original positions. The decoder already answers this for short scopes.
//! For more distant slots, compute the exact set on the shared syntax DAG.
use super::*;

/// A nonempty word of a sparse bit set. A distant index occupies one word,
/// even if it turns out to be outside the environment.
#[derive(Clone, Copy)]
struct Word {
    base: u32,
    bits: u32,
}

type Mask = SmallVec<[Word; 2]>;

impl Word {
    fn singleton(slot: u32) -> Self {
        let bit = slot % u32::BITS;
        Self {
            base: slot - bit,
            bits: 1 << bit,
        }
    }

    fn low(uses: Uses) -> Self {
        Self {
            base: 0,
            bits: u32::from(uses & BVAR_MASK),
        }
    }

    fn slots(mut self) -> impl Iterator<Item = usize> {
        std::iter::from_fn(move || {
            if self.bits == 0 {
                return None;
            }
            let i = self.base + self.bits.trailing_zeros();
            self.bits &= self.bits - 1;
            Some(i as usize)
        })
    }
}

#[derive(Default)]
pub(super) struct Slots {
    masks: Map<E, Mask>,
}

#[derive(Default)]
pub(super) struct Captures {
    free: Slots,
    slots: Vec<V>,
}

impl Captures {
    pub(super) fn clear(&mut self) {
        self.free.masks.clear();
        self.slots.clear();
    }
}

impl Slots {
    // The index of each occupied slot, in de Bruijn order. Do not treat
    // HIGH as a slot number: it stands for *all* more distant variables.
    pub(super) fn indices(&mut self, p: &Program, e: E) -> impl Iterator<Item = usize> + '_ {
        let uses = p.uses[e as usize];
        let (low, rest): (_, &[Word]) = if uses & HIGH == 0 {
            (Some(Word::low(uses)), &[])
        } else {
            if !self.masks.contains_key(&e) {
                self.resolve(p, e);
            }
            (None, &self.masks[&e])
        };
        low.into_iter()
            .chain(rest.iter().copied())
            .flat_map(Word::slots)
    }

    // Children are already decoded, but expression IDs need not be dense or
    // topologically numbered. Resolve dependencies before visiting a parent.
    fn resolve(&mut self, p: &Program, root: E) {
        let mut pending = SmallVec::<[E; 32]>::new();
        pending.push(root);
        while let Some(&e) = pending.last() {
            let node = p.expr(e);
            let (a, b) = (node.a(), node.b());
            // Only a binder's body sees the newly bound variable.
            let children: &[(E, bool)] = match node.tag() {
                APP => &[(a, false), (b, false)],
                PI | LAM => &[(a, false), (b, true)],
                PROJ => &[(b, false)],
                LET => {
                    let (ty, value) = p.lets[a as usize];
                    &[(ty, false), (value, false), (b, true)]
                }
                BVAR => &[],
                _ => unreachable!("only open terms can have distant slots"),
            };
            if let Some(&(child, _)) = children.iter().find(|&&(child, _)| {
                p.uses[child as usize] & HIGH != 0 && !self.masks.contains_key(&child)
            }) {
                pending.push(child);
                continue;
            }

            let mut mask = Mask::new();
            if node.tag() == BVAR {
                mask.push(Word::singleton(b));
            }
            for &(child, bind) in children {
                let uses = p.uses[child as usize];
                let short = [Word::low(uses)];
                let words: &[Word] = if uses & HIGH == 0 {
                    &short
                } else {
                    &self.masks[&child]
                };
                for &Word { base, bits } in words {
                    // Exiting a binder drops slot zero and shifts all others
                    // down one, including a carry across an empty word.
                    if bind && base != 0 && bits & 1 != 0 {
                        mask.push(Word::singleton(base - 1));
                    }
                    let bits = bits >> u32::from(bind);
                    if bits != 0 {
                        mask.push(Word { base, bits });
                    }
                }
            }
            mask.sort_unstable_by_key(|w| w.base);
            mask.dedup_by(|later, earlier| {
                if earlier.base != later.base {
                    return false;
                }
                earlier.bits |= later.bits;
                true
            });
            self.masks.insert(e, mask);
            pending.pop();
        }
    }
}

impl Check<'_> {
    pub(super) fn capture(&mut self, e: E, env: Env) -> R<Scope> {
        if env == 0 {
            return Ok(Scope(e, 0));
        }
        let needs = self.p.uses[e as usize];
        let top = self.h.env[env as usize];
        let sub = if needs & OPEN_LEVELS != 0 { top.sub } else { 0 };
        let root = self.h.roots[sub as usize];
        if top.slot == 0 || needs & BVAR_MASK < 2 {
            return Ok(Scope(e, root));
        }
        let captures = &mut self.h.captures;
        let xs = &mut captures.slots;
        xs.clear();
        let mut scope = root;
        let mut old = env;
        let mut last = 0;
        // Slot zero belongs to the binder being built. Slot i > 0
        // corresponds to position i - 1 in the surrounding environment.
        for i in captures.free.indices(self.p, e) {
            while xs.len() < i {
                let row = self.h.env[old as usize];
                require!(row.slot != 0, "escaping bound variable");
                let slot = if xs.len() + 1 == i { row.slot } else { 1 };
                xs.push(slot);
                old = row.jump[1];
                if slot != row.slot {
                    last = xs.len();
                    scope = old;
                }
            }
        }
        // Reuse the unchanged outer suffix, including its universe substitution.
        if old != root {
            last = xs.len();
            scope = root;
        } else if last == 0 {
            return Ok(Scope(e, env));
        }
        for i in (0..last).rev() {
            scope = self.push(scope, self.h.captures.slots[i]);
        }
        Ok(Scope(e, scope))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capture_shares_only_when_the_observed_slots_agree() {
        for n in [14, 31, 32, 63, 64, 127, 128, 351, 512, 1025, 4096] {
            let mut p = Program::default();
            p.exprs.extend([
                Expr::new(BVAR, 0, n),
                Expr::new(BVAR, 0, 1),
                Expr::new(APP, 0, 1),
            ]);
            p.uses.extend([HIGH, 2, HIGH | 2]);
            let naturals = compute::Naturals::default();
            let mut c = Check::for_test(&p, &naturals);
            let a = c.v(Small(11));
            let b = c.v(Small(12));
            let arg = c.v(Small(13));
            let mut close = |far, unused, near| {
                let mut env = c.push(0, far);
                for _ in 2..n {
                    env = c.push(env, unused);
                }
                env = c.push(env, near);
                let s = c.capture(2, env).unwrap();
                let v = c.inst(s, arg).unwrap();
                assert_eq!(c.head(v), far);
                assert_eq!(c.slice(v), &[near]);
                s
            };
            let s = close(a, a, b);
            assert_eq!(s, close(a, b, b), "unused slot at depth {n}");
            assert_ne!(s, close(b, a, b));
            assert_ne!(s, close(a, a, a));
        }
    }

    #[test]
    fn deep_shared_bodies_do_not_keep_unrelated_bindings() {
        let mut p = Program::default();
        p.exprs.push(Expr::new(BVAR, 0, 24));
        p.uses.push(HIGH);
        // The expression graph is linear even though its tree is exponential.
        for i in 0..8192 {
            p.exprs.push(Expr::new(APP, i, i));
            p.uses.push(HIGH);
        }
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let a = c.v(Small(5));
        let b = c.v(Small(7));
        let mut env = c.push(0, a);
        for _ in 1..23 {
            env = c.push(env, a);
        }
        let left = c.push(env, a);
        let right = c.push(env, b);
        let s = c.capture(8192, left).unwrap();
        assert_eq!(s, c.capture(8192, right).unwrap());
        assert_eq!(c.slot(s.1, 23).unwrap(), a);
    }

    #[test]
    fn each_binder_shifts_only_its_body_across_word_boundaries() {
        let mut p = Program::default();
        // The let type and value are outside the let binder. Its projected
        // body goes under three binders, with two occurrences in one word.
        p.lets.push((0, 1));
        p.exprs.extend([
            Expr::new(BVAR, 0, 96),
            Expr::new(BVAR, 0, 65),
            Expr::new(BVAR, 0, 32),
            Expr::new(BVAR, 0, 33),
            Expr::new(APP, 2, 3),
            Expr::new(PROJ, 0, 4),
            Expr::new(BVAR, 0, 2),
            Expr::new(LAM, 6, 5),
            Expr::new(PI, 2, 7),
            Expr::new(LET, 0, 8),
        ]);
        p.uses.extend([
            HIGH,
            HIGH,
            HIGH,
            HIGH,
            HIGH,
            HIGH,
            4,
            HIGH | 4,
            HIGH | 2,
            HIGH | 1,
        ]);
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let a = c.v(Small(12));
        let mut env = 0;
        for _ in 0..100 {
            env = c.push(env, a);
        }
        let s = c.capture(9, env).unwrap();
        for i in 1..=96 {
            let expected = if [29, 30, 31, 65, 96].contains(&i) {
                a
            } else {
                1
            };
            assert_eq!(c.slot(s.1, i - 1).unwrap(), expected, "slot {i}");
        }
        assert!(c.slot(s.1, 96).is_err());
    }

    #[test]
    fn sharing_a_mask_never_shares_its_universe_substitution() {
        let mut p = Program::default();
        p.levels.extend([Level::Zero, Level::Param(1)]);
        p.lists.intern(&[]);
        let params = p.lists.intern(&[1]);
        p.exprs.extend([
            Expr::new(BVAR, 0, 352),
            Expr::new(SORT, 0, 1),
            Expr::new(APP, 0, 1),
        ]);
        p.uses.extend([HIGH, OPEN_LEVELS, OPEN_LEVELS | HIGH]);
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let f = c.v(Small(12));
        let arg = c.v(Small(13));
        for u in [0, 1, 0] {
            let us = c.h.levels.lists.intern(&[u]);
            let mut env = c.root(params, us);
            for _ in 0..352 {
                env = c.push(env, f);
            }
            let s = c.capture(2, env).unwrap();
            let v = c.inst(s, arg).unwrap();
            assert_eq!(c.head(v), f);
            assert_eq!(c.node(c.slice(v)[0]), Sort(u));
        }
    }

    #[test]
    fn distant_loose_variable_fails_without_allocating_the_gap() {
        let mut p = Program::default();
        p.exprs.push(Expr::new(BVAR, 0, u32::MAX));
        p.uses.push(HIGH);
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let env = c.push(0, 1);
        assert!(c.capture(0, env).is_err());
        assert_eq!(c.h.captures.free.masks[&0].len(), 1);
        assert!(c.h.captures.slots.len() <= 1);
    }
}
