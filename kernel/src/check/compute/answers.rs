//! A recursive computation over a large natural often starts with a test
//! for zero. The input may still be a thunk on entry. Only look for an
//! answer once ordinary reduction has selected the branch.
use super::*;
use dashu_int::Word;

type Table = Map<Box<[Word]>, T>;

// No machine references: both the small argument and the result are
// immediate naturals. A collection can move or reclaim every input.
#[derive(Default)]
pub(super) struct Answers {
    tables: Map<(Name, T), Table>,
    entries: usize,
    bytes: usize,
}

impl Machine<'_> {
    // Borrow a complete dense number without forcing an expression,
    // inflating a compressed value or materializing a shifted view.
    fn ready_words(&self, y: T) -> Option<&[Word]> {
        let mut t = self.deref(y);
        if t & KIND == SYM {
            let name = t & ID;
            let d = self.p.get(name)?;
            let Kind::Def { rhs, .. } = d.kind else {
                return None;
            };
            if d.params != 0
                || self.p.by_name[name as usize] >= self.limit
                || self.p.uses[rhs as usize] != 0
            {
                return None;
            }
            t = self.deref(*self.closed.get(&rhs)?);
        }
        if t & KIND != 0 {
            return None;
        }
        let words = match self.cells[t as usize] {
            Cell::Big(i) if i & ABS != 0 => self.p.big[(i & !ABS) as usize].ready()?.as_words(),
            Cell::Big(i) => self.wide[i as usize].as_ref()?.dense()?.as_words(),
            Cell::Saved(i) => self.saved[i as usize].as_words(),
            _ => return None,
        };
        (64..=128 * 1024)
            .contains(&size_of_val(words))
            .then_some(words)
    }

    pub(super) fn remember_answer(&mut self, name: Name, x: T, y: T, value: T) {
        let x = self.deref(x);
        if x & KIND != NUM || value & KIND != NUM || y == 0 {
            return;
        }
        let key = (name, x);
        let Some(words) = self.ready_words(y) else {
            return;
        };
        if let Some(cache) = self.answers.as_deref()
            && (cache.entries >= 2048
                || cache.bytes + size_of_val(words) > 1 << 20
                || cache
                    .tables
                    .get(&key)
                    .is_some_and(|t| t.contains_key(words)))
        {
            return;
        }
        let words: Box<[Word]> = words.into();
        let cache = self.answers.get_or_insert_with(Default::default);
        cache.bytes += size_of_val(&*words);
        cache.entries += 1;
        cache.tables.entry(key).or_default().insert(words, value);
    }

    // Discard only the pending branch of this exact, fully applied call.
    // A pending thunk update, a projection or any other continuation must
    // finish normally. A hash collision cannot substitute a different input.
    pub(super) fn branch_answer(&self) -> Option<T> {
        let cache = self.answers.as_ref()?;
        let frame = self.frames.last()?;
        if self.update != 0 || frame.base != self.base {
            return None;
        }
        let Need::Observe(name, x, y) = frame.need else {
            return None;
        };
        let table = cache.tables.get(&(name, self.deref(x)))?;
        table.get(self.ready_words(y)?).copied()
    }
}
