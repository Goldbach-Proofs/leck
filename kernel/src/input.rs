//! Streaming decoder for lean4export. Common expression records have an exact,
//! allocation-free spelling. Other spellings go through the same checked writer.
use crate::{Error, R, literal::Literal, syntax::*};
use dashu_int::UBig as BigUint;
use serde_json::Value as Json;
use std::io::{BufRead, BufReader, Read};
use std::path::Path;
mod json;
#[cfg(test)]
mod tests;
#[cfg(feature = "worker")]
pub(crate) mod wire;

fn field<'a>(x: &'a Json, key: &str) -> R<&'a Json> {
    x.get(key)
        .ok_or_else(|| Error::invalid(format!("missing field {key}")))
}
fn num(x: &Json) -> R<u32> {
    x.as_u64()
        .and_then(|x| u32::try_from(x).ok())
        .ok_or_else(|| Error::invalid("expected an unsigned index"))
}
fn get(x: &Json, k: &str) -> R<u32> {
    num(field(x, k)?)
}
fn flag(x: &Json, k: &str) -> R<bool> {
    field(x, k)?
        .as_bool()
        .ok_or_else(|| Error::invalid(format!("invalid {k}")))
}
fn items<'a>(x: &'a Json, k: &str) -> R<&'a [Json]> {
    field(x, k)?
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| Error::invalid(format!("expected a list at {k}")))
}
fn numbers(x: &Json, k: &str) -> R<Vec<u32>> {
    items(x, k)?.iter().map(num).collect()
}
fn count(x: &Json, k: &str) -> R<u32> {
    let n = get(x, k)?;
    if n >= 1 << 22 {
        return Err(Error::unsupported(format!("excessive {k}")));
    }
    Ok(n)
}
fn grow<T: Clone>(v: &mut Vec<T>, i: u32, missing: T) -> R<()> {
    if i >= MAX || i as usize > v.len() + 1_000_000 {
        return Err(Error::unsupported("index too large"));
    }
    if i as usize >= v.len() {
        v.resize(i as usize + 1, missing)
    }
    Ok(())
}

struct Reader {
    p: Program,
    meta: bool,
    #[cfg(test)]
    slow_lines: usize,
    // Until the first gap, exprs and uses have identical dense indices.
    // Once a gap appears we always check the expression for a hole.
    sparse_exprs: bool,
    // Different record IDs can denote one structural Lean name. Keep the
    // first ID as representative, including for prefixes of later names.
    aliases: rustc_hash::FxHashMap<Name, Name>,
    level_depth: Vec<u16>,
    level_open: Vec<bool>,
}

impl Reader {
    fn new() -> Self {
        let mut p = Program::default();
        p.names.nodes.push((0, Part::Num(0)));
        p.by_name.push(NONE);
        p.levels.push(Level::Zero);
        p.level_nonzero.push(false);
        p.lists.intern(&[]);
        Self {
            p,
            meta: false,
            #[cfg(test)]
            slow_lines: 0,
            sparse_exprs: false,
            aliases: Default::default(),
            level_depth: vec![0],
            level_open: vec![false],
        }
    }
    fn name(&self, n: Name) -> R<Name> {
        require!(
            n != 0 && matches!(self.p.names.nodes.get(n as usize),Some((p,_)) if *p!=NONE),
            "undefined name #{n}"
        );
        Ok(if self.aliases.is_empty() {
            n
        } else {
            *self.aliases.get(&n).unwrap_or(&n)
        })
    }

    fn names(&self, x: &Json, k: &str) -> R<Vec<Name>> {
        items(x, k)?.iter().map(|v| self.name(num(v)?)).collect()
    }
    // Binder spellings are erased by conversion. Validate their references
    // before erasing them. Only binders may use the anonymous name (0).
    #[inline]
    fn binder(&self, name: Name) -> R<()> {
        if name != 0 {
            self.name(name)?;
        }
        Ok(())
    }
    fn level(&self, n: U) -> R<U> {
        require!(
            !matches!(self.p.levels.get(n as usize), None | Some(Level::Absent)),
            "undefined level #{n}"
        );
        Ok(n)
    }
    #[inline]
    fn expr(&self, n: E) -> R<E> {
        require!(
            (n as usize) < self.p.exprs.len()
                && (!self.sparse_exprs || self.p.exprs[n as usize] != Expr::BAD),
            "undefined expression #{n}"
        );
        Ok(n)
    }
    #[inline(always)]
    fn add_expr(&mut self, i: u32, x: Expr) -> R<()> {
        let join = |a: Uses, b: Uses| a | b;
        let bind = |v: Uses| (v & (OPEN_LEVELS | HIGH)) | ((v & BVAR_MASK) >> 1);
        let usage = |v: E| self.p.uses[v as usize];
        let (a, b) = (x.a(), x.b());
        let usage = match x.tag() {
            APP => join(usage(a), usage(b)),
            PI | LAM => join(usage(a), bind(usage(b))),
            LET => {
                let (ty, arg) = self.p.lets[a as usize];
                join(join(usage(ty), usage(arg)), bind(usage(b)))
            }
            PROJ => usage(b),
            BVAR => {
                if b < Uses::BITS - 2 {
                    1 << b
                } else {
                    HIGH
                }
            }
            CONST => {
                Uses::from(
                    self.p
                        .lists
                        .get(b)
                        .iter()
                        .any(|&l| self.level_open[l as usize]),
                ) * OPEN_LEVELS
            }
            SORT => Uses::from(self.level_open[b as usize]) * OPEN_LEVELS,
            _ => 0,
        };
        if i as usize == self.p.exprs.len() && i < MAX {
            self.p.uses.push(usage);
            self.p.exprs.push(x);
        } else {
            self.sparse_exprs = true;
            grow(&mut self.p.uses, i, 0)?;
            self.p.uses[i as usize] = usage;
            grow(&mut self.p.exprs, i, Expr::BAD)?;
            require!(
                self.p.exprs[i as usize] == Expr::BAD,
                "duplicate expression #{i}"
            );
            self.p.exprs[i as usize] = x;
        }
        Ok(())
    }
    fn name_record(&mut self, o: &Json, i: u32) -> R<()> {
        let (pre, part) = if let Some(s) = o.get("str") {
            (
                get(s, "pre")?,
                self.p.names.text(
                    field(s, "str")?
                        .as_str()
                        .ok_or_else(|| Error::invalid("bad name component"))?,
                ),
            )
        } else {
            let s = field(o, "num")?;
            (
                get(s, "pre")?,
                self.p.names.num(
                    field(s, "i")?
                        .as_u64()
                        .ok_or_else(|| Error::invalid("bad numerical name"))?,
                ),
            )
        };
        self.add_name(i, pre, part)
    }
    fn add_name(&mut self, i: u32, pre: Name, part: Part) -> R<()> {
        let pre = if pre == 0 { 0 } else { self.name(pre)? };
        let names = &mut self.p.names;
        grow(&mut names.nodes, i, (NONE, Part::Num(0)))?;
        require!(
            names.nodes[i as usize].0 == NONE,
            "duplicate name index {i}"
        );
        let canonical = *names.ids.entry((pre, part)).or_insert(i);
        if canonical != i {
            self.aliases.insert(i, canonical);
        }
        names.nodes[i as usize] = (pre, part);
        if self.p.by_name.len() <= i as usize {
            self.p.by_name.resize(i as usize + 1, NONE)
        }
        Ok(())
    }
    fn level_record(&mut self, o: &Json, i: u32) -> R<()> {
        let l = if let Some(a) = o.get("param") {
            Level::Param(self.name(num(a)?)?)
        } else if let Some(a) = o.get("succ") {
            Level::Succ(self.level(num(a)?)?)
        } else {
            let args = items(
                o,
                if o.get("max").is_some() {
                    "max"
                } else {
                    "imax"
                },
            )?;
            require!(args.len() == 2, "bad level pair");
            let a = self.level(num(&args[0])?)?;
            let b = self.level(num(&args[1])?)?;
            if o.get("max").is_some() {
                Level::Max(a, b)
            } else {
                Level::IMax(a, b)
            }
        };
        self.add_level(i, l)
    }
    fn add_level(&mut self, i: U, l: Level) -> R<()> {
        let child = |n: U| self.level_depth[n as usize];
        let depth = match l {
            Level::Param(_) => 1,
            Level::Succ(a) => child(a) + 1,
            Level::Max(a, b) | Level::IMax(a, b) => child(a).max(child(b)) + 1,
            _ => invalid!("unexpected level"),
        };
        if depth > 4096 {
            return Err(Error::unsupported("universe input depth"));
        }
        grow(&mut self.level_depth, i, 0)?;
        self.level_depth[i as usize] = depth;
        grow(&mut self.p.levels, i, Level::Absent)?;
        require!(
            self.p.levels[i as usize] == Level::Absent,
            "duplicate level #{i}"
        );
        let open = match l {
            Level::Param(_) => true,
            Level::Succ(x) => self.level_open[x as usize],
            Level::Max(x, y) | Level::IMax(x, y) => {
                self.level_open[x as usize] || self.level_open[y as usize]
            }
            _ => false,
        };
        grow(&mut self.level_open, i, false)?;
        self.level_open[i as usize] = open;
        // Compute on the input DAG once. Even a small level can represent
        // an exponentially large tree of shared maxima.
        let nz = |n: U| self.p.level_nonzero[n as usize];
        let nonzero = match l {
            Level::Succ(_) => true,
            Level::Max(x, y) => nz(x) || nz(y),
            Level::IMax(_, y) => nz(y),
            _ => false,
        };
        grow(&mut self.p.level_nonzero, i, false)?;
        self.p.level_nonzero[i as usize] = nonzero;
        self.p.levels[i as usize] = l;
        Ok(())
    }
    fn slow_expr(&mut self, o: &Json, i: u32) -> R<()> {
        let x = if let Some(a) = o.get("app") {
            Expr::new(APP, self.expr(get(a, "fn")?)?, self.expr(get(a, "arg")?)?)
        } else if let Some(b) = o.get("bvar") {
            Expr::new(BVAR, 0, num(b)?)
        } else if let Some(b) = o.get("sort") {
            Expr::new(SORT, 0, self.level(num(b)?)?)
        } else if let Some(c) = o.get("const") {
            let name = self.name(get(c, "name")?)?;
            let us = numbers(c, "us")?;
            for &u in &us {
                self.level(u)?;
            }
            Expr::new(CONST, name, self.p.lists.intern(&us))
        } else if let Some(n) = o.get("natVal") {
            let s = n.as_str().ok_or_else(|| Error::invalid("bad Nat"))?;
            require!(
                !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()),
                "invalid natural literal"
            );
            if let Ok(k) = s.parse::<u32>() {
                Expr::new(NAT, 0, k)
            } else {
                if s.len() > 10000000 {
                    return Err(Error::unsupported("natural literal too large"));
                }
                let n = s
                    .parse::<BigUint>()
                    .map_err(|_| Error::invalid("bad Nat"))?;
                let j = self.p.big.len() as u32;
                self.p.big.push(Literal::Inline(n));
                Expr::new(NAT, 1, j)
            }
        } else if let Some(s) = o.get("strVal") {
            let j = self.p.strings.len() as u32;
            self.p.strings.push(
                s.as_str()
                    .ok_or_else(|| Error::invalid("bad String"))?
                    .into(),
            );
            Expr::new(STR, 0, j)
        } else if let Some(m) = o.get("mdata") {
            // lean4export --export-mdata. The data has no effect on
            // conversion but its operand is still an ordinary expression.
            require!(field(m, "data")?.is_object(), "invalid metadata");
            let source = self.expr(get(m, "expr")?)?;
            self.p.exprs[source as usize]
        } else if let Some(q) = o.get("proj") {
            let n = self.name(get(q, "typeName")?)?;
            let j = self.p.projections.len() as u32;
            self.p.projections.push((n, get(q, "idx")?));
            Expr::new(PROJ, j, self.expr(get(q, "struct")?)?)
        } else {
            let (tag, b) = if let Some(l) = o.get("lam") {
                (LAM, l)
            } else if let Some(p) = o.get("forallE") {
                (PI, p)
            } else if let Some(l) = o.get("letE") {
                (LET, l)
            } else {
                return Err(Error::unsupported("unknown expression"));
            };
            self.binder(get(b, "name")?)?;
            if tag == LET {
                flag(b, "nondep")?;
            } else {
                require!(
                    matches!(
                        field(b, "binderInfo")?.as_str(),
                        Some("default" | "implicit" | "instImplicit" | "strictImplicit")
                    ),
                    "invalid binder information"
                );
            }
            let d = self.expr(get(b, "type")?)?;
            let body = self.expr(get(b, "body")?)?;
            if tag == LET {
                let v = self.expr(get(b, "value")?)?;
                let j = self.p.lets.len() as u32;
                self.p.lets.push((d, v));
                Expr::new(LET, j, body)
            } else {
                Expr::new(tag, d, body)
            }
        };
        self.add_expr(i, x)
    }
    fn head(&mut self, x: &Json, kind: Kind) -> R<()> {
        let params = self.names(x, "levelParams")?;
        let name = self.name(get(x, "name")?)?;
        if matches!(kind, Kind::Def { .. } | Kind::Thm(_) | Kind::Opaque(_)) {
            // The compact path matches exactly [name]. Validate references
            // on the fallback path, including mutual declaration metadata.
            let all = self.names(x, "all")?;
            require!(all.contains(&name), "declaration missing from its group");
            let mut seen = rustc_hash::FxHashSet::default();
            require!(
                all.iter().all(|n| seen.insert(*n)),
                "duplicate declaration in group"
            );
        }
        self.declare(name, &params, get(x, "type")?, kind)
    }
    fn declare(&mut self, name: Name, params: &[Name], ty: E, kind: Kind) -> R<()> {
        let name = self.name(name)?;
        for (i, &n) in params.iter().enumerate() {
            require!(self.name(n)? == n, "noncanonical universe parameter");
            require!(!params[..i].contains(&n), "duplicate universe parameter");
        }
        let ty = self.expr(ty)?;
        require!(
            self.p.by_name[name as usize] == NONE,
            "duplicate declaration {}",
            self.p.names.display(name)
        );
        self.p.by_name[name as usize] = self.p.decls.len() as u32;
        let params = self.p.lists.intern(params);
        self.p.decls.push(Decl {
            name,
            params,
            ty,
            kind,
            group: self.p.groups.len() as u32,
        });
        Ok(())
    }
    fn inductive(&mut self, x: &Json) -> R<()> {
        let types = items(x, "types")?;
        let names = types
            .iter()
            .map(|t| self.name(get(t, "name")?))
            .collect::<R<Vec<_>>>()?;
        require!(!types.is_empty(), "empty inductive group");
        for t in types {
            require!(
                self.names(t, "all")? == names,
                "inductive group members disagree"
            );
            require!(!flag(t, "isUnsafe")?, "unsafe inductive");
            if t.get("isK").is_some() {
                return Err(Error::unsupported("new inductive flags"));
            }
            let info = Ind {
                params: count(t, "numParams")?,
                indices: count(t, "numIndices")?,
                ctors: self.names(t, "ctors")?,
                nested: count(t, "numNested")?,
                rec: flag(t, "isRec")?,
                reflexive: flag(t, "isReflexive")?,
            };
            self.head(t, Kind::Ind(self.p.inds.len() as u32))?;
            self.p.inds.push(info);
        }
        for c in items(x, "ctors")? {
            require!(!flag(c, "isUnsafe")?, "unsafe constructor");
            let info = Ctor {
                induct: self.name(get(c, "induct")?)?,
                idx: get(c, "cidx")?,
                params: count(c, "numParams")?,
                fields: count(c, "numFields")?,
            };
            self.head(c, Kind::Ctor(self.p.ctors.len() as u32))?;
            self.p.ctors.push(info);
        }
        for r in items(x, "recs")? {
            require!(
                self.names(r, "all")? == names,
                "recursor group members disagree"
            );
            require!(!flag(r, "isUnsafe")?, "unsafe recursor");
            let mut rules = Vec::new();
            for t in items(r, "rules")? {
                rules.push(Rule {
                    ctor: self.name(get(t, "ctor")?)?,
                    fields: count(t, "nfields")?,
                    rhs: self.expr(get(t, "rhs")?)?,
                });
            }
            let info = Rec {
                params: count(r, "numParams")?,
                indices: count(r, "numIndices")?,
                motives: count(r, "numMotives")?,
                minors: count(r, "numMinors")?,
                rules,
                k: flag(r, "k")?,
            };
            self.head(r, Kind::Rec(self.p.recs.len() as u32))?;
            self.p.recs.push(info);
        }
        Ok(())
    }
    fn slow_line(&mut self, line: &[u8]) -> R<()> {
        #[cfg(test)]
        {
            self.slow_lines += 1;
        }
        let json::Record(o) = serde_json::from_slice(line)
            .map_err(|e| Error::invalid(format!("invalid JSON: {e}")))?;
        let Some(obj) = o.as_object() else {
            invalid!("expected an export object")
        };
        let node = o.get("ie").is_some() || o.get("in").is_some() || o.get("il").is_some();
        require!(obj.len() == 1 + usize::from(node), "ambiguous record");
        if let Some(m) = o.get("meta") {
            require!(!self.meta && self.p.decls.is_empty(), "unexpected header");
            if m["format"]["version"] != "3.1.0" {
                return Err(Error::unsupported("expected lean4export 3.1.0"));
            }
            self.meta = true;
            return Ok(());
        }
        require!(self.meta, "expected export metadata");
        require!(
            ["in", "il", "ie"]
                .iter()
                .filter(|&&k| o.get(k).is_some())
                .count()
                <= 1,
            "ambiguous index tag"
        );
        if let Some(i) = o.get("ie") {
            return self.slow_expr(&o, num(i)?);
        }
        if let Some(i) = o.get("in") {
            return self.name_record(&o, num(i)?);
        }
        if let Some(i) = o.get("il") {
            return self.level_record(&o, num(i)?);
        }
        let first = self.p.decls.len() as u32;
        if let Some(x) = o.get("inductive") {
            self.inductive(x)?
        } else if let Some(x) = o.get("quot") {
            let kind = match field(x, "kind")?.as_str() {
                Some("type") => 0,
                Some("ctor") => 1,
                Some("lift") => 2,
                Some("ind") => 3,
                _ => invalid!("bad quotient kind"),
            };
            self.head(x, Kind::Quot(kind))?;
        } else if let Some(x) = o.get("axiom") {
            require!(!flag(x, "isUnsafe")?, "unsafe axiom");
            self.head(x, Kind::Axiom)?
        } else if let Some(x) = o.get("def") {
            require!(x["safety"] == "safe", "unsafe or partial definition");
            let hint = field(x, "hints")?;
            let height = match hint.as_str() {
                Some("opaque") => 0,
                Some("abbrev") => u32::MAX,
                _ => get(hint, "regular")?,
            };
            self.head(
                x,
                Kind::Def {
                    rhs: self.expr(get(x, "value")?)?,
                    height,
                },
            )?
        } else if let Some(x) = o.get("opaque") {
            require!(!flag(x, "isUnsafe")?, "unsafe opaque");
            self.head(x, Kind::Opaque(self.expr(get(x, "value")?)?))?
        } else if let Some(x) = o.get("thm") {
            self.head(x, Kind::Thm(self.expr(get(x, "value")?)?))?
        } else {
            return Err(Error::unsupported("unknown export record"));
        }
        self.p.groups.push(Group {
            first,
            end: self.p.decls.len() as u32,
        });
        Ok(())
    }
    // The exporter emits keys in a fixed order. These cases replace JSON
    // allocation only. They use the same checked indices and constructors.
    fn compact_decl(&mut self, s: &[u8]) -> Option<R<()>> {
        let (first, mut p) = if let Some(mut p) = s.strip_prefix(br#"{"thm":{"all":["#) {
            let n = dec(&mut p)?;
            ((n, None), p)
        } else {
            let mut p = s.strip_prefix(br#"{"def":{"all":["#)?;
            let n = dec(&mut p)?;
            let mut p = p.strip_prefix(br#"],"hints":"#)?;
            let h = if let Some(mut r) = p.strip_prefix(br#"{"regular":"#) {
                let h = dec(&mut r)?;
                p = r.strip_prefix(b"}")?;
                h
            } else {
                p = p.strip_prefix(br#""abbrev""#)?;
                u32::MAX
            };
            ((n, Some(h)), p)
        };
        let (n, h) = first;
        if h.is_none() {
            p = p.strip_prefix(b"]")?
        }
        let mut p = p.strip_prefix(br#","levelParams":["#)?;
        let mut params = smallvec::SmallVec::<[Name; 6]>::new();
        if p.first() != Some(&b']') {
            loop {
                params.push(self.name(dec(&mut p)?).ok()?);
                if p.first() != Some(&b',') {
                    break;
                }
                p = &p[1..];
            }
        }
        let mut p = p.strip_prefix(br#"],"name":"#)?;
        let name = dec(&mut p)?;
        if n != name {
            return None;
        }
        if h.is_some() {
            p = p.strip_prefix(br#","safety":"safe""#)?
        }
        let mut p = p.strip_prefix(br#","type":"#)?;
        let ty = dec(&mut p)?;
        let mut p = p.strip_prefix(br#","value":"#)?;
        let rhs = dec(&mut p)?;
        if p != b"}}" {
            return None;
        }
        Some((|| {
            self.expr(rhs)?;
            let first = self.p.decls.len() as u32;
            let kind = if let Some(height) = h {
                Kind::Def { rhs, height }
            } else {
                Kind::Thm(rhs)
            };
            self.declare(name, &params, ty, kind)?;
            self.p.groups.push(Group {
                first,
                end: first + 1,
            });
            Ok(())
        })())
    }
    fn compact(&mut self, s: &[u8]) -> Option<R<()>> {
        if let Some(mut p) = s.strip_prefix(br#"{"const":{"name":"#) {
            let name = dec(&mut p)?;
            let mut p = p.strip_prefix(br#","us":["#)?;
            let mut us = smallvec::SmallVec::<[u32; 4]>::new();
            if p.first() != Some(&b']') {
                loop {
                    us.push(dec(&mut p)?);
                    if p.first() != Some(&b',') {
                        break;
                    }
                    p = &p[1..];
                }
            }
            let mut p = p.strip_prefix(br#"]},"ie":"#)?;
            let id = dec(&mut p)?;
            if p != b"}" {
                return None;
            }
            return Some((|| {
                let name = self.name(name)?;
                for &l in &us {
                    self.level(l)?;
                }
                let idx = self.p.lists.intern(&us);
                self.add_expr(id, Expr::new(CONST, name, idx))
            })());
        }
        if let Some(mut p) = s.strip_prefix(br#"{"in":"#) {
            let id = dec(&mut p)?;
            if let Some(mut q) = p.strip_prefix(br#","str":{"pre":"#) {
                let pre = dec(&mut q)?;
                let text = q.strip_prefix(br#","str":""#)?.strip_suffix(br#""}}"#)?;
                if text.iter().any(|&x| x < 32 || x == b'"' || x == b'\\') {
                    return None;
                }
                let part = self.p.names.text(std::str::from_utf8(text).ok()?);
                return Some(self.add_name(id, pre, part));
            }
            let mut q = p.strip_prefix(br#","num":{"i":"#)?;
            let n = dec(&mut q)?;
            let mut q = q.strip_prefix(br#","pre":"#)?;
            let pre = dec(&mut q)?;
            if q != b"}}" {
                return None;
            }
            return Some(self.add_name(id, pre, Part::Num(n)));
        }
        if let Some(mut p) = s.strip_prefix(br#"{"ie":"#) {
            let id = dec(&mut p)?;
            if let Some(mut q) = p.strip_prefix(br#","letE":{"body":"#) {
                let body = dec(&mut q)?;
                let mut q = q.strip_prefix(br#","name":"#)?;
                let name = dec(&mut q)?;
                let mut q = q
                    .strip_prefix(br#","nondep":false,"type":"#)
                    .or_else(|| q.strip_prefix(br#","nondep":true,"type":"#))?;
                let ty = dec(&mut q)?;
                let mut q = q.strip_prefix(br#","value":"#)?;
                let v = dec(&mut q)?;
                if q != b"}}" {
                    return None;
                }
                return Some((|| {
                    self.binder(name)?;
                    self.expr(ty)?;
                    self.expr(v)?;
                    self.expr(body)?;
                    let j = self.p.lets.len() as u32;
                    self.p.lets.push((ty, v));
                    self.add_expr(id, Expr::new(LET, j, body))
                })());
            }
            if let Some(mut q) = p.strip_prefix(br#","proj":{"idx":"#) {
                let idx = dec(&mut q)?;
                let mut q = q.strip_prefix(br#","struct":"#)?;
                let x = dec(&mut q)?;
                let mut q = q.strip_prefix(br#","typeName":"#)?;
                let ty = dec(&mut q)?;
                if q != b"}}" {
                    return None;
                }
                return Some((|| {
                    self.expr(x)?;
                    let ty = self.name(ty)?;
                    let j = self.p.projections.len() as u32;
                    self.p.projections.push((ty, idx));
                    self.add_expr(id, Expr::new(PROJ, j, x))
                })());
            }
            if let Some(mut p) = p.strip_prefix(br#","natVal":""#) {
                let n = dec(&mut p)?;
                if p != br#""}"# {
                    return None;
                }
                return Some(self.add_expr(id, Expr::new(NAT, 0, n)));
            }
        }
        None
    }
    #[inline(always)]
    fn application(&mut self, s: &[u8]) -> Option<usize> {
        let mut a = s.strip_prefix(br#"{"app":{"arg":"#)?;
        let arg = dec(&mut a)?;
        a = a.strip_prefix(br#","fn":"#)?;
        let f = dec(&mut a)?;
        a = a.strip_prefix(br#"},"ie":"#)?;
        let i = dec(&mut a)?;
        let rest = a
            .strip_prefix(b"}\n")
            .or_else(|| a.strip_prefix(b"}\r\n"))?;
        let x = f as usize;
        let y = arg as usize;
        if i >= MAX || i as usize != self.p.exprs.len() || self.sparse_exprs {
            return None;
        }
        // The two bounds checks below also reject forward references.
        let uses = *self.p.uses.get(x)? | *self.p.uses.get(y)?;
        self.p.uses.push(uses);
        self.p.exprs.push(Expr::new(APP, f, arg));
        Some(s.len() - rest.len())
    }
    #[inline]
    fn line(&mut self, line: &[u8]) -> R<()> {
        // The splitter consumes LF. Accept CRLF in the compact paths too,
        // leaving the original bytes for JSON validation and diagnostics.
        let s = line.strip_suffix(b"\r").unwrap_or(line);
        if self.meta
            && let Some((id, tag, x, y, name)) = fast(s)
        {
            self.binder(name)?;
            self.expr(x)?;
            self.expr(y)?;
            return self.add_expr(id, Expr::new(tag, x, y));
        }
        if self.meta
            && let Some(r) = self.compact(s)
        {
            return r;
        }
        if self.meta
            && let Some(r) = self.compact_decl(s)
        {
            return r;
        }
        self.slow_line(line)
    }
}

#[inline(always)]
fn dec(s: &mut &[u8]) -> Option<u32> {
    // Process the common range of one to eight decimal digits in a
    // word. All prefix checks are exact, so other valid JSON spellings
    // can still take the general path.
    if s.len() >= 8 {
        let x = u64::from_le_bytes(s[..8].try_into().ok()?);
        let bad = (x.wrapping_sub(0x3030_3030_3030_3030) | x.wrapping_add(0x4646_4646_4646_4646))
            & 0x8080_8080_8080_8080;
        let n = bad.trailing_zeros() / 8;
        if n == 0 || (n > 1 && s[0] == b'0') {
            return None;
        }
        let v = (x & 0x0f0f_0f0f_0f0f_0f0f) << ((8 - n) * 8);
        let v = (v.wrapping_mul(10) + (v >> 8)) & 0x00ff_00ff_00ff_00ff;
        let v = (v.wrapping_mul(100) + (v >> 16)) & 0x0000_ffff_0000_ffff;
        let mut value = (v as u32) * 10000 + (v >> 32) as u32;
        *s = &s[n as usize..];
        if n == 8 && s.first().is_some_and(u8::is_ascii_digit) {
            value = value * 10 + u32::from(s[0] - b'0');
            if value >= MAX {
                return None;
            }
            *s = &s[1..];
        }
        return Some(value);
    }
    if s.len() > 1 && s[0] == b'0' && s[1].is_ascii_digit() {
        return None;
    }
    let mut v = 0;
    let n = s.len();
    while let Some(&c) = s.first() {
        let d = c.wrapping_sub(b'0');
        if d > 9 {
            break;
        }
        if v >= MAX / 10 {
            return None;
        }
        v = v * 10 + u32::from(d);
        *s = &s[1..];
    }
    if s.len() == n {
        return None;
    }
    Some(v)
}
#[inline]
fn fast(mut s: &[u8]) -> Option<(u32, u32, u32, u32, Name)> {
    if let Some(mut a) = s.strip_prefix(br#"{"app":{"arg":"#) {
        let arg = dec(&mut a)?;
        a = a.strip_prefix(br#","fn":"#)?;
        let f = dec(&mut a)?;
        a = a.strip_prefix(br#"},"ie":"#)?;
        let i = dec(&mut a)?;
        return (a == b"}").then_some((i, APP, f, arg, 0));
    }
    let (tag, i) = if let Some(v) = s.strip_prefix(br#"{"forallE":{"binderInfo":""#) {
        s = v;
        (PI, 0)
    } else {
        s = s.strip_prefix(br#"{"ie":"#)?;
        let id = dec(&mut s)?;
        s = s.strip_prefix(br#","lam":{"binderInfo":""#)?;
        (LAM, id)
    };
    s = if let Some(r) = s.strip_prefix(br#"default","body":"#) {
        r
    } else if let Some(r) = s.strip_prefix(br#"implicit","body":"#) {
        r
    } else if let Some(r) = s.strip_prefix(br#"instImplicit","body":"#) {
        r
    } else {
        s.strip_prefix(br#"strictImplicit","body":"#)?
    };
    let body = dec(&mut s)?;
    s = s.strip_prefix(br#","name":"#)?;
    let name = dec(&mut s)?;
    s = s.strip_prefix(br#","type":"#)?;
    let ty = dec(&mut s)?;
    if tag == PI {
        s = s.strip_prefix(br#"},"ie":"#)?;
        let id = dec(&mut s)?;
        return (s == b"}").then_some((id, PI, ty, body, name));
    }
    (s == b"}}").then_some((i, LAM, ty, body, name))
}
impl Program {
    pub fn read(path: &Path) -> R<Self> {
        let file = std::fs::File::open(path)
            .map_err(|e| Error::unsupported(format!("open input: {e}")))?;
        let bytes = file.metadata().map(|m| m.len()).unwrap_or(0);
        Self::decode(file, bytes)
    }
    pub fn decode(input: impl Read, estimated_bytes: u64) -> R<Self> {
        let mut decoder = Reader::new();
        decoder
            .p
            .uses
            .reserve((estimated_bytes / 52).min(u64::from(MAX)) as usize);
        decoder
            .p
            .exprs
            .reserve((estimated_bytes / 52).min(u64::from(MAX)) as usize);
        let mut buf = BufReader::with_capacity(1 << 20, input);
        let mut scratch = Vec::new();
        let mut line_num = 0;
        loop {
            let data = buf
                .fill_buf()
                .map_err(|e| Error::unsupported(format!("reading export: {e}")))?;
            if data.is_empty() {
                break;
            }
            let mut at = 0;
            while at < data.len() {
                let line = &data[at..];
                if decoder.meta
                    && scratch.is_empty()
                    && let Some(n) = decoder.application(line)
                {
                    at += n;
                    line_num += 1;
                    continue;
                }
                let Some(off) = memchr::memchr(b'\n', line) else {
                    break;
                };
                let end = at + off;
                line_num += 1;
                let slice = &data[at..end];
                let line = if scratch.is_empty() {
                    slice
                } else {
                    scratch.extend_from_slice(slice);
                    &scratch[..]
                };
                // LF has been consumed. A blank CRLF line still contains its CR.
                if !matches!(line, b"" | b"\r") {
                    decoder.line(line).map_err(|e| e.at(line_num))?
                }
                scratch.clear();
                at = end + 1;
            }
            scratch.extend_from_slice(&data[at..]);
            if scratch.len() > 128 << 20 {
                return Err(Error::unsupported("record size limit"));
            }
            let used = data.len();
            buf.consume(used);
        }
        if !scratch.is_empty() {
            decoder.line(&scratch).map_err(|e| e.at(line_num + 1))?
        }
        require!(decoder.meta, "empty input");
        decoder.p.lists.freeze();
        decoder.p.names.freeze(&decoder.p.by_name);
        Ok(decoder.p)
    }
}
