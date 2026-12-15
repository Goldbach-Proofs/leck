//! Literal reduction must not grant computational behaviour on the strength of
//! a name alone. Pin each accelerated constant and the transitive declarations
//! it can compute with, independently of the numbering/sharing in an export.
//! These are compatibility checks, never substitutes for checking declarations.
use crate::{Error, R, syntax::*};
use rustc_hash::{FxHashMap as Map, FxHashSet as Set};
use sha2::{Digest, Sha256};

type Hash = [u8; 32];

// Lean 4.36.0. To audit these pins, run the ignored test below on a fresh
// export of Init from the trusted toolchain. Never generate pins at run time.
const PINS: &[(&str, &str)] = &[
    (
        "Nat",
        "a0030d5e2ec63c99b2c9619d4d85da6cd5d4ccabed6a790d96f60968ec5344bc",
    ),
    (
        "Nat.zero",
        "bb3c0c1113048b42400505b5b21ad9222882f0a28274e23247cc10eef63f4193",
    ),
    (
        "Nat.succ",
        "32eeccf9ec8dae60d89525074bc74052d0ced7d44c1d0577cfd5f6dc84830ddd",
    ),
    (
        "Bool",
        "0db03618d7b626831cbfdf5e7d2c1bb8861e17b7f7a463691ef31b768539e59a",
    ),
    (
        "Bool.false",
        "53c20796fba90cd661fff60e474c1a82b9c3d02d010d3f8f0c1625c199020974",
    ),
    (
        "Bool.true",
        "06293ae8c313cc85d8149dc3a49ec17d860a4897929d5a68bee68f54aa0e067a",
    ),
    (
        "Nat.add",
        "054ac71061aaf0377f67ce36b8a97850c0ad9a840606a335fff5a6a745fdf4cc",
    ),
    (
        "Nat.sub",
        "9192b0a7bcff2e1350cb68e7aeff01ffacb22edf49a479d54c11d48b15686a2e",
    ),
    (
        "Nat.mul",
        "3dce4d302cf9def14d3bd124bd2e0aad813dc89a576d1e7e8fc467a445c0d88f",
    ),
    (
        "Nat.pow",
        "a054e11ad1464caeb01c1ce54aa80fb06fb45b0b5ebdac08099046c4472e00cb",
    ),
    (
        "Nat.div",
        "eaf2c0bc7d17b30667b4bba91c78d4cf4d868d83e586a2dd9c3cd5069d664600",
    ),
    (
        "Nat.mod",
        "9c9c736aa4d381fb330799ae767612d4c7241a2826653e68e254e6421738c13a",
    ),
    (
        "Nat.gcd",
        "70d07461ef8de520d2ddf10c146a21ee9329787be0a09baeb51ae32fd7f5a8de",
    ),
    (
        "Nat.beq",
        "0479cbb1907df5492b9a7e25b068a45ee50e0314fd1941b4379b2fdcad607132",
    ),
    (
        "Nat.ble",
        "a3180a78213a1943cfed48b35e5cde540b4dcd92cccc80c84e567a4a4992c551",
    ),
    (
        "Nat.land",
        "aa6a60f08db20d4d3a497c9362c48a0359906b6ee95167f61228c4406ddd9d10",
    ),
    (
        "Nat.lor",
        "b7c996afa567590102dc18e272328b3e6c6d240156ea592281aa44e3a60d39f7",
    ),
    (
        "Nat.xor",
        "c63174e47fc4fae769a3130fde28fe7a796013e9396034d82187e5b17cbc4303",
    ),
    (
        "Nat.shiftLeft",
        "ae080bffd8fee20705e867ff9b51e489f65335261a6e5db78bf26c8b5d24864c",
    ),
    (
        "Nat.shiftRight",
        "07f1bb2326add669268c8bcb2228279de211aad8727637e9bcc700d2eb90a81f",
    ),
    (
        "String",
        "ad4f1e4e2fcbe488633b6ec9dabdda9ac1dd45463f2e2a77541d85659471710d",
    ),
    (
        "String.ofList",
        "2ea8441ecd953fe0b61bfe33f533513a199c1ebbbffedaea9e2234d0112a22e7",
    ),
    (
        "Char",
        "7e1430efbec44772e783b7a96c5e8afed4e13220bdca1c76178f4cceebefd72d",
    ),
    (
        "Char.ofNat",
        "40ba6876001a984a0251c30e106c6538e2c5ab34c0eaea6f08b4ced00ee04f03",
    ),
    (
        "List.nil",
        "2b9d990b1665ed013913eb6bc65555c55fbdb48537ad93c12695c85c6ad1800c",
    ),
    (
        "List.cons",
        "a1d09afbd162a3ca9d4ea536aef25b9ec911e28473c3f8fc5d480f3b2fe95fec",
    ),
];

// Older public exports use Lean 4.34.0-rc2 and 4.34.1. These entries
// differ in exactly the same way on both toolchains. An export must
// agree with a single prelude throughout, even if it claims a different
// toolchain in its header.
const LEGACY: &[(&str, &str)] = &[
    (
        "Nat.div",
        "f768ed2cd877d0d87032312bfd22f2919b0d8e50a183296fafeadbce63e4252d",
    ),
    (
        "Nat.mod",
        "e3a3900e905a2a9f47b3c504c49c13e859cfcf7c055cf93b15f5348799c34fcb",
    ),
    (
        "Nat.gcd",
        "079a433746cfd12931ebcb7236f74bc9b8ec4df8163da3ea4bd7464a80909b6a",
    ),
    (
        "Nat.land",
        "86e5687359a755f0cbc2940ca1feead6895846569fe6f25ba2b6bdf98a1b0f01",
    ),
    (
        "Nat.lor",
        "79e226c32ad4b5f8ba9b81c80190bfcb03d9e695bb18bbd752e3df5d2be18d5f",
    ),
    (
        "Nat.xor",
        "2ddfce489fd82a677e7d4a822813317ec22c33a6f32cce0f2b6263bc3199da89",
    ),
    (
        "Nat.shiftRight",
        "86220b2021d7c3151fc505babd9cf9de5d7bef204bb8cb73d81c6d0e22c10873",
    ),
    (
        "String",
        "32aa9311341a53537e1fcd19f8bdf2fceaec83d55dd926c16a347d6a27727b27",
    ),
    (
        "String.ofList",
        "e84f3db98dafc53a8d38379d5d4933b8cbd4ade3f70e49b189d83d4f4dc55638",
    ),
    (
        "Char.ofNat",
        "b90a3f866a255aa8e3af8136cc634f416235bd4b48068c428e937e85fed2d504",
    ),
];

fn compatible(name: &str, current: &str, actual: &str) -> u8 {
    let legacy = LEGACY.iter().find(|x| x.0 == name).map_or(current, |x| x.1);
    u8::from(actual == current) | u8::from(actual == legacy) << 1
}

struct Definition<'a> {
    p: &'a Program,
    exprs: Map<E, Hash>,
    levels: Map<U, Hash>,
    deps: Set<Name>,
}
impl Program {
    fn encode_name(&self, out: &mut Sha256, mut n: Name) {
        // Encode backwards to avoid recursive walks over arbitrarily long names.
        while n != 0 {
            let (pre, part) = self.names.nodes[n as usize];
            match part {
                Part::Text(t) => {
                    let s = &self.names.components[t as usize];
                    out.update([1]);
                    out.update((s.len() as u64).to_le_bytes());
                    out.update(s.as_bytes())
                }
                Part::Num(k) => {
                    out.update([2]);
                    out.update(u64::from(k).to_le_bytes())
                }
                Part::Large(i) => {
                    out.update([2]);
                    out.update(self.names.numbers[i as usize].to_le_bytes())
                }
            }
            n = pre
        }
        out.update([0])
    }
}
impl Definition<'_> {
    fn level(&mut self, u: U, depth: usize) -> R<Hash> {
        if let Some(h) = self.levels.get(&u) {
            return Ok(*h);
        }
        if depth > 128 {
            return Err(Error::unsupported("prelude universe depth"));
        }
        let mut h = Sha256::new();
        let l = self.p.levels[u as usize];
        match l {
            Level::Zero => h.update([0]),
            Level::Param(n) => {
                h.update([1]);
                self.p.encode_name(&mut h, n)
            }
            Level::Succ(a) => {
                h.update([2]);
                h.update(self.level(a, depth + 1)?)
            }
            Level::Max(a, b) | Level::IMax(a, b) => {
                h.update([if matches!(l, Level::Max(..)) { 3 } else { 4 }]);
                h.update(self.level(a, depth + 1)?);
                h.update(self.level(b, depth + 1)?)
            }
            Level::Absent => invalid!("missing prelude universe"),
        }
        let d = h.finalize().into();
        self.levels.insert(u, d);
        Ok(d)
    }
    fn dependency(&mut self, h: &mut Sha256, n: Name) {
        self.deps.insert(n);
        self.p.encode_name(h, n)
    }
    fn expr(&mut self, e: E, depth: usize) -> R<Hash> {
        if let Some(h) = self.exprs.get(&e) {
            return Ok(*h);
        }
        if depth > 256 || self.exprs.len() > 100_000 {
            return Err(Error::unsupported("prelude expression size"));
        }
        let mut h = Sha256::new();
        let x = self.p.expr(e);
        let (a, b) = (x.a(), x.b());
        h.update([x.tag() as u8]);
        match x.tag() {
            APP | PI | LAM => {
                h.update(self.expr(a, depth + 1)?);
                h.update(self.expr(b, depth + 1)?)
            }
            LET => {
                let (t, v) = self.p.lets[a as usize];
                h.update(self.expr(t, depth + 1)?);
                h.update(self.expr(v, depth + 1)?);
                h.update(self.expr(b, depth + 1)?)
            }
            SORT => h.update(self.level(b, 0)?),
            BVAR => h.update(b.to_le_bytes()),
            CONST => {
                self.dependency(&mut h, a);
                for &u in self.p.lists.get(b) {
                    h.update(self.level(u, 0)?)
                }
            }
            PROJ => {
                let (n, i) = self.p.projections[a as usize];
                self.dependency(&mut h, n);
                h.update(i.to_le_bytes());
                h.update(self.expr(b, depth + 1)?)
            }
            NAT => {
                if a == 0 {
                    h.update(b.to_le_bytes())
                } else {
                    h.update(self.p.big[b as usize].load(None)?.to_le_bytes())
                }
            }
            STR => h.update(self.p.strings[b as usize].as_bytes()),
            _ => invalid!("missing prelude expression"),
        }
        let d = h.finalize().into();
        self.exprs.insert(e, d);
        Ok(d)
    }
    fn finish(mut self, d: Decl) -> R<(Hash, Set<Name>)> {
        let mut h = Sha256::new();
        let p = self.p;
        p.encode_name(&mut h, d.name);
        let ps = p.lists.get(d.params);
        h.update((ps.len() as u64).to_le_bytes());
        for &n in ps {
            p.encode_name(&mut h, n)
        }
        h.update(self.expr(d.ty, 0)?);
        match d.kind {
            // Primitive reductions depend only on these signatures. Replay
            // checks the evidence separately and the scalar machine declines
            // any shortcut that would need to inspect a theorem body.
            Kind::Axiom | Kind::Thm(_) | Kind::Opaque(_) => h.update([0]),
            Kind::Def { rhs, .. } => {
                h.update([1]);
                h.update(self.expr(rhs, 0)?)
            }
            Kind::Ind(i) => {
                let ind = &p.inds[i as usize];
                h.update([2, ind.rec as u8, ind.reflexive as u8]);
                for n in [ind.params, ind.indices, ind.nested] {
                    h.update(n.to_le_bytes())
                }
                for &c in &ind.ctors {
                    self.dependency(&mut h, c)
                }
            }
            Kind::Ctor(i) => {
                let c = &p.ctors[i as usize];
                h.update([3]);
                self.dependency(&mut h, c.induct);
                for n in [c.idx, c.params, c.fields] {
                    h.update(n.to_le_bytes())
                }
            }
            Kind::Rec(i) => {
                let r = &p.recs[i as usize];
                h.update([4, r.k as u8]);
                for n in [r.params, r.indices, r.motives, r.minors] {
                    h.update(n.to_le_bytes())
                }
                for rule in &r.rules {
                    self.dependency(&mut h, rule.ctor);
                    h.update(rule.fields.to_le_bytes());
                    h.update(self.expr(rule.rhs, 0)?)
                }
            }
            Kind::Quot(q) => h.update([5, q]),
        }
        Ok((h.finalize().into(), self.deps))
    }
}
fn fingerprint(p: &Program, known: &mut Map<Name, (Hash, Set<Name>)>, root: Name) -> R<String> {
    let mut seen = Set::default();
    let mut todo = vec![root];
    let mut hashes = Vec::new();
    while let Some(n) = todo.pop() {
        if !seen.insert(n) {
            continue;
        }
        if seen.len() > 4096 {
            return Err(Error::unsupported("prelude closure size"));
        }
        if let std::collections::hash_map::Entry::Vacant(v) = known.entry(n) {
            let d = p
                .get(n)
                .ok_or_else(|| Error::invalid("missing prelude dependency"))?;
            let def = Definition {
                p,
                exprs: Map::default(),
                levels: Map::default(),
                deps: Set::default(),
            };
            v.insert(def.finish(d)?);
        }
        let (hash, deps) = &known[&n];
        hashes.push(*hash);
        todo.extend(deps.iter().copied());
    }
    hashes.sort_unstable();
    let mut h = Sha256::new();
    h.update(b"leck-prelude-v1");
    p.encode_name(&mut h, root);
    for digest in hashes {
        h.update(digest)
    }
    Ok(format!("{:x}", h.finalize()))
}

pub(crate) fn library_operations(p: &Program) -> [Name; 7] {
    let mut known = Map::default();
    [
        (
            "ite",
            "e7e55cf198368f65fc04913c03e89e481a5c73b4a965c258933249b4404e8c13",
        ),
        (
            "dite",
            "2ff52fd586f41cd15b6288695403ff275674412f2f30aca3e346885e85aa7e1b",
        ),
        (
            "List.length",
            "1f736fc37bd741be6b44043940b2dd9c6e8eadda542ded92e01b9352e00d536b",
        ),
        (
            "List.get?Internal",
            "e686f3f68f434502488afc891be550960634dabaf06ab0695978f84a915af142",
        ),
        (
            "List.getLast?",
            "df19325c0b9a49a0852ae3a57ba8166d7eb0d7f5feb8bd90b9a633a8477de4a4",
        ),
        (
            "List.get",
            "9d4259d804721c457a969f4c57b988c88e8a46e34bf85f9d4ffec6dc7b49539d",
        ),
        (
            "Nat.log2",
            "1beed20caf43d8b40880e06be6ecd3a59f2483a03e6dc7c13e48080349f0ddbd",
        ),
    ]
    .map(|(s, h)| {
        if let Some(n) = p.names.lookup(s)
            && p.get(n).is_some()
            && fingerprint(p, &mut known, n).is_ok_and(|d| d == h)
        {
            n
        } else {
            NONE
        }
    })
}

pub(crate) fn validate(p: &Program, trusted: u32) -> R<()> {
    // Reserved names must have the matching kernel declaration kind even
    // when nothing uses the primitive. The type is checked in quotient.rs.
    for (kind, name) in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
        .iter()
        .enumerate()
    {
        if let Some(n) = p.names.lookup(name)
            && let Some(d) = p.get(n)
        {
            require!(
                matches!(d.kind, Kind::Quot(k) if k as usize == kind),
                "wrong {name} declaration"
            );
        }
    }
    let mut known = Map::default();
    let mut versions = 3;
    for &(name, expected) in PINS {
        let Some(n) = p.names.lookup(name) else {
            continue;
        };
        if p.get(n).is_none() || p.by_name[n as usize] < trusted {
            continue;
        }
        let actual = fingerprint(p, &mut known, n)?;
        versions &= compatible(name, expected, &actual);
        require!(versions != 0, "incompatible primitive {name} ({actual})")
    }
    Ok(())
}

#[cfg(test)]
#[test]
#[ignore = "requires a trusted, complete export of the pinned Lean Init"]
fn audit_pins() {
    let path = std::env::var("LECK_REFERENCE_EXPORT").unwrap();
    let p = Program::read(std::path::Path::new(&path)).unwrap();
    let mut known = Map::default();
    let mut versions = 3;
    for &(key, expected) in PINS {
        let digest = fingerprint(&p, &mut known, p.names.lookup(key).unwrap()).unwrap();
        println!("    (\"{key}\",\"{digest}\"),");
        versions &= compatible(key, expected, &digest);
    }
    assert_ne!(versions, 0);
    let [ite, dite, length, lookup, last, get, log2] = library_operations(&p);
    assert_eq!(Some(log2), p.names.lookup("Nat.log2"));
    assert_eq!(Some(lookup), p.names.lookup("List.get?Internal"));
    assert_eq!(Some(last), p.names.lookup("List.getLast?"));
    assert_eq!(Some(ite), p.names.lookup("ite"));
    assert_eq!(Some(dite), p.names.lookup("dite"));
    assert_eq!(Some(length), p.names.lookup("List.length"));
    assert_eq!(Some(get), p.names.lookup("List.get"));
}
