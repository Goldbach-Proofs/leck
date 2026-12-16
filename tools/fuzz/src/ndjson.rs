//! Typed IR, parser, serializer, compactor and builder for Lean 4.36 NDJSON (`3.1.0`) exports.
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

pub const DEFAULT_META: &str =
    r#"{"meta":{"exporter":{"name":"leck-fuzz","version":"3.1.0"},"format":{"version":"3.1.0"}}}"#;

/// Reserved names whose transitive definitions are pinned by `kernel/src/prelude.rs`.
pub const PINNED_PRELUDE_NAMES: &[&str] = &[
    "Nat",
    "Nat.zero",
    "Nat.succ",
    "Bool",
    "Bool.false",
    "Bool.true",
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.pow",
    "Nat.div",
    "Nat.mod",
    "Nat.gcd",
    "Nat.beq",
    "Nat.ble",
    "Nat.land",
    "Nat.lor",
    "Nat.xor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
    "String",
    "String.ofList",
    "Char",
    "Char.ofNat",
    "List.nil",
    "List.cons",
];

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum NameRec {
    Str { pre: u32, s: String },
    Num { pre: u32, i: u64 },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum LevelRec {
    Param(u32),
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

impl BinderInfo {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::Implicit => "implicit",
            Self::StrictImplicit => "strictImplicit",
            Self::InstImplicit => "instImplicit",
        }
    }
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "default" => Ok(Self::Default),
            "implicit" => Ok(Self::Implicit),
            "strictImplicit" => Ok(Self::StrictImplicit),
            "instImplicit" => Ok(Self::InstImplicit),
            _ => Err(format!("unknown binderInfo: {s}")),
        }
    }
    pub fn all() -> [Self; 4] {
        [
            Self::Default,
            Self::Implicit,
            Self::StrictImplicit,
            Self::InstImplicit,
        ]
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprRec {
    BVar(u32),
    Sort(u32),
    Const {
        name: u32,
        us: Vec<u32>,
    },
    App {
        fn_: u32,
        arg: u32,
    },
    Lam {
        name: u32,
        ty: u32,
        body: u32,
        binder_info: BinderInfo,
    },
    ForallE {
        name: u32,
        ty: u32,
        body: u32,
        binder_info: BinderInfo,
    },
    LetE {
        name: u32,
        ty: u32,
        value: u32,
        body: u32,
        nondep: bool,
    },
    Proj {
        type_name: u32,
        idx: u32,
        struct_expr: u32,
    },
    NatVal(String),
    StrVal(String),
    MData {
        expr: u32,
        data: Json,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

impl Hints {
    fn to_json(self) -> Json {
        match self {
            Self::Opaque => Json::String("opaque".to_string()),
            Self::Abbrev => Json::String("abbrev".to_string()),
            Self::Regular(h) => json!({ "regular": h }),
        }
    }
    fn from_json(v: &Json) -> Result<Self, String> {
        if let Some(s) = v.as_str() {
            match s {
                "opaque" => Ok(Self::Opaque),
                "abbrev" => Ok(Self::Abbrev),
                _ => Err(format!("unknown hint string: {s}")),
            }
        } else if let Some(h) = v.get("regular").and_then(Json::as_u64) {
            Ok(Self::Regular(
                u32::try_from(h).map_err(|_| "hint overflow")?,
            ))
        } else {
            Err(format!("invalid hints: {v}"))
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Safety {
    Safe,
    Unsafe,
    Partial,
}

impl Safety {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Safe => "safe",
            Self::Unsafe => "unsafe",
            Self::Partial => "partial",
        }
    }
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "safe" => Ok(Self::Safe),
            "unsafe" => Ok(Self::Unsafe),
            "partial" => Ok(Self::Partial),
            _ => Err(format!("unknown safety: {s}")),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

impl QuotKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Type => "type",
            Self::Ctor => "ctor",
            Self::Lift => "lift",
            Self::Ind => "ind",
        }
    }
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "type" => Ok(Self::Type),
            "ctor" => Ok(Self::Ctor),
            "lift" => Ok(Self::Lift),
            "ind" => Ok(Self::Ind),
            _ => Err(format!("unknown quot kind: {s}")),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InductType {
    pub name: u32,
    pub level_params: Vec<u32>,
    pub ty: u32,
    pub num_params: u32,
    pub num_indices: u32,
    pub all: Vec<u32>,
    pub ctors: Vec<u32>,
    pub num_nested: u32,
    pub is_rec: bool,
    pub is_unsafe: bool,
    pub is_reflexive: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CtorDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    pub ty: u32,
    pub induct: u32,
    pub cidx: u32,
    pub num_params: u32,
    pub num_fields: u32,
    pub is_unsafe: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecRule {
    pub ctor: u32,
    pub nfields: u32,
    pub rhs: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    pub ty: u32,
    pub all: Vec<u32>,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_motives: u32,
    pub num_minors: u32,
    pub rules: Vec<RecRule>,
    pub k: bool,
    pub is_unsafe: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InductiveDecl {
    pub types: Vec<InductType>,
    pub ctors: Vec<CtorDecl>,
    pub recs: Vec<RecDecl>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeclRec {
    Axiom {
        name: u32,
        level_params: Vec<u32>,
        ty: u32,
        is_unsafe: bool,
    },
    Def {
        name: u32,
        level_params: Vec<u32>,
        ty: u32,
        value: u32,
        hints: Hints,
        safety: Safety,
        all: Vec<u32>,
    },
    Thm {
        name: u32,
        level_params: Vec<u32>,
        ty: u32,
        value: u32,
        all: Vec<u32>,
    },
    Opaque {
        name: u32,
        level_params: Vec<u32>,
        ty: u32,
        value: u32,
        is_unsafe: bool,
        all: Vec<u32>,
    },
    Quot {
        name: u32,
        level_params: Vec<u32>,
        ty: u32,
        kind: QuotKind,
    },
    Inductive(InductiveDecl),
}

impl DeclRec {
    pub fn primary_name(&self) -> u32 {
        match self {
            Self::Axiom { name, .. }
            | Self::Def { name, .. }
            | Self::Thm { name, .. }
            | Self::Opaque { name, .. }
            | Self::Quot { name, .. } => *name,
            Self::Inductive(ind) => ind.types.first().map_or(0, |t| t.name),
        }
    }

    pub fn defined_names(&self) -> Vec<u32> {
        match self {
            Self::Axiom { name, .. }
            | Self::Def { name, .. }
            | Self::Thm { name, .. }
            | Self::Opaque { name, .. }
            | Self::Quot { name, .. } => vec![*name],
            Self::Inductive(ind) => {
                let mut out =
                    Vec::with_capacity(ind.types.len() + ind.ctors.len() + ind.recs.len());
                for t in &ind.types {
                    out.push(t.name);
                }
                for c in &ind.ctors {
                    out.push(c.name);
                }
                for r in &ind.recs {
                    out.push(r.name);
                }
                out
            }
        }
    }

    /// Replace a `Def`, `Thm`, or `Opaque` with an `Axiom` of the same signature.
    /// Useful during shrinking to strip large proof/definition bodies while keeping types intact.
    pub fn to_axiom(&self) -> Option<Self> {
        match self {
            Self::Def {
                name,
                level_params,
                ty,
                ..
            }
            | Self::Thm {
                name,
                level_params,
                ty,
                ..
            }
            | Self::Opaque {
                name,
                level_params,
                ty,
                ..
            } => Some(Self::Axiom {
                name: *name,
                level_params: level_params.clone(),
                ty: *ty,
                is_unsafe: false,
            }),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ExportDoc {
    pub meta_line: String,
    pub names: BTreeMap<u32, NameRec>,
    pub levels: BTreeMap<u32, LevelRec>,
    pub exprs: BTreeMap<u32, ExprRec>,
    pub decls: Vec<DeclRec>,
}

impl Default for ExportDoc {
    fn default() -> Self {
        Self {
            meta_line: DEFAULT_META.to_string(),
            names: BTreeMap::new(),
            levels: BTreeMap::new(),
            exprs: BTreeMap::new(),
            decls: Vec::new(),
        }
    }
}

fn req_u32(v: &Json, key: &str) -> Result<u32, String> {
    v.get(key)
        .and_then(Json::as_u64)
        .and_then(|n| u32::try_from(n).ok())
        .ok_or_else(|| format!("missing/invalid u32 field `{key}` in {v}"))
}

fn req_u64(v: &Json, key: &str) -> Result<u64, String> {
    v.get(key)
        .and_then(Json::as_u64)
        .ok_or_else(|| format!("missing/invalid u64 field `{key}` in {v}"))
}

fn req_bool(v: &Json, key: &str) -> Result<bool, String> {
    v.get(key)
        .and_then(Json::as_bool)
        .ok_or_else(|| format!("missing/invalid bool field `{key}` in {v}"))
}

fn req_str<'a>(v: &'a Json, key: &str) -> Result<&'a str, String> {
    v.get(key)
        .and_then(Json::as_str)
        .ok_or_else(|| format!("missing/invalid str field `{key}` in {v}"))
}

fn req_u32_vec(v: &Json, key: &str) -> Result<Vec<u32>, String> {
    let arr = v
        .get(key)
        .and_then(Json::as_array)
        .ok_or_else(|| format!("missing/invalid array field `{key}`"))?;
    arr.iter()
        .map(|item| {
            item.as_u64()
                .and_then(|n| u32::try_from(n).ok())
                .ok_or_else(|| format!("invalid u32 element in `{key}`"))
        })
        .collect()
}

impl ExportDoc {
    pub fn from_ndjson(src: &str) -> Result<Self, String> {
        let mut doc = Self::default();
        let mut saw_meta = false;
        for (line_no, raw) in src.lines().enumerate() {
            let line = raw.trim();
            if line.is_empty() {
                continue;
            }
            let obj: Json = serde_json::from_str(line)
                .map_err(|e| format!("line {}: invalid json: {e}", line_no + 1))?;
            if obj.get("meta").is_some() {
                doc.meta_line = line.to_string();
                saw_meta = true;
                continue;
            }
            if !saw_meta {
                return Err(format!("line {}: record before meta", line_no + 1));
            }
            if let Some(idx) = obj.get("in").and_then(Json::as_u64) {
                let id = u32::try_from(idx).map_err(|_| "name id overflow")?;
                let rec = if let Some(s) = obj.get("str") {
                    NameRec::Str {
                        pre: req_u32(s, "pre")?,
                        s: req_str(s, "str")?.to_string(),
                    }
                } else if let Some(n) = obj.get("num") {
                    NameRec::Num {
                        pre: req_u32(n, "pre")?,
                        i: req_u64(n, "i")?,
                    }
                } else {
                    return Err(format!("line {}: unknown name record", line_no + 1));
                };
                doc.names.insert(id, rec);
            } else if let Some(idx) = obj.get("il").and_then(Json::as_u64) {
                let id = u32::try_from(idx).map_err(|_| "level id overflow")?;
                let rec = if let Some(p) = obj.get("param").and_then(Json::as_u64) {
                    LevelRec::Param(u32::try_from(p).map_err(|_| "param id overflow")?)
                } else if let Some(s) = obj.get("succ").and_then(Json::as_u64) {
                    LevelRec::Succ(u32::try_from(s).map_err(|_| "succ id overflow")?)
                } else if let Some(arr) = obj.get("max").and_then(Json::as_array) {
                    if arr.len() != 2 {
                        return Err("bad max pair".into());
                    }
                    LevelRec::Max(
                        arr[0].as_u64().ok_or("bad max[0]")? as u32,
                        arr[1].as_u64().ok_or("bad max[1]")? as u32,
                    )
                } else if let Some(arr) = obj.get("imax").and_then(Json::as_array) {
                    if arr.len() != 2 {
                        return Err("bad imax pair".into());
                    }
                    LevelRec::IMax(
                        arr[0].as_u64().ok_or("bad imax[0]")? as u32,
                        arr[1].as_u64().ok_or("bad imax[1]")? as u32,
                    )
                } else {
                    return Err(format!("line {}: unknown level record", line_no + 1));
                };
                doc.levels.insert(id, rec);
            } else if let Some(idx) = obj.get("ie").and_then(Json::as_u64) {
                let id = u32::try_from(idx).map_err(|_| "expr id overflow")?;
                let rec = if let Some(b) = obj.get("bvar").and_then(Json::as_u64) {
                    ExprRec::BVar(b as u32)
                } else if let Some(s) = obj.get("sort").and_then(Json::as_u64) {
                    ExprRec::Sort(s as u32)
                } else if let Some(c) = obj.get("const") {
                    ExprRec::Const {
                        name: req_u32(c, "name")?,
                        us: req_u32_vec(c, "us")?,
                    }
                } else if let Some(a) = obj.get("app") {
                    ExprRec::App {
                        fn_: req_u32(a, "fn")?,
                        arg: req_u32(a, "arg")?,
                    }
                } else if let Some(l) = obj.get("lam") {
                    ExprRec::Lam {
                        name: req_u32(l, "name")?,
                        ty: req_u32(l, "type")?,
                        body: req_u32(l, "body")?,
                        binder_info: BinderInfo::parse(req_str(l, "binderInfo")?)?,
                    }
                } else if let Some(f) = obj.get("forallE") {
                    ExprRec::ForallE {
                        name: req_u32(f, "name")?,
                        ty: req_u32(f, "type")?,
                        body: req_u32(f, "body")?,
                        binder_info: BinderInfo::parse(req_str(f, "binderInfo")?)?,
                    }
                } else if let Some(l) = obj.get("letE") {
                    ExprRec::LetE {
                        name: req_u32(l, "name")?,
                        ty: req_u32(l, "type")?,
                        value: req_u32(l, "value")?,
                        body: req_u32(l, "body")?,
                        nondep: req_bool(l, "nondep")?,
                    }
                } else if let Some(p) = obj.get("proj") {
                    ExprRec::Proj {
                        type_name: req_u32(p, "typeName")?,
                        idx: req_u32(p, "idx")?,
                        struct_expr: req_u32(p, "struct")?,
                    }
                } else if let Some(n) = obj.get("natVal").and_then(Json::as_str) {
                    ExprRec::NatVal(n.to_string())
                } else if let Some(s) = obj.get("strVal").and_then(Json::as_str) {
                    ExprRec::StrVal(s.to_string())
                } else if let Some(m) = obj.get("mdata") {
                    ExprRec::MData {
                        expr: req_u32(m, "expr")?,
                        data: m.get("data").cloned().unwrap_or_else(|| json!({})),
                    }
                } else {
                    return Err(format!("line {}: unknown expr record", line_no + 1));
                };
                doc.exprs.insert(id, rec);
            } else if let Some(a) = obj.get("axiom") {
                doc.decls.push(DeclRec::Axiom {
                    name: req_u32(a, "name")?,
                    level_params: req_u32_vec(a, "levelParams")?,
                    ty: req_u32(a, "type")?,
                    is_unsafe: req_bool(a, "isUnsafe")?,
                });
            } else if let Some(d) = obj.get("def") {
                doc.decls.push(DeclRec::Def {
                    name: req_u32(d, "name")?,
                    level_params: req_u32_vec(d, "levelParams")?,
                    ty: req_u32(d, "type")?,
                    value: req_u32(d, "value")?,
                    hints: Hints::from_json(d.get("hints").ok_or("missing hints")?)?,
                    safety: Safety::parse(req_str(d, "safety")?)?,
                    all: req_u32_vec(d, "all")?,
                });
            } else if let Some(t) = obj.get("thm") {
                doc.decls.push(DeclRec::Thm {
                    name: req_u32(t, "name")?,
                    level_params: req_u32_vec(t, "levelParams")?,
                    ty: req_u32(t, "type")?,
                    value: req_u32(t, "value")?,
                    all: req_u32_vec(t, "all")?,
                });
            } else if let Some(op) = obj.get("opaque") {
                doc.decls.push(DeclRec::Opaque {
                    name: req_u32(op, "name")?,
                    level_params: req_u32_vec(op, "levelParams")?,
                    ty: req_u32(op, "type")?,
                    value: req_u32(op, "value")?,
                    is_unsafe: req_bool(op, "isUnsafe")?,
                    all: req_u32_vec(op, "all")?,
                });
            } else if let Some(q) = obj.get("quot") {
                doc.decls.push(DeclRec::Quot {
                    name: req_u32(q, "name")?,
                    level_params: req_u32_vec(q, "levelParams")?,
                    ty: req_u32(q, "type")?,
                    kind: QuotKind::parse(req_str(q, "kind")?)?,
                });
            } else if let Some(ind) = obj.get("inductive") {
                let mut types = Vec::new();
                for t in ind
                    .get("types")
                    .and_then(Json::as_array)
                    .ok_or("missing inductive.types")?
                {
                    types.push(InductType {
                        name: req_u32(t, "name")?,
                        level_params: req_u32_vec(t, "levelParams")?,
                        ty: req_u32(t, "type")?,
                        num_params: req_u32(t, "numParams")?,
                        num_indices: req_u32(t, "numIndices")?,
                        all: req_u32_vec(t, "all")?,
                        ctors: req_u32_vec(t, "ctors")?,
                        num_nested: req_u32(t, "numNested")?,
                        is_rec: req_bool(t, "isRec")?,
                        is_unsafe: req_bool(t, "isUnsafe")?,
                        is_reflexive: req_bool(t, "isReflexive")?,
                    });
                }
                let mut ctors = Vec::new();
                for c in ind
                    .get("ctors")
                    .and_then(Json::as_array)
                    .ok_or("missing inductive.ctors")?
                {
                    ctors.push(CtorDecl {
                        name: req_u32(c, "name")?,
                        level_params: req_u32_vec(c, "levelParams")?,
                        ty: req_u32(c, "type")?,
                        induct: req_u32(c, "induct")?,
                        cidx: req_u32(c, "cidx")?,
                        num_params: req_u32(c, "numParams")?,
                        num_fields: req_u32(c, "numFields")?,
                        is_unsafe: req_bool(c, "isUnsafe")?,
                    });
                }
                let mut recs = Vec::new();
                for r in ind
                    .get("recs")
                    .and_then(Json::as_array)
                    .ok_or("missing inductive.recs")?
                {
                    let mut rules = Vec::new();
                    for rl in r
                        .get("rules")
                        .and_then(Json::as_array)
                        .ok_or("missing rec.rules")?
                    {
                        rules.push(RecRule {
                            ctor: req_u32(rl, "ctor")?,
                            nfields: req_u32(rl, "nfields")?,
                            rhs: req_u32(rl, "rhs")?,
                        });
                    }
                    recs.push(RecDecl {
                        name: req_u32(r, "name")?,
                        level_params: req_u32_vec(r, "levelParams")?,
                        ty: req_u32(r, "type")?,
                        all: req_u32_vec(r, "all")?,
                        num_params: req_u32(r, "numParams")?,
                        num_indices: req_u32(r, "numIndices")?,
                        num_motives: req_u32(r, "numMotives")?,
                        num_minors: req_u32(r, "numMinors")?,
                        rules,
                        k: req_bool(r, "k")?,
                        is_unsafe: req_bool(r, "isUnsafe")?,
                    });
                }
                doc.decls
                    .push(DeclRec::Inductive(InductiveDecl { types, ctors, recs }));
            } else {
                return Err(format!("line {}: unknown record {line}", line_no + 1));
            }
        }
        Ok(doc)
    }

    pub fn name_string(&self, id: u32) -> String {
        if id == 0 {
            return String::new();
        }
        let mut parts = Vec::new();
        let mut cur = id;
        let mut guard = 0;
        while cur != 0 && guard < 1024 {
            guard += 1;
            match self.names.get(&cur) {
                Some(NameRec::Str { pre, s }) => {
                    parts.push(s.clone());
                    cur = *pre;
                }
                Some(NameRec::Num { pre, i }) => {
                    parts.push(i.to_string());
                    cur = *pre;
                }
                None => {
                    parts.push(format!("#{cur}"));
                    break;
                }
            }
        }
        parts.reverse();
        parts.join(".")
    }

    pub fn lookup_name(&self, dotted: &str) -> Option<u32> {
        self.names
            .keys()
            .find(|&&id| self.name_string(id) == dotted)
            .copied()
    }

    pub fn name_index(&self) -> HashMap<String, u32> {
        let mut out = HashMap::with_capacity(self.names.len());
        for &id in self.names.keys() {
            out.entry(self.name_string(id)).or_insert(id);
        }
        out
    }

    /// Serialize to valid `3.1.0` NDJSON with topological order for `in`, `il`, `ie` records.
    pub fn to_ndjson(&self) -> String {
        let mut out = String::with_capacity(self.exprs.len() * 48 + self.decls.len() * 128 + 128);
        out.push_str(&self.meta_line);
        out.push('\n');

        // Emit names in topological dependency order (pre before child).
        for id in self.topo_names() {
            if let Some(rec) = self.names.get(&id) {
                let line = match rec {
                    NameRec::Str { pre, s } => {
                        json!({ "in": id, "str": { "pre": pre, "str": s } })
                    }
                    NameRec::Num { pre, i } => {
                        json!({ "in": id, "num": { "pre": pre, "i": i } })
                    }
                };
                let _ = writeln!(out, "{line}");
            }
        }

        // Emit levels in topological order.
        for id in self.topo_levels() {
            if let Some(rec) = self.levels.get(&id) {
                let line = match rec {
                    LevelRec::Param(n) => json!({ "il": id, "param": n }),
                    LevelRec::Succ(u) => json!({ "il": id, "succ": u }),
                    LevelRec::Max(a, b) => json!({ "il": id, "max": [a, b] }),
                    LevelRec::IMax(a, b) => json!({ "il": id, "imax": [a, b] }),
                };
                let _ = writeln!(out, "{line}");
            }
        }

        // Emit exprs in topological order.
        for id in self.topo_exprs() {
            if let Some(rec) = self.exprs.get(&id) {
                let line = match rec {
                    ExprRec::BVar(b) => json!({ "ie": id, "bvar": b }),
                    ExprRec::Sort(u) => json!({ "ie": id, "sort": u }),
                    ExprRec::Const { name, us } => {
                        json!({ "ie": id, "const": { "name": name, "us": us } })
                    }
                    ExprRec::App { fn_, arg } => {
                        json!({ "ie": id, "app": { "fn": fn_, "arg": arg } })
                    }
                    ExprRec::Lam {
                        name,
                        ty,
                        body,
                        binder_info,
                    } => json!({
                        "ie": id,
                        "lam": {
                            "name": name,
                            "type": ty,
                            "body": body,
                            "binderInfo": binder_info.as_str()
                        }
                    }),
                    ExprRec::ForallE {
                        name,
                        ty,
                        body,
                        binder_info,
                    } => json!({
                        "ie": id,
                        "forallE": {
                            "name": name,
                            "type": ty,
                            "body": body,
                            "binderInfo": binder_info.as_str()
                        }
                    }),
                    ExprRec::LetE {
                        name,
                        ty,
                        value,
                        body,
                        nondep,
                    } => json!({
                        "ie": id,
                        "letE": {
                            "name": name,
                            "type": ty,
                            "value": value,
                            "body": body,
                            "nondep": nondep
                        }
                    }),
                    ExprRec::Proj {
                        type_name,
                        idx,
                        struct_expr,
                    } => json!({
                        "ie": id,
                        "proj": {
                            "typeName": type_name,
                            "idx": idx,
                            "struct": struct_expr
                        }
                    }),
                    ExprRec::NatVal(s) => json!({ "ie": id, "natVal": s }),
                    ExprRec::StrVal(s) => json!({ "ie": id, "strVal": s }),
                    ExprRec::MData { expr, data } => {
                        json!({ "ie": id, "mdata": { "expr": expr, "data": data } })
                    }
                };
                let _ = writeln!(out, "{line}");
            }
        }

        for decl in &self.decls {
            let line = decl_to_json(decl);
            let _ = writeln!(out, "{line}");
        }
        out
    }

    fn topo_names(&self) -> Vec<u32> {
        let mut visited = HashSet::with_capacity(self.names.len());
        let mut order = Vec::with_capacity(self.names.len());
        for &id in self.names.keys() {
            if visited.contains(&id) {
                continue;
            }
            let mut chain = Vec::new();
            let mut cur = id;
            while cur != 0 && self.names.contains_key(&cur) && !visited.contains(&cur) {
                visited.insert(cur);
                chain.push(cur);
                cur = match &self.names[&cur] {
                    NameRec::Str { pre, .. } | NameRec::Num { pre, .. } => *pre,
                };
            }
            chain.reverse();
            order.extend(chain);
        }
        order
    }

    fn topo_levels(&self) -> Vec<u32> {
        let mut state: HashMap<u32, u8> = HashMap::with_capacity(self.levels.len());
        let mut order = Vec::with_capacity(self.levels.len());
        for &root in self.levels.keys() {
            if state.contains_key(&root) {
                continue;
            }
            let mut stack = vec![(root, false)];
            while let Some((id, expanded)) = stack.pop() {
                if expanded {
                    if state.get(&id) == Some(&1) {
                        state.insert(id, 2);
                        order.push(id);
                    }
                    continue;
                }
                if id == 0 || !self.levels.contains_key(&id) || state.contains_key(&id) {
                    continue;
                }
                state.insert(id, 1);
                stack.push((id, true));
                match self.levels[&id] {
                    LevelRec::Param(_) => {}
                    LevelRec::Succ(u) => stack.push((u, false)),
                    LevelRec::Max(a, b) | LevelRec::IMax(a, b) => {
                        stack.push((b, false));
                        stack.push((a, false));
                    }
                }
            }
        }
        order
    }

    fn topo_exprs(&self) -> Vec<u32> {
        let mut state: HashMap<u32, u8> = HashMap::with_capacity(self.exprs.len());
        let mut order = Vec::with_capacity(self.exprs.len());
        for &root in self.exprs.keys() {
            if state.contains_key(&root) {
                continue;
            }
            let mut stack = vec![(root, false)];
            while let Some((id, expanded)) = stack.pop() {
                if expanded {
                    if state.get(&id) == Some(&1) {
                        state.insert(id, 2);
                        order.push(id);
                    }
                    continue;
                }
                if !self.exprs.contains_key(&id) || state.contains_key(&id) {
                    continue;
                }
                state.insert(id, 1);
                stack.push((id, true));
                match &self.exprs[&id] {
                    ExprRec::BVar(_)
                    | ExprRec::Sort(_)
                    | ExprRec::Const { .. }
                    | ExprRec::NatVal(_)
                    | ExprRec::StrVal(_) => {}
                    ExprRec::App { fn_, arg } => {
                        stack.push((*arg, false));
                        stack.push((*fn_, false));
                    }
                    ExprRec::Lam { ty, body, .. } | ExprRec::ForallE { ty, body, .. } => {
                        stack.push((*body, false));
                        stack.push((*ty, false));
                    }
                    ExprRec::LetE {
                        ty, value, body, ..
                    } => {
                        stack.push((*body, false));
                        stack.push((*value, false));
                        stack.push((*ty, false));
                    }
                    ExprRec::Proj { struct_expr, .. } => stack.push((*struct_expr, false)),
                    ExprRec::MData { expr, .. } => stack.push((*expr, false)),
                }
            }
        }
        order
    }

    /// Collect all constant/inductive names referenced by `decl` (for dependency & shrink checks).
    pub fn decl_referenced_consts(&self, decl: &DeclRec) -> HashSet<u32> {
        let mut consts = HashSet::new();
        let mut expr_queue = Vec::new();
        match decl {
            DeclRec::Axiom { ty, .. } | DeclRec::Quot { ty, .. } => expr_queue.push(*ty),
            DeclRec::Def { ty, value, .. }
            | DeclRec::Thm { ty, value, .. }
            | DeclRec::Opaque { ty, value, .. } => {
                expr_queue.push(*ty);
                expr_queue.push(*value);
            }
            DeclRec::Inductive(ind) => {
                for t in &ind.types {
                    expr_queue.push(t.ty);
                }
                for c in &ind.ctors {
                    expr_queue.push(c.ty);
                }
                for r in &ind.recs {
                    expr_queue.push(r.ty);
                    for rl in &r.rules {
                        expr_queue.push(rl.rhs);
                    }
                }
            }
        }
        let mut seen_expr = HashSet::new();
        while let Some(e) = expr_queue.pop() {
            if !seen_expr.insert(e) {
                continue;
            }
            let Some(rec) = self.exprs.get(&e) else {
                continue;
            };
            match rec {
                ExprRec::Const { name, .. } => {
                    consts.insert(*name);
                }
                ExprRec::Proj {
                    type_name,
                    struct_expr,
                    ..
                } => {
                    consts.insert(*type_name);
                    expr_queue.push(*struct_expr);
                }
                ExprRec::App { fn_, arg } => {
                    expr_queue.push(*fn_);
                    expr_queue.push(*arg);
                }
                ExprRec::Lam { ty, body, .. } | ExprRec::ForallE { ty, body, .. } => {
                    expr_queue.push(*ty);
                    expr_queue.push(*body);
                }
                ExprRec::LetE {
                    ty, value, body, ..
                } => {
                    expr_queue.push(*ty);
                    expr_queue.push(*value);
                    expr_queue.push(*body);
                }
                ExprRec::MData { expr, .. } => expr_queue.push(*expr),
                ExprRec::NatVal(_) => {
                    // Nat literals implicitly depend on Nat.
                    if let Some(n) = self.lookup_name("Nat") {
                        consts.insert(n);
                    }
                }
                ExprRec::StrVal(_) => {
                    if let Some(n) = self.lookup_name("String") {
                        consts.insert(n);
                    }
                }
                ExprRec::BVar(_) | ExprRec::Sort(_) => {}
            }
        }
        consts
    }

    /// Garbage-collect unused `in`, `il`, `ie` records and densely renumber indices.
    pub fn compact(&self) -> Self {
        let mut need_names = BTreeSet::new();
        let mut need_levels = BTreeSet::new();
        let mut need_exprs = BTreeSet::new();

        let mut expr_stack = Vec::new();
        for d in &self.decls {
            match d {
                DeclRec::Axiom {
                    name,
                    level_params,
                    ty,
                    ..
                }
                | DeclRec::Quot {
                    name,
                    level_params,
                    ty,
                    ..
                } => {
                    need_names.insert(*name);
                    need_names.extend(level_params);
                    expr_stack.push(*ty);
                }
                DeclRec::Def {
                    name,
                    level_params,
                    ty,
                    value,
                    all,
                    ..
                }
                | DeclRec::Thm {
                    name,
                    level_params,
                    ty,
                    value,
                    all,
                }
                | DeclRec::Opaque {
                    name,
                    level_params,
                    ty,
                    value,
                    all,
                    ..
                } => {
                    need_names.insert(*name);
                    need_names.extend(level_params);
                    need_names.extend(all);
                    expr_stack.push(*ty);
                    expr_stack.push(*value);
                }
                DeclRec::Inductive(ind) => {
                    for t in &ind.types {
                        need_names.insert(t.name);
                        need_names.extend(&t.level_params);
                        need_names.extend(&t.all);
                        need_names.extend(&t.ctors);
                        expr_stack.push(t.ty);
                    }
                    for c in &ind.ctors {
                        need_names.insert(c.name);
                        need_names.extend(&c.level_params);
                        need_names.insert(c.induct);
                        expr_stack.push(c.ty);
                    }
                    for r in &ind.recs {
                        need_names.insert(r.name);
                        need_names.extend(&r.level_params);
                        need_names.extend(&r.all);
                        expr_stack.push(r.ty);
                        for rl in &r.rules {
                            need_names.insert(rl.ctor);
                            expr_stack.push(rl.rhs);
                        }
                    }
                }
            }
        }

        let mut level_stack = Vec::new();
        while let Some(e) = expr_stack.pop() {
            if !need_exprs.insert(e) {
                continue;
            }
            let Some(rec) = self.exprs.get(&e) else {
                continue;
            };
            match rec {
                ExprRec::BVar(_) | ExprRec::NatVal(_) | ExprRec::StrVal(_) => {}
                ExprRec::Sort(u) => level_stack.push(*u),
                ExprRec::Const { name, us } => {
                    need_names.insert(*name);
                    level_stack.extend(us);
                }
                ExprRec::App { fn_, arg } => {
                    expr_stack.push(*fn_);
                    expr_stack.push(*arg);
                }
                ExprRec::Lam { name, ty, body, .. } | ExprRec::ForallE { name, ty, body, .. } => {
                    if *name != 0 {
                        need_names.insert(*name);
                    }
                    expr_stack.push(*ty);
                    expr_stack.push(*body);
                }
                ExprRec::LetE {
                    name,
                    ty,
                    value,
                    body,
                    ..
                } => {
                    if *name != 0 {
                        need_names.insert(*name);
                    }
                    expr_stack.push(*ty);
                    expr_stack.push(*value);
                    expr_stack.push(*body);
                }
                ExprRec::Proj {
                    type_name,
                    struct_expr,
                    ..
                } => {
                    need_names.insert(*type_name);
                    expr_stack.push(*struct_expr);
                }
                ExprRec::MData { expr, .. } => expr_stack.push(*expr),
            }
        }

        while let Some(u) = level_stack.pop() {
            if u == 0 || !need_levels.insert(u) {
                continue;
            }
            if let Some(rec) = self.levels.get(&u) {
                match rec {
                    LevelRec::Param(n) => {
                        need_names.insert(*n);
                    }
                    LevelRec::Succ(a) => level_stack.push(*a),
                    LevelRec::Max(a, b) | LevelRec::IMax(a, b) => {
                        level_stack.push(*a);
                        level_stack.push(*b);
                    }
                }
            }
        }

        // Close name prefixes.
        let mut name_stack: Vec<u32> = need_names.iter().copied().collect();
        while let Some(n) = name_stack.pop() {
            if n == 0 {
                continue;
            }
            if let Some(NameRec::Str { pre, .. } | NameRec::Num { pre, .. }) = self.names.get(&n)
                && *pre != 0
                && need_names.insert(*pre)
            {
                name_stack.push(*pre);
            }
        }

        // Renumber densely in topological order.
        let mut name_map = HashMap::new();
        name_map.insert(0u32, 0u32);
        let mut new_names = BTreeMap::new();
        let mut next_name = 1u32;
        for old_id in self.topo_names() {
            if !need_names.contains(&old_id) {
                continue;
            }
            let new_id = next_name;
            next_name += 1;
            name_map.insert(old_id, new_id);
        }
        for (&old_id, &new_id) in &name_map {
            if old_id == 0 {
                continue;
            }
            if let Some(rec) = self.names.get(&old_id) {
                let mapped = match rec {
                    NameRec::Str { pre, s } => NameRec::Str {
                        pre: *name_map.get(pre).unwrap_or(pre),
                        s: s.clone(),
                    },
                    NameRec::Num { pre, i } => NameRec::Num {
                        pre: *name_map.get(pre).unwrap_or(pre),
                        i: *i,
                    },
                };
                new_names.insert(new_id, mapped);
            }
        }

        let mut level_map = HashMap::new();
        level_map.insert(0u32, 0u32);
        let mut new_levels = BTreeMap::new();
        let mut next_level = 1u32;
        for old_id in self.topo_levels() {
            if !need_levels.contains(&old_id) {
                continue;
            }
            let new_id = next_level;
            next_level += 1;
            level_map.insert(old_id, new_id);
        }
        for (&old_id, &new_id) in &level_map {
            if old_id == 0 {
                continue;
            }
            if let Some(rec) = self.levels.get(&old_id) {
                let mapped = match rec {
                    LevelRec::Param(n) => LevelRec::Param(*name_map.get(n).unwrap_or(n)),
                    LevelRec::Succ(a) => LevelRec::Succ(*level_map.get(a).unwrap_or(a)),
                    LevelRec::Max(a, b) => LevelRec::Max(
                        *level_map.get(a).unwrap_or(a),
                        *level_map.get(b).unwrap_or(b),
                    ),
                    LevelRec::IMax(a, b) => LevelRec::IMax(
                        *level_map.get(a).unwrap_or(a),
                        *level_map.get(b).unwrap_or(b),
                    ),
                };
                new_levels.insert(new_id, mapped);
            }
        }

        let mut expr_map = HashMap::new();
        let mut new_exprs = BTreeMap::new();
        let mut next_expr = 0u32;
        for old_id in self.topo_exprs() {
            if !need_exprs.contains(&old_id) {
                continue;
            }
            let new_id = next_expr;
            next_expr += 1;
            expr_map.insert(old_id, new_id);
        }
        let mn = |n: u32| *name_map.get(&n).unwrap_or(&n);
        let ml = |u: u32| *level_map.get(&u).unwrap_or(&u);
        let me = |e: u32| *expr_map.get(&e).unwrap_or(&e);

        for (&old_id, &new_id) in &expr_map {
            if let Some(rec) = self.exprs.get(&old_id) {
                let mapped = match rec {
                    ExprRec::BVar(b) => ExprRec::BVar(*b),
                    ExprRec::Sort(u) => ExprRec::Sort(ml(*u)),
                    ExprRec::Const { name, us } => ExprRec::Const {
                        name: mn(*name),
                        us: us.iter().copied().map(ml).collect(),
                    },
                    ExprRec::App { fn_, arg } => ExprRec::App {
                        fn_: me(*fn_),
                        arg: me(*arg),
                    },
                    ExprRec::Lam {
                        name,
                        ty,
                        body,
                        binder_info,
                    } => ExprRec::Lam {
                        name: mn(*name),
                        ty: me(*ty),
                        body: me(*body),
                        binder_info: *binder_info,
                    },
                    ExprRec::ForallE {
                        name,
                        ty,
                        body,
                        binder_info,
                    } => ExprRec::ForallE {
                        name: mn(*name),
                        ty: me(*ty),
                        body: me(*body),
                        binder_info: *binder_info,
                    },
                    ExprRec::LetE {
                        name,
                        ty,
                        value,
                        body,
                        nondep,
                    } => ExprRec::LetE {
                        name: mn(*name),
                        ty: me(*ty),
                        value: me(*value),
                        body: me(*body),
                        nondep: *nondep,
                    },
                    ExprRec::Proj {
                        type_name,
                        idx,
                        struct_expr,
                    } => ExprRec::Proj {
                        type_name: mn(*type_name),
                        idx: *idx,
                        struct_expr: me(*struct_expr),
                    },
                    ExprRec::NatVal(s) => ExprRec::NatVal(s.clone()),
                    ExprRec::StrVal(s) => ExprRec::StrVal(s.clone()),
                    ExprRec::MData { expr, data } => ExprRec::MData {
                        expr: me(*expr),
                        data: data.clone(),
                    },
                };
                new_exprs.insert(new_id, mapped);
            }
        }

        let new_decls = self
            .decls
            .iter()
            .map(|d| match d {
                DeclRec::Axiom {
                    name,
                    level_params,
                    ty,
                    is_unsafe,
                } => DeclRec::Axiom {
                    name: mn(*name),
                    level_params: level_params.iter().copied().map(mn).collect(),
                    ty: me(*ty),
                    is_unsafe: *is_unsafe,
                },
                DeclRec::Def {
                    name,
                    level_params,
                    ty,
                    value,
                    hints,
                    safety,
                    all,
                } => DeclRec::Def {
                    name: mn(*name),
                    level_params: level_params.iter().copied().map(mn).collect(),
                    ty: me(*ty),
                    value: me(*value),
                    hints: *hints,
                    safety: *safety,
                    all: all.iter().copied().map(mn).collect(),
                },
                DeclRec::Thm {
                    name,
                    level_params,
                    ty,
                    value,
                    all,
                } => DeclRec::Thm {
                    name: mn(*name),
                    level_params: level_params.iter().copied().map(mn).collect(),
                    ty: me(*ty),
                    value: me(*value),
                    all: all.iter().copied().map(mn).collect(),
                },
                DeclRec::Opaque {
                    name,
                    level_params,
                    ty,
                    value,
                    is_unsafe,
                    all,
                } => DeclRec::Opaque {
                    name: mn(*name),
                    level_params: level_params.iter().copied().map(mn).collect(),
                    ty: me(*ty),
                    value: me(*value),
                    is_unsafe: *is_unsafe,
                    all: all.iter().copied().map(mn).collect(),
                },
                DeclRec::Quot {
                    name,
                    level_params,
                    ty,
                    kind,
                } => DeclRec::Quot {
                    name: mn(*name),
                    level_params: level_params.iter().copied().map(mn).collect(),
                    ty: me(*ty),
                    kind: *kind,
                },
                DeclRec::Inductive(ind) => DeclRec::Inductive(InductiveDecl {
                    types: ind
                        .types
                        .iter()
                        .map(|t| InductType {
                            name: mn(t.name),
                            level_params: t.level_params.iter().copied().map(mn).collect(),
                            ty: me(t.ty),
                            num_params: t.num_params,
                            num_indices: t.num_indices,
                            all: t.all.iter().copied().map(mn).collect(),
                            ctors: t.ctors.iter().copied().map(mn).collect(),
                            num_nested: t.num_nested,
                            is_rec: t.is_rec,
                            is_unsafe: t.is_unsafe,
                            is_reflexive: t.is_reflexive,
                        })
                        .collect(),
                    ctors: ind
                        .ctors
                        .iter()
                        .map(|c| CtorDecl {
                            name: mn(c.name),
                            level_params: c.level_params.iter().copied().map(mn).collect(),
                            ty: me(c.ty),
                            induct: mn(c.induct),
                            cidx: c.cidx,
                            num_params: c.num_params,
                            num_fields: c.num_fields,
                            is_unsafe: c.is_unsafe,
                        })
                        .collect(),
                    recs: ind
                        .recs
                        .iter()
                        .map(|r| RecDecl {
                            name: mn(r.name),
                            level_params: r.level_params.iter().copied().map(mn).collect(),
                            ty: me(r.ty),
                            all: r.all.iter().copied().map(mn).collect(),
                            num_params: r.num_params,
                            num_indices: r.num_indices,
                            num_motives: r.num_motives,
                            num_minors: r.num_minors,
                            rules: r
                                .rules
                                .iter()
                                .map(|rl| RecRule {
                                    ctor: mn(rl.ctor),
                                    nfields: rl.nfields,
                                    rhs: me(rl.rhs),
                                })
                                .collect(),
                            k: r.k,
                            is_unsafe: r.is_unsafe,
                        })
                        .collect(),
                }),
            })
            .collect();

        Self {
            meta_line: self.meta_line.clone(),
            names: new_names,
            levels: new_levels,
            exprs: new_exprs,
            decls: new_decls,
        }
    }

    /// Extract the minimal transitive declaration closure for `roots` (dotted Lean names).
    pub fn extract_closure(&self, roots: &[&str]) -> Result<Self, String> {
        let name_idx = self.name_index();
        let mut decl_of_name: HashMap<u32, usize> = HashMap::new();
        for (idx, d) in self.decls.iter().enumerate() {
            for n in d.defined_names() {
                decl_of_name.insert(n, idx);
            }
        }
        let mut keep = BTreeSet::new();
        let mut stack = Vec::new();
        for &r in roots {
            if let Some(&nid) = name_idx.get(r)
                && let Some(&di) = decl_of_name.get(&nid)
            {
                stack.push(di);
            }
        }
        if stack.is_empty() {
            return Err("none of the requested root declarations were found".into());
        }
        // Special implicit deps: Nat literals -> Nat, String literals -> String/Char/List, Quot -> Eq.
        let nat_id = name_idx.get("Nat").copied();
        let str_deps: Vec<u32> = ["String", "String.ofList", "Char", "Char.ofNat", "List"]
            .iter()
            .filter_map(|k| name_idx.get(*k).copied())
            .collect();
        let eq_id = name_idx.get("Eq").copied();
        let quot_ids: Vec<u32> = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
            .iter()
            .filter_map(|k| name_idx.get(*k).copied())
            .collect();

        while let Some(di) = stack.pop() {
            if !keep.insert(di) {
                continue;
            }
            let d = &self.decls[di];
            let mut refs = self.decl_referenced_consts(d);
            if matches!(d, DeclRec::Quot { .. }) {
                if let Some(eq) = eq_id {
                    refs.insert(eq);
                }
                refs.extend(&quot_ids);
            }
            // Also check for Nat/Str literals in exprs.
            if self.decl_has_nat_lit(d)
                && let Some(n) = nat_id
            {
                refs.insert(n);
            }
            if self.decl_has_str_lit(d) {
                refs.extend(&str_deps);
            }
            for cname in refs {
                if let Some(&dep_idx) = decl_of_name.get(&cname)
                    && !keep.contains(&dep_idx)
                {
                    stack.push(dep_idx);
                }
            }
        }

        let mut subset = Self {
            meta_line: self.meta_line.clone(),
            names: self.names.clone(),
            levels: self.levels.clone(),
            exprs: self.exprs.clone(),
            decls: keep.into_iter().map(|i| self.decls[i].clone()).collect(),
        };
        subset = subset.compact();
        Ok(subset)
    }

    fn decl_has_nat_lit(&self, d: &DeclRec) -> bool {
        self.decl_any_expr(d, |e| matches!(e, ExprRec::NatVal(_)))
    }

    fn decl_has_str_lit(&self, d: &DeclRec) -> bool {
        self.decl_any_expr(d, |e| matches!(e, ExprRec::StrVal(_)))
    }

    fn decl_any_expr(&self, d: &DeclRec, pred: impl Fn(&ExprRec) -> bool) -> bool {
        let mut q = Vec::new();
        match d {
            DeclRec::Axiom { ty, .. } | DeclRec::Quot { ty, .. } => q.push(*ty),
            DeclRec::Def { ty, value, .. }
            | DeclRec::Thm { ty, value, .. }
            | DeclRec::Opaque { ty, value, .. } => {
                q.push(*ty);
                q.push(*value);
            }
            DeclRec::Inductive(ind) => {
                for t in &ind.types {
                    q.push(t.ty);
                }
                for c in &ind.ctors {
                    q.push(c.ty);
                }
                for r in &ind.recs {
                    q.push(r.ty);
                    for rl in &r.rules {
                        q.push(rl.rhs);
                    }
                }
            }
        }
        let mut seen = HashSet::new();
        while let Some(e) = q.pop() {
            if !seen.insert(e) {
                continue;
            }
            let Some(rec) = self.exprs.get(&e) else {
                continue;
            };
            if pred(rec) {
                return true;
            }
            match rec {
                ExprRec::App { fn_, arg } => {
                    q.push(*fn_);
                    q.push(*arg);
                }
                ExprRec::Lam { ty, body, .. } | ExprRec::ForallE { ty, body, .. } => {
                    q.push(*ty);
                    q.push(*body);
                }
                ExprRec::LetE {
                    ty, value, body, ..
                } => {
                    q.push(*ty);
                    q.push(*value);
                    q.push(*body);
                }
                ExprRec::Proj { struct_expr, .. } => q.push(*struct_expr),
                ExprRec::MData { expr, .. } => q.push(*expr),
                _ => {}
            }
        }
        false
    }
}

fn decl_to_json(decl: &DeclRec) -> Json {
    match decl {
        DeclRec::Axiom {
            name,
            level_params,
            ty,
            is_unsafe,
        } => json!({
            "axiom": {
                "name": name,
                "levelParams": level_params,
                "type": ty,
                "isUnsafe": is_unsafe
            }
        }),
        DeclRec::Def {
            name,
            level_params,
            ty,
            value,
            hints,
            safety,
            all,
        } => json!({
            "def": {
                "name": name,
                "levelParams": level_params,
                "type": ty,
                "value": value,
                "hints": hints.to_json(),
                "safety": safety.as_str(),
                "all": all
            }
        }),
        DeclRec::Thm {
            name,
            level_params,
            ty,
            value,
            all,
        } => json!({
            "thm": {
                "name": name,
                "levelParams": level_params,
                "type": ty,
                "value": value,
                "all": all
            }
        }),
        DeclRec::Opaque {
            name,
            level_params,
            ty,
            value,
            is_unsafe,
            all,
        } => json!({
            "opaque": {
                "name": name,
                "levelParams": level_params,
                "type": ty,
                "value": value,
                "isUnsafe": is_unsafe,
                "all": all
            }
        }),
        DeclRec::Quot {
            name,
            level_params,
            ty,
            kind,
        } => json!({
            "quot": {
                "name": name,
                "levelParams": level_params,
                "type": ty,
                "kind": kind.as_str()
            }
        }),
        DeclRec::Inductive(ind) => {
            let types: Vec<Json> = ind
                .types
                .iter()
                .map(|t| {
                    json!({
                        "name": t.name,
                        "levelParams": t.level_params,
                        "type": t.ty,
                        "numParams": t.num_params,
                        "numIndices": t.num_indices,
                        "all": t.all,
                        "ctors": t.ctors,
                        "numNested": t.num_nested,
                        "isRec": t.is_rec,
                        "isUnsafe": t.is_unsafe,
                        "isReflexive": t.is_reflexive
                    })
                })
                .collect();
            let ctors: Vec<Json> = ind
                .ctors
                .iter()
                .map(|c| {
                    json!({
                        "name": c.name,
                        "levelParams": c.level_params,
                        "type": c.ty,
                        "induct": c.induct,
                        "cidx": c.cidx,
                        "numParams": c.num_params,
                        "numFields": c.num_fields,
                        "isUnsafe": c.is_unsafe
                    })
                })
                .collect();
            let recs: Vec<Json> = ind
                .recs
                .iter()
                .map(|r| {
                    let rules: Vec<Json> = r
                        .rules
                        .iter()
                        .map(|rl| {
                            json!({
                                "ctor": rl.ctor,
                                "nfields": rl.nfields,
                                "rhs": rl.rhs
                            })
                        })
                        .collect();
                    json!({
                        "name": r.name,
                        "levelParams": r.level_params,
                        "type": r.ty,
                        "all": r.all,
                        "numParams": r.num_params,
                        "numIndices": r.num_indices,
                        "numMotives": r.num_motives,
                        "numMinors": r.num_minors,
                        "rules": rules,
                        "k": r.k,
                        "isUnsafe": r.is_unsafe
                    })
                })
                .collect();
            json!({
                "inductive": {
                    "types": types,
                    "ctors": ctors,
                    "recs": recs
                }
            })
        }
    }
}

/// Hash-consing builder on top of an `ExportDoc`.
#[derive(Debug, Clone)]
pub struct ExportBuilder {
    pub doc: ExportDoc,
    name_cache: HashMap<NameRec, u32>,
    level_cache: HashMap<LevelRec, u32>,
    next_name: u32,
    next_level: u32,
    next_expr: u32,
}

impl ExportBuilder {
    pub fn from_doc(doc: ExportDoc) -> Self {
        let mut name_cache = HashMap::with_capacity(doc.names.len());
        let mut next_name = 1u32;
        for (&id, rec) in &doc.names {
            name_cache.entry(rec.clone()).or_insert(id);
            next_name = next_name.max(id.saturating_add(1));
        }
        let mut level_cache = HashMap::with_capacity(doc.levels.len());
        let mut next_level = 1u32;
        for (&id, rec) in &doc.levels {
            level_cache.entry(rec.clone()).or_insert(id);
            next_level = next_level.max(id.saturating_add(1));
        }
        let next_expr = doc
            .exprs
            .keys()
            .next_back()
            .map_or(0, |k| k.saturating_add(1));
        Self {
            doc,
            name_cache,
            level_cache,
            next_name,
            next_level,
            next_expr,
        }
    }

    pub fn new() -> Self {
        Self::from_doc(ExportDoc::default())
    }

    pub fn name(&mut self, dotted: &str) -> u32 {
        let mut pre = 0u32;
        for part in dotted.split('.') {
            if part.is_empty() {
                continue;
            }
            let rec = NameRec::Str {
                pre,
                s: part.to_string(),
            };
            pre = self.intern_name(rec);
        }
        pre
    }

    pub fn intern_name(&mut self, rec: NameRec) -> u32 {
        if let Some(&id) = self.name_cache.get(&rec) {
            return id;
        }
        let id = self.next_name;
        self.next_name += 1;
        self.doc.names.insert(id, rec.clone());
        self.name_cache.insert(rec, id);
        id
    }

    pub fn level_succ(&mut self, u: u32) -> u32 {
        self.intern_level(LevelRec::Succ(u))
    }

    pub fn level_param(&mut self, name_id: u32) -> u32 {
        self.intern_level(LevelRec::Param(name_id))
    }

    pub fn level_max(&mut self, a: u32, b: u32) -> u32 {
        self.intern_level(LevelRec::Max(a, b))
    }

    pub fn level_imax(&mut self, a: u32, b: u32) -> u32 {
        self.intern_level(LevelRec::IMax(a, b))
    }

    pub fn intern_level(&mut self, rec: LevelRec) -> u32 {
        if let Some(&id) = self.level_cache.get(&rec) {
            return id;
        }
        let id = self.next_level;
        self.next_level += 1;
        self.doc.levels.insert(id, rec.clone());
        self.level_cache.insert(rec, id);
        id
    }

    pub fn expr(&mut self, rec: ExprRec) -> u32 {
        let id = self.next_expr;
        self.next_expr += 1;
        self.doc.exprs.insert(id, rec);
        id
    }

    pub fn bvar(&mut self, idx: u32) -> u32 {
        self.expr(ExprRec::BVar(idx))
    }

    pub fn sort(&mut self, u: u32) -> u32 {
        self.expr(ExprRec::Sort(u))
    }

    pub fn cnst(&mut self, dotted: &str, us: Vec<u32>) -> u32 {
        let name = self.name(dotted);
        self.expr(ExprRec::Const { name, us })
    }

    pub fn cnst_id(&mut self, name: u32, us: Vec<u32>) -> u32 {
        self.expr(ExprRec::Const { name, us })
    }

    pub fn app(&mut self, fn_: u32, arg: u32) -> u32 {
        self.expr(ExprRec::App { fn_, arg })
    }

    pub fn app_many(&mut self, mut fn_: u32, args: &[u32]) -> u32 {
        for &a in args {
            fn_ = self.app(fn_, a);
        }
        fn_
    }

    pub fn lam(&mut self, binder_name: u32, ty: u32, body: u32, bi: BinderInfo) -> u32 {
        self.expr(ExprRec::Lam {
            name: binder_name,
            ty,
            body,
            binder_info: bi,
        })
    }

    pub fn forall_e(&mut self, binder_name: u32, ty: u32, body: u32, bi: BinderInfo) -> u32 {
        self.expr(ExprRec::ForallE {
            name: binder_name,
            ty,
            body,
            binder_info: bi,
        })
    }

    pub fn let_e(&mut self, binder_name: u32, ty: u32, value: u32, body: u32, nondep: bool) -> u32 {
        self.expr(ExprRec::LetE {
            name: binder_name,
            ty,
            value,
            body,
            nondep,
        })
    }

    pub fn proj(&mut self, type_name: u32, idx: u32, struct_expr: u32) -> u32 {
        self.expr(ExprRec::Proj {
            type_name,
            idx,
            struct_expr,
        })
    }

    pub fn nat_lit(&mut self, dec: impl Into<String>) -> u32 {
        self.expr(ExprRec::NatVal(dec.into()))
    }

    pub fn add_def(
        &mut self,
        name: u32,
        level_params: Vec<u32>,
        ty: u32,
        value: u32,
        hints: Hints,
    ) {
        self.doc.decls.push(DeclRec::Def {
            name,
            level_params,
            ty,
            value,
            hints,
            safety: Safety::Safe,
            all: vec![name],
        });
    }

    pub fn add_thm(&mut self, name: u32, level_params: Vec<u32>, ty: u32, value: u32) {
        self.doc.decls.push(DeclRec::Thm {
            name,
            level_params,
            ty,
            value,
            all: vec![name],
        });
    }

    pub fn add_axiom(&mut self, name: u32, level_params: Vec<u32>, ty: u32) {
        self.doc.decls.push(DeclRec::Axiom {
            name,
            level_params,
            ty,
            is_unsafe: false,
        });
    }

    pub fn add_inductive(&mut self, ind: InductiveDecl) {
        self.doc.decls.push(DeclRec::Inductive(ind));
    }

    pub fn finish(self) -> ExportDoc {
        self.doc
    }
}
