//! A worker sees a shared, immutable program and moves forward through its
//! declarations. All values, substitutions and equality judgments are local.
//! A group can use exactly the preceding groups, plus the parts of an inductive
//! block that have already become available.
use crate::{Error, R, level::Levels, syntax::*};
use dashu_base::BitTest;
use dashu_int::UBig as BigUint;
use rustc_hash::FxHashMap as Map;
use smallvec::SmallVec;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

const DEFAULT_MAX_DEPTH: u32 = 65_536;
const WORKER_STACK: usize = 192 * 1024 * 1024;
const DEPTH_SETTING: &str = "LECK_KERNEL_MAX_REC_DEPTH";

// Keep the existing stack allowance per nested check when raising the
// guard. A smaller limit must still leave room for non-recursive work.
fn worker_limits() -> R<(u32, usize)> {
    let Some(value) = std::env::var_os(DEPTH_SETTING) else {
        return Ok((DEFAULT_MAX_DEPTH, WORKER_STACK));
    };
    let depth = value
        .to_str()
        .and_then(|s| s.parse::<u32>().ok())
        .filter(|&n| n > 0)
        .ok_or_else(|| Error::unsupported(format!("{DEPTH_SETTING} must be a positive integer")))?;
    let stack = (depth as usize)
        .checked_mul(WORKER_STACK / DEFAULT_MAX_DEPTH as usize)
        .filter(|&n| n <= isize::MAX as usize)
        .ok_or_else(|| Error::unsupported(format!("{DEPTH_SETTING} exceeds the address space")))?;
    Ok((depth, stack.max(WORKER_STACK)))
}

// Multiplication of large values can exceed libtest's small default stack
// in unoptimized builds. Run direct arithmetic tests like real kernel jobs.
#[cfg(test)]
fn on_worker_stack(test: fn()) {
    std::thread::Builder::new()
        .stack_size(WORKER_STACK)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap()
}

mod equality;
mod index;
use index::{Index, ValueCache};
mod arithmetic;
mod bigint;
mod capture;
mod compute;
mod inductive;
mod infer;
mod primitive;
mod quotient;
mod reduce;

pub(super) type V = u32;
type Env = u32;
type Args = SmallVec<[V; 8]>;
const ABS: u32 = 1 << 31;
mod locals;
use locals::{absent, mark, merge};

/// A binder is either a delayed source expression with its lexical
/// environment, or an abstraction of a checked value over a fresh local.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Scope(u32, u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Val {
    Sort(U),
    Local(u32, V),
    Const(Name, List),
    App(V, u32, u32),
    Pi(V, Scope),
    Lam(V, Scope),
    // A let stores its definition and a suspended body. During checking
    // the definition itself is a transparent local. Reduction substitutes
    // its value instead, just as it does for a lambda argument.
    Let(V, Scope),
    LetDef(V, V), // declared type, value
    Proj(Name, u32, V),
    Small(u64),
    Big(u32),
    Str(u32),
}
use Val::*;
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Binding {
    slot: V,
    sub: u32,
    // jump[0] is this row, jump[1] its parent. Roots link to themselves
    // at every distance and retain their universe substitution.
    jump: [Env; 9],
    pad: Env,
    top: u32,
}

#[derive(Clone, Copy, Debug, Default)]
struct Memo {
    ty: V,
    core: V,
    wh: V,
    delta: V,
    top: u32,
}
#[derive(Default)]
struct Heap {
    val: Vec<Val>,
    args: Vec<V>,
    memo: Vec<Memo>,
    ids: Index,
    env: Vec<Binding>,

    roots: Vec<Env>,
    captures: capture::Captures,
    eids: Index,
    eval: ValueCache,
    replaced: Map<(V, V, V), V>,
    big: bigint::Numbers,
    big_bytes: usize,
    equal: Map<(V, V), bool>,
    checked_binders: Map<V, V>,
    levels: Levels,
    unique: u32,
}
impl Heap {
    fn new() -> Self {
        let mut s = Self {
            levels: Levels::new(),
            ..Self::default()
        };
        s.init();
        s
    }
    fn init(&mut self) {
        let s = self;
        s.val.push(Sort(0));
        s.memo.push(Memo::default());
        // Canonical closed placeholder in an unused slot.
        s.ids.insert(&s.val, Sort(0));
        s.val.push(Sort(0));
        s.memo.push(Memo::default());
        s.roots.push(0);

        s.env.push(Binding {
            slot: 0,
            jump: [0; 9],
            sub: 0,
            pad: 0,
            top: 0,
        });
    }
    fn clear(&mut self) {
        // Reuse ordinary tables, but give back the large buffers after
        // an unusually large declaration. No cached judgments survive.
        if self.val.len() > 700_000 || self.env.len() > 1_400_000 {
            let shared = self.big.fixed.pool.clone();
            *self = Self::new();
            self.big.fixed.pool = shared;
            return;
        }
        self.env.clear();
        self.val.clear();
        self.memo.clear();
        self.ids.clear();
        self.eids.clear();
        self.eval.clear();
        self.roots.clear();
        self.captures.clear();
        self.args.clear();
        self.replaced.clear();
        self.big_bytes = 0;
        self.big.clear();
        self.equal.clear();
        self.checked_binders.clear();
        self.levels = Levels::new();
        self.unique = 0;
        self.init();
    }
}

struct Check<'a> {
    p: &'a Program,
    h: Heap,
    limit: u32,
    prim: primitive::Primitives,
    naturals: &'a compute::Naturals,
    fetch: Option<&'a crate::literal::Fetch<'a>>,
    depth: u32,
    max_depth: u32,
    steps: u64,
    budget: u64,
    trace: bool,
}

#[cfg(test)]
impl<'a> Check<'a> {
    fn for_test(p: &'a Program, naturals: &'a compute::Naturals) -> Self {
        Self {
            p,
            prim: primitive::Primitives::new(p),
            naturals,
            fetch: None,
            h: Heap::new(),
            depth: 0,
            max_depth: DEFAULT_MAX_DEPTH,
            limit: 0,
            steps: 0,
            budget: u64::MAX,
            trace: false,
        }
    }
}

/// Elapsed nanoseconds from the beginning of the replay request. A span
/// counts only the declarations actually checked by this worker.
#[derive(Clone, Copy, Debug)]
pub struct WorkerSpan {
    pub start_ns: u64,
    pub stop_ns: u64,
    pub count: usize,
}

impl Program {
    pub fn check(&self, jobs: usize) -> R<()> {
        self.check_from(jobs, 0, std::time::Instant::now())
            .map(|_| ())
    }
    pub(crate) fn check_from(
        &self,
        jobs: usize,
        first: usize,
        origin: std::time::Instant,
    ) -> R<Vec<WorkerSpan>> {
        self.check_with(jobs, first, origin, None)
    }
    pub(crate) fn check_with(
        &self,
        jobs: usize,
        first: usize,
        origin: std::time::Instant,
        fetch: Option<&crate::literal::Fetch<'_>>,
    ) -> R<Vec<WorkerSpan>> {
        use std::thread;
        let count = self.groups.len();
        if first == count {
            return Ok(Vec::new());
        }
        crate::prelude::validate(self, self.groups[first].first)?;
        // A worker can run out of work while another is still checking
        // a claimed chunk. Overshoot is normal and must never cancel it.
        let remaining = self.decls.len() - self.groups[first].first as usize;
        let next = AtomicUsize::new(first);
        let cancelled = AtomicBool::new(false);
        let workers = jobs.clamp(1, 256).min(count - first);
        let chunk = if count - first < 4096 {
            1
        } else if count - first < 80_000 {
            12
        } else {
            // Adjacent declarations share environments and evaluated terms.
            // Leave enough ranges per worker to redistribute uneven loads.
            ((count - first) / (workers * 32)).clamp(256, 8192)
        };
        let (max_depth, stack_size) = worker_limits()?;
        let shared = bigint::configured()?;
        let naturals = compute::Naturals::with_pool(shared.clone());
        let result = thread::scope(|scope| {
            let mut joins = Vec::new();
            let prim = primitive::Primitives::new(self);
            let trace = std::env::var_os("LECK_KERNEL_TRACE").is_some();
            let debug = std::env::var("LECK_TRACE_EQ").ok();
            for worker in 0..workers {
                let next = &next;
                let cancelled = &cancelled;
                let debug = debug.clone();
                let prim = prim.clone();
                let naturals = &naturals;
                let t = thread::Builder::new()
                    .name(format!("kernel-{worker}"))
                    .stack_size(stack_size)
                    .spawn_scoped(scope, move || -> R<WorkerSpan> {
                        let mut span = WorkerSpan {
                            start_ns: 0,
                            stop_ns: 0,
                            count: 0,
                        };
                        let mut stats_values = ([0usize; 7], 0u64);
                        let stats = std::env::var_os("LECK_KERNEL_STATS").is_some();
                        let mut total = 0u64;
                        let mut check = Check {
                            p: self,
                            h: Heap::new(),
                            naturals,
                            fetch,
                            limit: 0,
                            prim,
                            depth: 0,
                            max_depth,
                            steps: 0,
                            budget: u64::MAX,
                            trace,
                        };
                        check.h.big.fixed.pool = naturals.pool.clone();
                        loop {
                            let lo = next.fetch_add(chunk, Ordering::Relaxed);
                            if lo >= count {
                                break;
                            }
                            for i in lo..(lo + chunk).min(count) {
                                if cancelled.load(Ordering::Relaxed) {
                                    return Ok(span);
                                }
                                let group = self.groups[i];
                                if span.count == 0 {
                                    span.start_ns = origin.elapsed().as_nanos() as u64;
                                }
                                span.count += (group.end - group.first) as usize;
                                let decl = self.decls[group.first as usize];
                                if trace {
                                    eprintln!("#{i} {}", self.names.display(decl.name))
                                }
                                check.trace = debug
                                    .as_ref()
                                    .is_some_and(|s| self.names.display(decl.name).contains(s));
                                check.steps = 0;
                                check.depth = 0;
                                check.limit = group.first;
                                let result = match decl.kind {
                                    Kind::Ind(_) => check.inductive(group),
                                    _ => check.declaration(decl),
                                };
                                if let Err(err) = result {
                                    cancelled.store(true, Ordering::Relaxed);
                                    return Err(err.at(self.names.display(decl.name)));
                                }
                                total += check.steps;
                                if stats && check.steps >= 125000 {
                                    eprintln!(
                                        "ST {} {} {}",
                                        check.steps,
                                        check.h.val.len(),
                                        self.names.display(decl.name)
                                    )
                                }
                                if check.h.val.len() > 350_000
                                    || check.h.eval.len() > 700_000
                                    || check.h.big_bytes > 24 << 20
                                {
                                    if stats {
                                        let h = &check.h;
                                        stats_values.1 += 1;
                                        for (s, n) in stats_values.0.iter_mut().zip([
                                            h.val.len(),
                                            h.env.len(),
                                            h.eval.len(),
                                            h.unique as usize,
                                            h.equal.len(),
                                            h.args.len(),
                                            h.replaced.len(),
                                        ]) {
                                            *s += n
                                        }
                                    }
                                    check.h.clear()
                                }
                            }
                        }
                        if stats {
                            eprintln!("TOTAL {worker} {total} {stats_values:?}")
                        }
                        span.stop_ns = origin.elapsed().as_nanos() as u64;
                        Ok(span)
                    })
                    .map_err(|e| Error::unsupported(format!("start worker: {e}")))?;
                joins.push(t)
            }
            let mut first = None;
            let mut spans = Vec::new();
            for j in joins {
                let result = j
                    .join()
                    .unwrap_or_else(|_| Err(Error::internal("thread panicked".to_string())));
                match result {
                    // A retryable limit must never hide another thread's
                    // rejection, panic or infrastructure error.
                    Err(e)
                        if first.as_ref().is_none_or(|prev: &Error| {
                            prev.is_replay_limit() && !e.is_replay_limit()
                        }) =>
                    {
                        first = Some(e)
                    }
                    Ok(span) if span.count != 0 => spans.push(span),
                    _ => {}
                }
            }
            if let Some(err) = first {
                return Err(err);
            }
            if spans.iter().map(|span| span.count).sum::<usize>() != remaining {
                return Err(Error::internal("incomplete declaration coverage"));
            }
            Ok(spans)
        });
        drop(naturals);
        if std::env::var_os("LECK_KERNEL_STATS").is_some()
            && let Some(pool) = shared
        {
            pool.lock().unwrap().report();
        }
        result
    }
}

impl Check<'_> {
    #[inline]
    fn node(&self, v: V) -> Val {
        self.h.val[v as usize]
    }
    #[inline]
    fn v(&mut self, t: Val) -> V {
        if let Some(v) = self.h.ids.insert(&self.h.val, t) {
            return v;
        }
        let i = self.h.val.len();
        assert!(i < ABS as usize, "value ID overlaps abstraction tag");
        let i = i as V;
        let top = match t {
            Local(i, ty) => merge(self.top(ty), mark(i)),
            App(..) => unreachable!(),
            Proj(_, _, x) => self.top(x),
            Pi(d, s) | Lam(d, s) => merge(self.top(d), self.scope_top(s)),
            Let(def, s) => {
                let (d, x) = self.let_def(def);
                merge(merge(self.top(d), self.top(x)), self.scope_top(s))
            }
            LetDef(d, x) => merge(locals::DEFINED, merge(self.top(d), self.top(x))),
            _ => 0,
        };
        self.h.memo.push(Memo {
            top,
            ..Default::default()
        });
        self.h.val.push(t);
        i
    }
    #[inline]
    fn app(&mut self, a: V, b: V) -> V {
        self.apps(a, &[b])
    }
    #[inline]
    fn apps(&mut self, f: V, xs: &[V]) -> V {
        if xs.is_empty() {
            return f;
        }
        if let App(g, ..) = self.node(f) {
            let mut args = self.args(f);
            args.extend_from_slice(xs);
            return self.spine(g, &args);
        }
        self.spine(f, xs)
    }
    // Applications carry their whole spine. Interning one call avoids
    // constructing and then immediately taking apart its partial applications.
    fn spine(&mut self, f: V, xs: &[V]) -> V {
        self.reg(f, xs)
    }
    #[inline(always)]
    fn reg(&mut self, f: V, xs: &[V]) -> V {
        let mut hash = f;
        for &x in xs {
            hash = index::fold(hash, x);
        }
        let n = u32::try_from(xs.len()).expect("application arity");
        let vals = &self.h.val;
        let args = &self.h.args;
        let id = vals.len();
        if let Some(v) = self.h.ids.register(id, index::mix(hash, n), |j| {
            matches!(vals[j], App(g, start, k)
                if f == g && n == k && *xs == args[start as usize..][..k as usize])
        }) {
            return v;
        }
        let mut top = self.top(f);
        for &x in xs {
            top = merge(top, self.top(x))
        }
        assert!(id < ABS as usize, "value ID overlaps abstraction tag");
        let start = u32::try_from(self.h.args.len()).expect("argument offset");
        self.h.args.extend_from_slice(xs);
        self.h.val.push(App(f, start, n));
        self.h.memo.push(Memo {
            top,
            ..Default::default()
        });
        id as V
    }
    fn local(&mut self, t: V) -> V {
        self.h.unique = self.h.unique.checked_add(1).expect("local ID");
        self.v(Local(ABS | self.h.unique, t))
    }
    fn let_def(&self, def: V) -> (V, V) {
        let LetDef(ty, value) = self.node(def) else {
            unreachable!("let binder without a definition")
        };
        (ty, value)
    }
    #[inline]
    fn top(&self, v: V) -> u32 {
        self.h.memo[v as usize].top
    }
    #[inline]
    fn scope_top(&self, s: Scope) -> u32 {
        if s.0 & ABS != 0 {
            merge(self.top(s.1), self.top(s.0 & !ABS))
        } else {
            self.h.env[s.1 as usize].top
        }
    }
    // A common fresh local must avoid both operands as well as the domain.
    #[inline]
    fn eigen(&mut self, domain: V, top: u32) -> V {
        let used = merge(top, self.top(domain));
        self.v(Local(locals::fresh(used, domain), domain))
    }
    fn abstract_pi(&mut self, x: V, b: V) -> V {
        let Local(_, ty) = self.node(x) else {
            unreachable!()
        };
        self.v(Pi(ty, Scope(ABS | x, b)))
    }
    fn pis(&mut self, xs: &[V], mut t: V) -> V {
        for &x in xs.iter().rev() {
            t = self.abstract_pi(x, t)
        }
        t
    }
    fn lams(&mut self, xs: &[V], mut t: V) -> V {
        for &x in xs.iter().rev() {
            t = self.abstract_lam(x, t)
        }
        t
    }
    fn abstract_lam(&mut self, x: V, b: V) -> V {
        let Local(_, ty) = self.node(x) else {
            unreachable!()
        };
        self.v(Lam(ty, Scope(ABS | x, b)))
    }
    #[inline]
    fn binding(&mut self, b: Binding) -> Env {
        let id = Env::try_from(self.h.env.len()).expect("environment ID");

        self.h.env.push(b);
        id
    }
    fn root(&mut self, params: List, us: List) -> Env {
        if params == 0 && us == 0 {
            return 0;
        }
        let sub = self.h.levels.bind(params, us);
        if self.h.roots.len() <= sub as usize {
            // Skipping a conservative prefix can reach an empty environment
            // (HIGH over-approximates distant dependencies). Its universe
            // substitution must survive even when no value slots remain.
            let id = self.h.env.len() as Env;
            let env = self.binding(Binding {
                slot: 0,
                jump: [id; 9],
                sub,
                pad: 0,
                top: 0,
            });
            self.h.roots.resize(sub as usize + 1, 0);
            self.h.roots[sub as usize] = env;
            return env;
        }
        self.h.roots[sub as usize]
    }
    fn fresh(&mut self, d: Decl) -> (List, Env) {
        let args = self.h.levels.fresh(self.p, d.params);
        (args, self.root(d.params, args))
    }
    #[inline]
    fn push(&mut self, env: Env, x: V) -> Env {
        // The placeholder extension is especially common. Keep its exact
        // child on its parent instead of probing the general environment index.
        if x == 1 {
            let v = self.h.env[env as usize].pad;
            if v != 0 {
                return v;
            }
        } else {
            let key = u64::from(x) | (u64::from(env) << 32);
            let hash = (key.wrapping_mul(0x9e3779b97f4a7c15) >> 32) as u32;
            let nodes = &self.h.env;
            if let Some(id) = self.h.eids.register(nodes.len(), hash, |i| {
                nodes[i].jump[1] == env && nodes[i].slot == x
            }) {
                return id;
            }
        }
        // Most lookups fall within eight binders. Copy the parent's
        // prefix once on insertion instead of chasing links at each use.
        let rows = &self.h.env;
        let parent = rows[env as usize];
        let jump = [
            rows.len() as u32,
            env,
            parent.jump[1],
            parent.jump[2],
            parent.jump[3],
            parent.jump[4],
            parent.jump[5],
            parent.jump[6],
            parent.jump[7],
        ];
        let b = Binding {
            slot: x,
            sub: parent.sub,
            jump,
            pad: 0,
            top: merge(parent.top, self.top(x)),
        };
        if x == 1 {
            self.h.env[env as usize].pad = self.h.env.len() as u32;
        }
        self.binding(b)
    }
    #[inline]
    fn extend(&mut self, env: Env, x: V, body: E) -> Env {
        match self.p.uses[body as usize] & BVAR_MASK {
            0 => self.h.roots[self.h.env[env as usize].sub as usize],
            mask if mask & 1 == 0 => self.push(env, 1),
            _ => self.push(env, x),
        }
    }
    fn inst(&mut self, s: Scope, arg: V) -> R<V> {
        if s.0 & ABS != 0 {
            return self.replace(s.1, s.0 & !ABS, arg);
        }
        let env = self.extend(s.1, arg, s.0);
        self.eval(s.0, env)
    }
    #[inline(always)]
    fn head(&self, v: V) -> V {
        if let App(f, ..) = self.node(v) { f } else { v }
    }
    #[inline]
    fn slice(&self, v: V) -> &[V] {
        if let App(_, start, n) = self.node(v) {
            &self.h.args[start as usize..][..n as usize]
        } else {
            &[]
        }
    }
    #[inline]
    fn args(&self, v: V) -> Args {
        Args::from_slice(self.slice(v))
    }
    fn start(&mut self) -> R<()> {
        self.steps += 1;
        if self.steps >= self.budget {
            return Err(Error::unsupported("speculation budget"));
        }
        // Total CPU and memory belong to the caller's resource policy.
        // Keep the native stack guard separate from optional search budgets.
        if self.depth >= self.max_depth {
            return Err(Error::replay_limit(format!(
                "checker recursion depth {} reached ({DEPTH_SETTING})",
                self.max_depth
            )));
        }
        self.depth += 1;
        Ok(())
    }
    fn decl(&self, n: Name) -> R<Decl> {
        let ix = self.p.by_name[n as usize];
        require!(
            ix < self.limit,
            "unavailable constant {}",
            self.p.names.display(n)
        );
        Ok(self.p.decls[ix as usize])
    }
    #[inline]
    fn outer(&self, mut env: Env, i: u32) -> Env {
        let mut n = i;
        while n >= 8 {
            env = self.h.env[env as usize].jump[8];
            n -= 8
        }
        self.h.env[env as usize].jump[(n & 7) as usize]
    }
    #[inline(always)]
    fn slot(&self, env: Env, i: u32) -> R<V> {
        if i >= env {
            invalid!("loose bound variable {i}")
        }
        let env = self.outer(env, i);
        let v = self.h.env[env as usize].slot;
        require!(v != 0, "loose bound variable {i}");
        Ok(v)
    }
    #[inline(always)]
    fn eval(&mut self, e: E, env: Env) -> R<V> {
        let node = self.p.expr(e);
        if node.tag() == BVAR {
            return self.slot(env, node.b());
        }
        let usage = self.p.uses[e as usize];
        let key = if usage & BVAR_MASK != 0 {
            // All slots before the first set bit are unused. Compare the
            // exact remaining environment, not a hash or a sampled value.
            if usage & 1 != 0 {
                env
            } else {
                self.outer(env, usage.trailing_zeros())
            }
        } else if usage == 0 {
            0
        } else {
            self.h.env[env as usize].sub
        };
        let cache = self.h.eval.get(e, key);
        if cache != 0 {
            return Ok(cache);
        }
        if node.tag() == APP {
            self.eval_app(e, env, key, node)
        } else {
            self.evaluate(e, env, key, node)
        }
    }
    #[inline(always)]
    fn fixed<const N: usize>(&mut self, f: V, xs: &[V; N]) -> V {
        if let App(..) = self.node(f) {
            return self.apps(f, xs);
        }
        self.reg(f, xs)
    }
    // Keep the application spine walk independent of the larger evaluator
    // frame. It is the most frequent cache miss on large libraries.
    #[inline(never)]
    fn eval_app(&mut self, e: E, env: Env, key: Env, node: Expr) -> R<V> {
        self.start()?;
        let v = self.eval_call(node, env)?;
        self.depth -= 1;
        self.h.eval.put(e, key, v);
        Ok(v)
    }
    #[inline(always)]
    fn eval_call(&mut self, mut call: Expr, env: Env) -> R<V> {
        let last = self.eval(call.b(), env)?;
        let mut p = self.p.expr(call.a());
        if p.tag() != APP {
            let f = self.eval(call.a(), env)?;
            return Ok(self.fixed(f, &[last]));
        }
        let b = self.eval(p.b(), env)?;
        let mut f = p.a();
        p = self.p.expr(f);
        if p.tag() != APP {
            let head = self.eval(f, env)?;
            return Ok(self.fixed(head, &[b, last]));
        }
        let c = self.eval(p.b(), env)?;
        f = p.a();
        p = self.p.expr(f);
        if p.tag() != APP {
            let head = self.eval(f, env)?;
            return Ok(self.fixed(head, &[c, b, last]));
        }
        let d = self.eval(p.b(), env)?;
        f = p.a();
        p = self.p.expr(f);
        if p.tag() != APP {
            let head = self.eval(f, env)?;
            return Ok(self.fixed(head, &[d, c, b, last]));
        }
        let mut stack = [0; 16];
        stack[15] = last;
        stack[14] = b;
        stack[13] = c;
        stack[12] = d;
        call = p;
        for at in (0..12).rev() {
            stack[at] = self.eval(call.b(), env)?;
            let f = call.a();
            call = self.p.expr(f);
            if call.tag() != APP {
                let head = self.eval(f, env)?;
                return Ok(self.apps(head, &stack[at..]));
            }
        }
        let mut tail = Args::from_slice(&stack);
        tail.reverse();
        loop {
            tail.push(self.eval(call.b(), env)?);
            let f = call.a();
            call = self.p.expr(f);
            if call.tag() != APP {
                let head = self.eval(f, env)?;
                tail.reverse();
                return Ok(self.apps(head, &tail));
            }
        }
    }
    #[inline(never)]
    fn evaluate(&mut self, e: E, env: Env, key: Env, node: Expr) -> R<V> {
        let (a, b) = (node.a(), node.b());
        self.start()?;
        let val = match node.tag() {
            CONST => {
                let d = self.decl(a)?;
                let sub = self.h.env[env as usize].sub;
                require!(
                    self.p.lists.get(d.params).len() == self.p.lists.get(b).len(),
                    "incorrect universe arity for {}",
                    self.p.names.display(a)
                );
                let us = self.h.levels.apply(self.p, b, sub)?;
                Const(a, us)
            }
            SORT => Sort(
                self.h
                    .levels
                    .instantiate(self.p, b, self.h.env[env as usize].sub)?,
            ),
            LAM => Lam(self.eval(a, env)?, self.capture(b, env)?),
            PI => Pi(self.eval(a, env)?, self.capture(b, env)?),
            LET => {
                let (ty, x) = self.p.lets[a as usize];
                let ty = self.eval(ty, env)?;
                let v = self.eval(x, env)?;
                Let(self.v(LetDef(ty, v)), self.capture(b, env)?)
            }
            NAT if a == 0 => Small(b as u64),
            NAT => {
                let n = self.p.big[b as usize].load(self.fetch)?;
                if let Some(k) = num_traits::ToPrimitive::to_u64(n) {
                    Small(k)
                } else {
                    Big(b | ABS)
                }
            }
            STR => Str(b),
            PROJ => {
                let (n, i) = self.p.projections[a as usize];
                Proj(n, i, self.eval(b, env)?)
            }
            _ => invalid!("missing expression"),
        };
        self.depth -= 1;
        let v = self.v(val);
        self.h.eval.put(e, key, v);
        Ok(v)
    }
    // A binder in a synthesized type abstracts an already checked local.
    // Free variables are globally fresh within the heap. An older term cannot
    // contain this local and can be shared without a traversal.
    fn replace(&mut self, v: V, local: V, arg: V) -> R<V> {
        if v == local {
            return Ok(arg);
        }
        if v < local || arg == local {
            return Ok(v);
        }
        match self.node(local) {
            Local(i, _) if absent(self.top(v), i) => return Ok(v),
            LetDef(..) if !locals::has_definition(self.top(v)) => return Ok(v),
            _ => {}
        }
        if let Some(&r) = self.h.replaced.get(&(v, local, arg)) {
            return Ok(r);
        }
        self.start()?;
        let t = match self.node(v) {
            App(f, ..) => {
                let mut xs = self.args(v);
                let g = self.replace(f, local, arg)?;
                for x in &mut xs {
                    *x = self.replace(*x, local, arg)?
                }
                let r = self.apps(g, &xs);
                self.depth -= 1;
                self.h.replaced.insert((v, local, arg), r);
                return Ok(r);
            }
            Proj(n, i, x) => Proj(n, i, self.replace(x, local, arg)?),
            Lam(d, s) => Lam(
                self.replace(d, local, arg)?,
                self.replace_scope(s, local, arg)?,
            ),
            Pi(d, s) => Pi(
                self.replace(d, local, arg)?,
                self.replace_scope(s, local, arg)?,
            ),
            LetDef(d, x) => LetDef(self.replace(d, local, arg)?, self.replace(x, local, arg)?),
            Let(def, s) => {
                // This is a binder, not a reference. An inner let can
                // have the very same interned definition as the outer one.
                let def = if def == local {
                    def
                } else {
                    self.replace(def, local, arg)?
                };
                Let(def, self.replace_scope(s, local, arg)?)
            }
            t => t,
        };
        self.depth -= 1;
        let r = self.v(t);
        self.h.replaced.insert((v, local, arg), r);
        Ok(r)
    }
    // Conservative occurrence query used solely to avoid capture. A delayed
    // source term can only mention a local through its saved environment.
    fn captures(&self, v: V, y: V) -> bool {
        if v <= y {
            return v == y;
        }
        let Local(i, _) = self.node(y) else {
            unreachable!()
        };
        if absent(self.top(v), i) {
            return false;
        }
        let mut todo: Args = smallvec::smallvec![v];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(t) = todo.pop() {
            if t == y {
                return true;
            }
            if t < y || !seen.insert(t) {
                continue;
            }
            match self.node(t) {
                App(f, ..) => {
                    todo.push(f);
                    todo.extend_from_slice(self.slice(t))
                }
                Proj(_, _, a) => todo.push(a),
                LetDef(d, x) => todo.extend([d, x]),
                Lam(d, s) | Pi(d, s) | Let(d, s) => {
                    todo.push(d);
                    if s.0 & ABS != 0 {
                        if s.0 & !ABS != y {
                            todo.push(s.1)
                        }
                    } else {
                        let mut env = s.1;
                        while self.h.env[env as usize].slot != 0 {
                            let e = self.h.env[env as usize];
                            todo.push(e.slot);
                            env = e.jump[1]
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }
    fn replace_scope(&mut self, s: Scope, x: V, a: V) -> R<Scope> {
        if s.0 & ABS != 0 {
            let y = s.0 & !ABS;
            if x == y {
                return Ok(s);
            }
            // A binder token is a placeholder. Its updated domain is on
            // the Pi/Lam node. Rename only to avoid capturing the argument.
            if !self.captures(a, y) {
                return Ok(Scope(s.0, self.replace(s.1, x, a)?));
            }
            // Alpha-rename dependent binders along with their domain.
            let Local(_, ty) = self.node(y) else {
                unreachable!()
            };
            let d = self.replace(ty, x, a)?;
            let z = self.local(d);
            let t = self.replace(s.1, y, z)?;
            return Ok(Scope(ABS | z, self.replace(t, x, a)?));
        }
        let mut env = s.1;
        let mut args = Args::new();
        while self.h.env[env as usize].slot != 0 {
            let e = self.h.env[env as usize];
            args.push(self.replace(e.slot, x, a)?);
            env = e.jump[1];
        }
        for &k in args.iter().rev() {
            env = self.push(env, k)
        }
        Ok(Scope(s.0, env))
    }
    fn describe(&self, v: V, depth: u8) -> String {
        if depth == 0 {
            return format!("#{v}");
        }
        match self.node(v) {
            Const(n, _) => self.p.names.display(n),
            App(f, ..) => format!(
                "({} {})",
                self.describe(f, depth - 1),
                self.slice(v)
                    .iter()
                    .take(8)
                    .map(|&x| self.describe(x, depth - 1))
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            Local(i, _) => format!("x{i}"),
            Proj(n, i, x) => format!(
                "{}.{} {}",
                self.p.names.display(n),
                i,
                self.describe(x, depth - 1)
            ),
            LetDef(_, _) => format!("let#{v}"),
            t => format!("{t:?}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ancestor_lookups_match_a_linear_scope_across_jump_boundaries() {
        let mut p = Program::default();
        p.levels.extend([Level::Zero, Level::Param(1)]);
        p.lists.intern(&[]);
        let params = p.lists.intern(&[1]);
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let us = c.h.levels.lists.intern(&[0]);
        for root in [0, c.root(params, us)] {
            let mut slots = Vec::new();
            let mut envs = vec![root];
            let mut env = root;
            for depth in 0usize..=135 {
                for distance in 0..=depth + 2 {
                    let expected = envs[depth.saturating_sub(distance)];
                    assert_eq!(c.outer(env, distance as u32), expected);
                    let actual = c.slot(env, distance as u32);
                    if distance < depth {
                        assert_eq!(actual.unwrap(), slots[depth - 1 - distance]);
                    } else {
                        assert!(actual.is_err());
                    }
                }
                let x = if depth % 5 == 0 {
                    1
                } else {
                    c.v(Small(depth as u64))
                };
                let next = c.push(env, x);
                assert_eq!(c.push(env, x), next);
                slots.push(x);
                envs.push(next);
                env = next;
            }
        }
    }

    #[test]
    fn inferred_let_types_discharge_the_local_under_binders() {
        // let A : Type := Prop; fun x : A => x
        let mut p = Program::default();
        p.exprs.extend([
            Expr::new(BVAR, 0, 0),
            Expr::new(LAM, 0, 0),
            Expr::new(BVAR, 0, 1),
        ]);
        p.uses.extend([1, 1, 2]);
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let prop = c.v(Sort(0));
        let ty = c.v(Sort(1));
        let def = c.v(LetDef(ty, prop));
        let term = c.v(Let(def, Scope(1, 0)));
        let known = c.known_type(term).unwrap();
        let inferred = c.infer(term).unwrap();
        let x = c.local(prop);
        for t in [known, inferred] {
            let (domain, body) = c.pi(t).unwrap();
            assert_eq!(domain, prop);
            assert_eq!(c.inst(body, x).unwrap(), prop);
        }

        // An identical inner definition can share the descriptor. Only
        // the captured occurrence of A belongs to the outer binder.
        let env = c.push(0, def);
        let inner = c.v(Let(def, Scope(2, env)));
        let replaced = c.replace(inner, def, prop).unwrap();
        let Let(binder, scope) = c.node(replaced) else {
            unreachable!()
        };
        assert_eq!(binder, def);
        assert_eq!(c.inst(scope, def).unwrap(), prop);
    }

    #[test]
    fn closure_capture_preserves_slots_on_both_sides_of_the_short_mask() {
        let mut p = Program::default();
        for n in 1..=128 {
            p.exprs.push(Expr::new(BVAR, 0, n));
            p.uses.push(if n < HIGH.trailing_zeros() {
                1 << n
            } else {
                HIGH
            });
        }
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let outer = c.v(Small(43));
        let inner = c.v(Small(47));
        let bound = c.v(Small(51));
        let mut env = c.push(0, outer);
        for e in 0..128 {
            let scope = c.capture(e, env).unwrap();
            assert_eq!(c.inst(scope, bound).unwrap(), outer);
            env = c.push(env, inner);
        }
    }

    #[test]
    fn evaluation_keys_keep_all_observable_slots() {
        let mut p = Program::default();
        p.exprs.extend([
            Expr::new(BVAR, 0, 5),
            Expr::new(NAT, 0, 7),
            Expr::new(APP, 0, 1),
        ]);
        p.uses.extend([32, 0, 32]);
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        let a = c.v(Small(21));
        let b = c.v(Small(22));
        let mut run = |used, unused| {
            let mut env = c.push(0, used);
            for _ in 0..5 {
                env = c.push(env, unused);
            }
            let v = c.eval(2, env).unwrap();
            (c.head(v), c.h.eval.len())
        };
        let (v, writes) = run(a, a);
        assert_eq!(v, a);
        assert_eq!(run(a, b), (a, writes));
        assert_eq!(run(b, a).0, b);
        assert!(c.eval(2, 0).is_err());
    }

    #[test]
    fn a_conservative_free_slot_mask_cannot_erase_universe_substitution() {
        let mut p = Program::default();
        p.levels.extend([Level::Zero, Level::Param(1)]);
        p.lists.intern(&[]);
        let params = p.lists.intern(&[1]);
        p.exprs.push(Expr::new(SORT, 0, 1));
        // Simulate a saturated mask after discharging the actual binder.
        p.uses.push(OPEN_LEVELS | HIGH);
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        for u in [0, 1, 0] {
            let us = c.h.levels.lists.intern(&[u]);
            let root = c.root(params, us);
            let env = c.push(root, 1);
            let v = c.eval(0, env).unwrap();
            assert_eq!(c.node(v), Sort(u));
            assert!(c.slot(env, 1).is_err());
        }
    }

    #[test]
    fn cumulative_steps_are_statistics_except_during_speculation() {
        let p = Program::default();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);
        c.steps = 1_000_000_000;
        c.start().unwrap();
        assert_eq!(c.steps, 1_000_000_001);
        c.budget = c.steps + 1;
        assert_eq!(c.start().unwrap_err().kind(), crate::ErrorKind::Unsupported);
        c.budget = u64::MAX;
        c.start().unwrap();
        c.depth = c.max_depth;
        assert!(c.start().is_err());
    }

    #[test]
    fn capture_avoiding_substitution_alpha_renames_bound_local() {
        let p = Program::default();
        let naturals = compute::Naturals::default();
        let mut c = Check::for_test(&p, &naturals);

        let prop = c.v(Sort(0));
        let x = c.local(prop);
        let y = c.local(prop);
        // Build `fun (y : Prop) => (x y)` as an abstracted Lam over y.
        let body = c.app(x, y);
        let lam = c.abstract_lam(y, body);
        // Substitute x := y into `fun (y : Prop) => x y`.
        // Without alpha-renaming, this would capture y and become `fun y => y y`.
        // With capture-avoidance, applying the result to z must yield `y z`, not `z z`.
        let substituted = c.replace(lam, x, y).unwrap();
        let Lam(_, scope) = c.node(substituted) else {
            unreachable!()
        };
        let z = c.local(prop);
        let applied = c.inst(scope, z).unwrap();
        let expected = c.app(y, z);
        let captured = c.app(z, z);
        assert_eq!(applied, expected);
        assert_ne!(applied, captured);
    }
}
