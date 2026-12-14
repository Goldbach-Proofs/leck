//! A worker sees a shared, immutable program and moves forward through its
//! declarations. All values, substitutions and equality judgments are local.
//! A group can use exactly the preceding groups, plus the parts of an inductive
//! block that have already become available.
use crate::{Error,R,level::Levels,syntax::*};
use num_bigint::BigUint;
use rustc_hash::FxHashMap as Map;
use smallvec::SmallVec;
use std::sync::atomic::{AtomicUsize,Ordering};

mod equality;
mod index;
use index::{Index,ValueCache};
mod inductive;
mod infer;
mod reduce;
mod primitive;
mod compute;
mod quotient;

pub(super) type V=u32;
type Env=u32;
type Args=SmallVec<[V;8]>;
const ABS:u32=1<<31;

/// A binder is either a delayed source expression with its lexical
/// environment, or an abstraction of a checked value over a fresh local.
#[derive(Clone,Copy,Debug,PartialEq,Eq,Hash)]
struct Scope(u32,u32);
#[derive(Clone,Copy,Debug,PartialEq,Eq,Hash)]
enum Val {
    Sort(U), Local(u32,V), Const(Name,List),
    App(V,V), Pi(V,Scope), Lam(V,Scope),
    Let(V,V,V), Proj(Name,u32,V),
    Small(u64), Big(u32), Str(u32),
}
use Val::*;
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Binding {tail: Env, slot: V, sub:u32}

#[derive(Clone,Copy,Debug,Default)]
struct Memo {
    ty:V,
    core:V,
    wh:V,
    head:V,
    top:u32,
}
#[derive(Default)]
struct Heap {
    val:Vec<Val>,
    memo:Vec<Memo>,
    ids:Index,
    env:Vec<Binding>,
    env_top:Vec<u32>,
    free:Map<E,u128>,
    eids:Index,
    eval:ValueCache,
    replaced:Map<(V,V,V),V>,
    big:Vec<BigUint>,
    equal:Map<(V,V),bool>,
    checked_binders:Map<V,V>,
    known:Map<V,V>,
    levels:Levels,
    unique:u32,
}
impl Heap {
    fn new()->Self{
        let mut s=Self{levels:Levels::new(),..Self::default()};
        s.val.push(Sort(0));s.memo.push(Memo::default());
        s.env_top.push(0);
        s.env.push(Binding{tail:0, slot:0, sub:0});
        s
    }
}

struct Check<'a> {
    p:&'a Program,
    h:Heap,
    limit:u32,
    prim:primitive::Primitives,
    depth:u32,
    steps:u64,
    budget:u64,
    trace:bool,
}

impl Program {
 pub fn check(&self,jobs:usize)->R<()>{
    use std::thread;
    let next=AtomicUsize::new(0);
    let count=self.groups.len();
    let chunk=if count<4096{1}else{6};
    let workers=jobs.clamp(1,256).min((count/32).max(1));
    thread::scope(|scope| {
        let mut joins=Vec::new();
        let prim=primitive::Primitives::new(self);
        let trace=std::env::var_os("LECK_KERNEL_TRACE").is_some();
        let debug=std::env::var("LECK_TRACE_EQ").ok();
        for worker in 0..workers {
            let next=&next;let debug=debug.clone();
            let prim=prim.clone();
            let t=thread::Builder::new().name(format!("kernel-{worker}")).stack_size(192*1024*1024)
              .spawn_scoped(scope,move ||->R<()>{
                 let mut stats_values=([0usize;7],0u64);
                 let stats=std::env::var_os("LECK_KERNEL_STATS").is_some();
                 let mut total=0u64;
                 let mut check=Check{p:self,h:Heap::new(),limit:0,prim,depth:0,steps:0,budget:u64::MAX,trace};
                 loop{
                     let lo=next.fetch_add(chunk,Ordering::Relaxed);
                     if lo>=count {break}
                     for i in lo..(lo+chunk).min(count){
                         if next.load(Ordering::Relaxed)>count+16384 {return Ok(())}
                         let group=self.groups[i];
                         let decl=self.decls[group.first as usize];
                         if trace{eprintln!("#{i} {}",self.names.display(decl.name))}
                         check.trace=debug.as_ref().is_some_and(|s|self.names.display(decl.name).contains(s));
                         check.steps=0;check.depth=0;check.limit=group.first;
                         let result = match decl.kind {
                            Kind::Ind(_)=>check.inductive(group),
                            _=>check.declaration(decl),
                         };
                         if let Err(err)=result{
                             next.store(count+65536,Ordering::Relaxed);
                             return Err(err.at(self.names.display(decl.name)))
                         }
                         total+=check.steps;
                         if stats && check.steps>=125000 {eprintln!("ST {} {} {}",check.steps,check.h.val.len(),self.names.display(decl.name))}
                         if check.h.val.len()>350_000 || check.h.eval.len()>700_000 {
                            if stats {let h=&check.h;stats_values.1+=1;
                                for (s,n) in stats_values.0.iter_mut().zip([h.val.len(),h.env.len(),h.eval.len(),h.unique as usize,h.equal.len(),h.known.len(),h.replaced.len()]){*s+=n}
                            }
                            check.h=Heap::new()
                         }
                     }
                 }
                 if stats {eprintln!("TOTAL {worker} {total} {stats_values:?}")}
                 Ok(())
              }).map_err(|e|Error::unsupported(format!("start worker: {e}")))?;
            joins.push(t)
        }
        let mut first=None;
        for j in joins {
            let result=j.join().unwrap_or_else(|_|Err(Error::Internal("thread panicked".to_string())));
            if let Err(e)=result && first.is_none(){first=Some(e)}
        }
        first.map_or(Ok(()),Err)
    })
 }
}

impl Check<'_>{
 #[inline]fn node(&self,v:V)->Val{self.h.val[v as usize]}
 #[inline]fn v(&mut self,t:Val)->V{
    if let Some(v)=self.h.ids.insert(&self.h.val,t){return v}
    let i=self.h.val.len() as V;
    let head=if let App(f,_)=t {self.h.memo[f as usize].head}else{i};
    let top=match t {
        Local(i,ty)=>self.top(ty).max(i&!ABS),
        App(a,b)=>self.top(a).max(self.top(b)),
        Proj(_,_,x)=>self.top(x),
        Pi(d,s)|Lam(d,s)=>self.top(d).max(self.scope_top(s)),
        Let(d,x,b)=>self.top(d).max(self.top(x)).max(self.top(b)),
        _=>0
    };
    self.h.memo.push(Memo{head,top,..Default::default()});
    self.h.val.push(t);
    i
 }
 #[inline]fn app(&mut self,a:V,b:V)->V{self.v(App(a,b))}
 fn apps(&mut self,mut f:V,xs:&[V])->V {for &x in xs {f=self.app(f,x)} f}
 fn local(&mut self,t:V)->V{
    self.h.unique+=1;self.v(Local(ABS|self.h.unique,t))
 }
 #[inline]fn top(&self,v:V)->u32 {self.h.memo[v as usize].top}
 #[inline]fn scope_top(&self,s:Scope)->u32{
    if s.0&ABS!=0 {self.top(s.1).max(self.top(s.0&!ABS))} else {self.h.env_top[s.1 as usize]}
 }
 // Locals are interchangeable after weakening. Taking a level above all
 // free variables of both operands preserves freshness and shares repeated
 // checks under equivalent binders.
 #[inline]fn eigen(&mut self,domain:V,top:u32)->V{
    self.v(Local(top.max(self.top(domain))+1,domain))
 }
 fn abstract_pi(&mut self,x:V,b:V)->V{
    let Local(_,ty)=self.node(x) else{unreachable!()};
    self.v(Pi(ty,Scope(ABS|x,b)))
 }
 fn pis(&mut self,xs:&[V],mut t:V)->V{for &x in xs.iter().rev(){t=self.abstract_pi(x,t)} t}
 fn lams(&mut self,xs:&[V],mut t:V)->V{for &x in xs.iter().rev(){t=self.abstract_lam(x,t)} t}
 fn abstract_lam(&mut self,x:V,b:V)->V{
    let Local(_,ty)=self.node(x) else{unreachable!()};
    self.v(Lam(ty,Scope(ABS|x,b)))
 }
 #[inline]fn binding(&mut self,b:Binding)->Env {
    if let Some(v)=self.h.eids.insert(&self.h.env,b){return v}
    let id=self.h.env.len() as Env;
    self.h.env_top.push(self.h.env_top[b.tail as usize].max(self.top(b.slot)));
    self.h.env.push(b);id
 }
 fn root(&mut self,params:List,us:List)->Env{
    if params==0&&us==0 {return 0}
    let sub=self.h.levels.bind(params,us);
    self.binding(Binding{tail:0,slot:0,sub})
 }
 fn fresh(&mut self,d:Decl)->(List,Env){
    let args=self.h.levels.fresh(self.p,d.params);
    (args,self.root(d.params,args))
 }
 #[inline]fn push(&mut self,env:Env,x:V)->Env{
    self.binding(Binding{tail:env,slot:x,sub:self.h.env[env as usize].sub})
 }
 fn inst(&mut self,s:Scope,arg:V)->R<V>{
    if s.0&ABS!=0 {return self.replace(s.1,s.0&!ABS,arg)}
    let env=self.push(s.1,arg);
    self.eval(s.0,env)
 }
 #[inline]fn head(&self,v:V)->V{self.h.memo[v as usize].head}
 fn args(&self,mut e:V)->Args{
    let mut a=Args::new();
    while let App(f,x)=self.node(e){a.push(x);e=f}
    a.reverse();
    a
 }
 fn start(&mut self)->R<()>{
    self.steps+=1;
    if self.steps>=self.budget {return Err(Error::unsupported("speculation budget"))}
    if self.steps>800_000_000 || self.depth>=65536 || self.h.val.len()>12_000_000 {
        return Err(Error::unsupported(format!("kernel work limit ({} values, {} steps, {} deep)",self.h.val.len(),self.steps,self.depth)))
    }
    self.depth+=1;Ok(())
 }
 fn decl(&self,n:Name)->R<Decl>{
    let ix=self.p.by_name[n as usize];
    require!(ix<self.limit,"unavailable constant {}",self.p.names.display(n));
    Ok(self.p.decls[ix as usize])
 }
 #[inline]
 fn slot(&self,mut env:Env,i:u32)->R<V>{
    for _ in 0..i {
        let row=self.h.env[env as usize];
        require!(row.slot!=0,"loose bound variable {i}");
        env=row.tail
    }
    let v=self.h.env[env as usize].slot;
    require!(v!=0,"loose bound variable {i}");
    Ok(v)
 }
 fn free_mask(&mut self,e:E,depth:u16)->u128{
    let small=self.p.uses[e as usize]&127;
    if small!=127{return small as u128}
    if depth==0{return u128::MAX}
    if let Some(&m)=self.h.free.get(&e){return m}
    let node=self.p.expr(e);
    let (a,b)=(node.a(),node.b());
    let outer=|m|if m==u128::MAX{m}else{m>>1};
    let mask=match node.tag(){
        BVAR=>if b<127{1<<b}else{u128::MAX},
        APP=>self.free_mask(a,depth-1)|self.free_mask(b,depth-1),
        PI|LAM=>self.free_mask(a,depth-1)|outer(self.free_mask(b,depth-1)),
        PROJ=>self.free_mask(b,depth-1),
        LET=>{
            let (t,x)=self.p.lets[a as usize];
            self.free_mask(t,depth-1)|self.free_mask(x,depth-1)|outer(self.free_mask(b,depth-1))
        }
        _=>0
    };
    self.h.free.insert(e,mask);
    mask
 }
 fn capture(&mut self,e:E,env:Env)->R<Scope>{
    let needs=self.p.uses[e as usize];
    if env==0{return Ok(Scope(e,env))}
    let mask=self.free_mask(e,192);
    if mask==u128::MAX{return Ok(Scope(e,env))}
    let sub=if needs>=128{self.h.env[env as usize].sub}else{0};
    let mut scope=if sub==0{0}else{self.binding(Binding{tail:0,slot:0,sub})};
    let mut fields=mask>>1;
    let mut old=env;
    let mut xs=Args::new();
    while fields!=0{
        let row=self.h.env[old as usize];
        require!(row.slot!=0,"escaping bound variable");
        xs.push(if fields&1==0{self.v(Sort(0))}else{row.slot});
        old=row.tail;fields>>=1
    }
    for &x in xs.iter().rev(){scope=self.push(scope,x)}
    Ok(Scope(e,scope))
 }
 fn eval(&mut self,e:E,env:Env)->R<V>{
    let usage=self.p.uses[e as usize];
    let node=self.p.expr(e);
    let (a,b)=(node.a(),node.b());
    if node.tag()==BVAR{return self.slot(env,b)}
    let key=if usage==0{0}else if usage==128{self.h.env[env as usize].sub}
        else if usage.is_power_of_two(){self.slot(env,usage.trailing_zeros())?}
        else if usage==127&&self.free_mask(e,192).is_power_of_two(){let ix=self.free_mask(e,192).trailing_zeros();self.slot(env,ix)?}
        else{env};
    let cache=self.h.eval.get(e,key);if cache!=0{return Ok(cache)}
    self.start()?;
    let val=match node.tag(){
        CONST=>{
            let d=self.decl(a)?;
            let sub=self.h.env[env as usize].sub;
            require!(self.p.lists.get(d.params).len()==self.p.lists.get(b).len(),"incorrect universe arity for {}",self.p.names.display(a));
            let us=self.h.levels.apply(self.p,b,sub)?;
            Const(a,us)
        }
        SORT=>Sort(self.h.levels.instantiate(self.p,b,self.h.env[env as usize].sub)?),
        APP=>App(self.eval(a,env)?,self.eval(b,env)?),
        LAM=>Lam(self.eval(a,env)?,self.capture(b,env)?),
        PI=>Pi(self.eval(a,env)?,self.capture(b,env)?),
        LET=>{
            let (ty,x)=self.p.lets[a as usize];
            let ty=self.eval(ty,env)?;let v=self.eval(x,env)?;
            let env2=self.push(env,v);
            Let(ty,v,self.eval(b,env2)?)
        }
        NAT if a==0=>Small(b as u64),
        NAT=>{
            let n=&self.p.big[b as usize];
            if let Some(k)=num_traits::ToPrimitive::to_u64(n){Small(k)}else{
                let id=self.h.big.len() as u32;
                self.h.big.push(n.clone());
                Big(id)
            }
        }
        STR=>Str(b),
        PROJ=>{let (n,i)=self.p.projections[a as usize];Proj(n,i,self.eval(b,env)?)}
        _=>invalid!("missing expression")
    };
    self.depth-=1;
    let v=self.v(val);
    self.h.eval.put(e,key,v);Ok(v)
 }
 // A binder in a synthesized type abstracts an already checked local.
 // Free variables are globally fresh within the heap. An older term cannot
 // contain this local and can be shared without a traversal.
 fn replace(&mut self,v:V,local:V,arg:V)->R<V>{
    if v==local{return Ok(arg)}
    if v<local||arg==local{return Ok(v)}
    if let Some(&r)=self.h.replaced.get(&(v,local,arg)){return Ok(r)}
    self.start()?;
    let t=match self.node(v){
        App(f,a)=>App(self.replace(f,local,arg)?,self.replace(a,local,arg)?),
        Proj(n,i,x)=>Proj(n,i,self.replace(x,local,arg)?),
        Lam(d,s)=>Lam(self.replace(d,local,arg)?,self.replace_scope(s,local,arg)?),
        Pi(d,s)=>Pi(self.replace(d,local,arg)?,self.replace_scope(s,local,arg)?),
        Let(d,x,b)=>Let(self.replace(d,local,arg)?,self.replace(x,local,arg)?,self.replace(b,local,arg)?),
        t=>t,
    };
    self.depth-=1;
    let r=self.v(t);
    self.h.replaced.insert((v,local,arg),r);
    Ok(r)
 }
 // Conservative occurrence query used solely to avoid capture. A delayed
 // source term can only mention a local through its saved environment.
 fn captures(&self,v:V,y:V)->bool{
    if v<=y{return v==y}
    let Local(i,_)=self.node(y) else{unreachable!()};
    if i&ABS==0 && self.top(v)<i{return false}
    let mut todo:Args=smallvec::smallvec![v];
    let mut seen=rustc_hash::FxHashSet::default();
    while let Some(t)=todo.pop(){
        if t==y{return true}
        if t<y||!seen.insert(t){continue}
        match self.node(t){
            App(f,a)=>todo.extend([f,a]),Proj(_,_,a)=>todo.push(a),
            Let(d,x,b)=>todo.extend([d,x,b]),
            Lam(d,s)|Pi(d,s)=>{
                todo.push(d);
                if s.0&ABS!=0{if s.0&!ABS!=y{todo.push(s.1)}}
                else{
                    let mut env=s.1;
                    while self.h.env[env as usize].slot!=0{
                        let e=self.h.env[env as usize];
                        todo.push(e.slot);env=e.tail
                    }
                }
            }
            _=>{}
        }
    }
    false
 }
 fn replace_scope(&mut self,s:Scope,x:V,a:V)->R<Scope>{
    if s.0&ABS!=0{
        let y=s.0&!ABS;
        if x==y{return Ok(s)}
        // A binder token is a placeholder. Its updated domain is on
        // the Pi/Lam node. Rename only to avoid capturing the argument.
        if !self.captures(a,y){return Ok(Scope(s.0,self.replace(s.1,x,a)?))}
        // Alpha-rename dependent binders along with their domain.
        let Local(_,ty)=self.node(y) else{unreachable!()};
        let d=self.replace(ty,x,a)?;
        let z=self.local(d);
        let t=self.replace(s.1,y,z)?;
        return Ok(Scope(ABS|z,self.replace(t,x,a)?))
    }
    let mut env=s.1;
    let mut args=Args::new();
    while self.h.env[env as usize].slot!=0{
        let e=self.h.env[env as usize];
        args.push(self.replace(e.slot,x,a)?);
        env=e.tail;
    }
    for &k in args.iter().rev(){env=self.push(env,k)}
    Ok(Scope(s.0,env))
 }
 fn describe(&self,v:V,depth:u8)->String {
    if depth==0{return format!("#{v}")}
    match self.node(v) {
        Const(n,_)=>self.p.names.display(n),
        App(f,a)=>format!("({} {})",self.describe(f,depth-1),self.describe(a,depth-1)),
        Local(i,_)=>format!("x{i}"),
        Proj(n,i,x)=>format!("{}.{} {}",self.p.names.display(n),i,self.describe(x,depth-1)),
        Let(_,_,b)=>self.describe(b,depth-1),
        t=>format!("{t:?}")
    }
 }
}
