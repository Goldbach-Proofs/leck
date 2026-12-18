//! Validate all four primitives against independently constructed types.
//! Quotient reduction is only available for these declaration kinds.
use super::*;

// Zero-based major premise of Quot.lift or Quot.ind. The lift also
// takes a proof that the function respects the relation.
pub(super) fn major_pos(k: u8) -> usize {
    if k == 2 { 5 } else { 4 }
}

impl Check<'_> {
    fn quotient_name(&self, name: &str, k: u8) -> R<Name> {
        let n = self
            .p
            .names
            .lookup(name)
            .ok_or_else(|| Error::invalid(format!("missing {name}")))?;
        require!(
            matches!(self.decl(n)?.kind,Kind::Quot(j) if j==k),
            "wrong {name} declaration"
        );
        Ok(n)
    }
    fn quotient_eq(&mut self) -> R<Name> {
        let eq = self
            .p
            .names
            .lookup("Eq")
            .ok_or_else(|| Error::invalid("quotients need Eq"))?;
        let d = self.decl(eq)?;
        let Some(i) = self.p.ind(eq) else {
            invalid!("Eq is not inductive")
        };
        require!(
            self.p.lists.get(d.params).len() == 1 && i.ctors.len() == 1,
            "wrong Eq shape"
        );
        let (us, env) = self.fresh(d);
        let alpha = self.v(Sort(self.h.levels.lists.get(us)[0]));
        let a = self.local(alpha);
        let x = self.local(a);
        let y = self.local(a);
        let prop = self.v(Sort(0));
        let expected = self.pis(&[a, x, y], prop);
        let ty = self.eval(d.ty, env)?;
        require!(self.same_syntax(expected, ty)?, "wrong Eq type");
        let refl = self.const_type(i.ctors[0], us)?;
        let c = self.v(Const(eq, us));
        let r = self.apps(c, &[a, x, x]);
        let expected = self.pis(&[a, x], r);
        require!(self.same_syntax(expected, refl)?, "wrong Eq constructor");
        Ok(eq)
    }
    pub(super) fn quotient(&mut self, d: Decl, k: u8, ty: V) -> R<()> {
        let name = match k {
            0 => "Quot",
            1 => "Quot.mk",
            2 => "Quot.lift",
            3 => "Quot.ind",
            _ => invalid!("unknown quotient kind"),
        };
        require!(
            self.p.names.lookup(name) == Some(d.name),
            "unexpected quotient primitive"
        );
        let ps = self.p.lists.get(d.params);
        require!(
            ps.len() == if k == 2 { 2 } else { 1 },
            "wrong number of quotient universes"
        );
        let u = self.h.levels.param(ps[0]);
        let su = self.v(Sort(u));
        let a = self.local(su);
        let x = self.local(a);
        let y = self.local(a);
        let prop = self.v(Sort(0));
        let rel = self.pis(&[x, y], prop);
        let r = self.local(rel);
        let expected = if k == 0 {
            self.pis(&[a, r], su)
        } else {
            let q = self.quotient_name("Quot", 0)?;
            let us = self.h.levels.lists.intern(&[u]);
            let c = self.v(Const(q, us));
            let cls = self.apps(c, &[a, r]);
            let obj = self.local(cls);
            if k == 1 {
                self.pis(&[a, r, x], cls)
            } else if k == 2 {
                let eq = self.quotient_eq()?;
                let v = self.h.levels.param(ps[1]);
                let vs = self.h.levels.lists.intern(&[v]);
                let sv = self.v(Sort(v));
                let b = self.local(sv);
                let arr = self.abstract_pi(x, b);
                let f = self.local(arr);
                let fx = self.app(f, x);
                let fy = self.app(f, y);
                let e = self.v(Const(eq, vs));
                let same = self.apps(e, &[b, fx, fy]);
                let related = self.apps(r, &[x, y]);
                let proof = self.local(related);
                let respects = self.pis(&[x, y, proof], same);
                let h = self.local(respects);
                self.pis(&[a, r, b, f, h, obj], b)
            } else {
                let mk = self.quotient_name("Quot.mk", 1)?;
                let ctor = self.v(Const(mk, us));
                let image = self.apps(ctor, &[a, r, x]);
                let pred = self.abstract_pi(obj, prop);
                let b = self.local(pred);
                let holds = self.app(b, image);
                let all = self.abstract_pi(x, holds);
                let h = self.local(all);
                let result = self.app(b, obj);
                self.pis(&[a, r, b, h, obj], result)
            }
        };
        require!(self.same_syntax(expected, ty)?, "wrong type of {name}");
        Ok(())
    }
}
