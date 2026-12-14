//! Build inductive groups and a topological order from exact references.
//! The trusted prefix comes from the worker, never from name heuristics.
use super::*;
use std::collections::VecDeque;

fn index(p: &Program, n: Name) -> R<usize> {
    let i = p.by_name[n as usize];
    require!(i != NONE, "missing declaration {}", p.names.display(n));
    Ok(i as usize)
}
fn families(p: &Program, count: usize, blocks: &[List]) -> R<Vec<Vec<usize>>> {
    let mut members = vec![Vec::new(); blocks.len()];
    for (i, d) in p.decls.iter().enumerate() {
        let k = match d.kind {
            Kind::Ind(_) | Kind::Rec(_) => i,
            Kind::Ctor(c) => index(p, p.ctors[c as usize].induct)?,
            _ => {
                members[i].push(i);
                continue;
            }
        };
        let names = p.lists.get(blocks[k]);
        let &first = names
            .first()
            .ok_or_else(|| Error::invalid("empty inductive family"))?;
        let owner = index(p, first)?;
        require!(
            matches!(p.decls[owner].kind, Kind::Ind(_))
                && blocks[owner] == blocks[k]
                && (owner < count) == (i < count),
            "inconsistent inductive family"
        );
        members[owner].push(i)
    }
    for (owner, group) in members.iter_mut().enumerate() {
        if group.is_empty() || !matches!(p.decls[owner].kind, Kind::Ind(_)) {
            continue;
        }
        let names = p.lists.get(blocks[owner]);
        if names.len() > 4096 {
            return Err(Error::unsupported("mutual inductive group size"));
        }
        group.sort_by_key(|&k| match p.decls[k].kind {
            Kind::Ind(_) => names
                .iter()
                .position(|&n| n == p.decls[k].name)
                .unwrap_or(usize::MAX),
            Kind::Ctor(_) => names.len(),
            _ => names.len() + 1,
        });
        require!(
            group
                .iter()
                .map(|&k| p.decls[k])
                .take_while(|d| matches!(d.kind, Kind::Ind(_)))
                .map(|d| d.name)
                .eq(names.iter().copied()),
            "incomplete inductive family"
        )
    }
    Ok(members)
}

fn roots(p: &Program, d: Decl, stack: &mut Vec<E>) {
    stack.push(d.ty);
    match d.kind {
        Kind::Thm(e) | Kind::Opaque(e) | Kind::Def { rhs: e, .. } => stack.push(e),
        Kind::Rec(i) => stack.extend(p.recs[i as usize].rules.iter().map(|r| r.rhs)),
        _ => {}
    }
}

fn edges(
    p: &Program,
    group: &[usize],
    visited: &mut [usize],
    stack: &mut Vec<E>,
    mut edge: impl FnMut(Name) -> R<()>,
) -> R<()> {
    for &i in group {
        roots(p, p.decls[i], stack)
    }
    while let Some(e) = stack.pop() {
        if visited[e as usize] == group[0] {
            continue;
        }
        visited[e as usize] = group[0];
        let x = p.expr(e);
        match x.tag() {
            CONST => edge(x.a())?,
            APP | PI | LAM => stack.extend([x.a(), x.b()]),
            LET => {
                let (d, v) = p.lets[x.a() as usize];
                stack.extend([d, v, x.b()])
            }
            PROJ => {
                edge(p.projections[x.a() as usize].0)?;
                stack.push(x.b())
            }
            NAT | STR => {
                let name = if x.tag() == NAT { "Nat" } else { "String" };
                edge(
                    p.names
                        .lookup(name)
                        .ok_or_else(|| Error::invalid("missing literal type"))?,
                )?
            }
            _ => {}
        }
    }
    Ok(())
}

pub(super) fn build(p: &mut Program, count: usize, blocks: &[List]) -> R<usize> {
    let groups = families(p, count, blocks)?;
    for (i, group) in groups.iter().enumerate() {
        for &k in group {
            p.decls[k].group = i as u32
        }
    }
    let mut todo = VecDeque::new();
    let mut seen = vec![usize::MAX; p.exprs.len()];
    let mut users = vec![Vec::new(); count];
    let mut degree = vec![0; count];
    let mut stack = Vec::new();
    let mut order = Vec::new();
    for (i, group) in groups.iter().enumerate() {
        if group.is_empty() {
            continue;
        }
        edges(p, group, &mut seen, &mut stack, |n| {
            let dep = p.decls[index(p, n)?].group as usize;
            if dep < count && dep != i {
                require!(i < count, "an import depends on a target declaration");
                if users[dep].last() != Some(&i) {
                    users[dep].push(i);
                    degree[i] += 1;
                }
            }
            Ok(())
        })?;
        if i >= count {
            order.push(i)
        } else if degree[i] == 0 {
            todo.push_back(i)
        }
    }
    let start = order.len();
    while let Some(i) = todo.pop_front() {
        order.push(i);
        for &user in &users[i] {
            degree[user] -= 1;
            if degree[user] == 0 {
                todo.push_back(user)
            }
        }
    }
    let mut out = Vec::with_capacity(p.decls.len());
    for i in order {
        let first = out.len() as u32;
        for &k in &groups[i] {
            let mut d = p.decls[k];
            d.group = p.groups.len() as u32;
            p.by_name[d.name as usize] = out.len() as u32;
            out.push(d)
        }
        p.groups.push(Group {
            first,
            end: out.len() as u32,
        });
    }
    require!(
        out.len() == p.decls.len(),
        "cyclic local declaration dependencies"
    );
    p.decls = out;
    Ok(start)
}
