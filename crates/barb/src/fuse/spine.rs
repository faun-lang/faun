//! Fuse a recursive normalization with a structural append on the
//! right spine. Each node is built once, even for a left-heavy input.
//! For a matching constructor C:
//!   norm(C(a,b)) = append(norm(a), norm(b)) = into(a, norm(b))
//!   into(C(a,b), z) = into(a, into(b,z))
//! Other constructors keep their own root after normalization.
use crate::{Atom, Body, CtorId, Expr, FnId, Local, Program, walk};

fn at(i: usize) -> Atom {
    Atom(Local::at(i))
}

pub(super) fn fuse(p: &mut Program) {
    for id in p.function_ids() {
        if let Some(roots) = roots(p, id) {
            build(p, id, &roots);
        }
    }
}

fn roots(p: &Program, id: FnId) -> Option<Vec<CtorId>> {
    let ty = p.function(id).result;
    if p.params(id) != [ty] {
        return None;
    }
    let input = walk::top_match(p, p.function(id).body()?)?;
    let mut found = Vec::new();
    for arm in p.arms(input.arms) {
        let body = arm.body;
        if p.bindings(body.bindings).is_empty()
            && matches!(p.expr(body.tail),Expr::Atom(x) if x==at(0))
        {
            continue;
        }
        let [first, second] = *p.bindings(body.bindings) else {
            return None;
        };
        let Expr::Call(append, args) = p.expr(body.tail) else {
            return None;
        };
        if p.fields(arm.ctor) != [ty, ty]
            || p.atoms(args) != [at(3), at(4)]
            || !matches!(p.expr(first), Expr::Call(f, a) if f == id && p.atoms(a) == [at(1)])
            || !matches!(p.expr(second), Expr::Call(f, a) if f == id && p.atoms(a) == [at(2)])
        {
            return None;
        }
        spine(p, append, arm.ctor)?;
        found.push(arm.ctor);
    }
    (!found.is_empty() && found.len() <= 4).then_some(found)
}

fn spine(p: &Program, id: FnId, root: CtorId) -> Option<()> {
    let input = walk::top_match(p, p.function(id).body()?)?;
    if input.subject != 0 {
        return None;
    }
    for arm in p.arms(input.arms) {
        let Body { bindings, tail } = arm.body;
        let Expr::Con(c, fields) = p.expr(tail) else {
            return None;
        };
        if c != root {
            return None;
        }
        if arm.ctor == root {
            let [call] = *p.bindings(bindings) else {
                return None;
            };
            if !matches!(p.expr(call), Expr::Call(f, a) if f == id && p.atoms(a) == [at(3), at(1)])
                || p.atoms(fields) != [at(2), at(4)]
            {
                return None;
            }
        } else if !p.bindings(bindings).is_empty() || p.atoms(fields) != [at(0), at(1)] {
            return None;
        }
    }
    Some(())
}

fn build(p: &mut Program, id: FnId, roots: &[CtorId]) {
    let ty = p.function(id).result;
    let mut workers = Vec::new();
    for &root in roots {
        let worker = p.declare_variant(id, &format!("into{}", p.tag(root)), |args| {
            args.push(crate::parameter("tail".into(), ty));
        });
        workers.push(worker);
        p.define(worker, |b, x| {
            b.match_(x[0], ty, |b, c, fields| {
                if c == root {
                    let tail = b.call(worker, &[fields[1], x[1]]);
                    return b.call(worker, &[fields[0], tail]);
                }
                let head = if roots.contains(&c) {
                    b.call(id, &[x[0]])
                } else {
                    x[0]
                };
                b.con(root, &[head, x[1]])
            })
        });
    }
    p.define(id, |b, x| {
        b.match_(x[0], ty, |b, c, fields| {
            let Some(i) = roots.iter().position(|r| *r == c) else {
                return x[0];
            };
            let tail = b.call(id, &[fields[1]]);
            b.call(workers[i], &[fields[0], tail])
        })
    });
}
