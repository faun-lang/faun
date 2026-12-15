//! Feed each constructor straight to a structural fold. The worker returns
//! the answer for a subtree, so two fields sharing a child share its answer.

use super::{Atom, Body, Expr, ExprId, FnId, HashMap, Local, Program, Recognised, copy, walk};
use crate::{InlineLimits, Range, TreeRole, inline, normalize, tree};

pub(crate) fn fuse(p: &mut Program) {
    let known = p.recognised().clone();
    let limit = InlineLimits::for_program(p).max_callee;
    let builds: Vec<_> = p
        .function_ids()
        .map(|id| !known.is_recognised(id) && producer(p, &known, id, limit))
        .collect();
    if !builds.contains(&true) {
        return;
    }
    let mut sites = Vec::new();
    for id in p.function_ids() {
        if !known.is_recognised(id)
            && let Some(body) = p.function(id).body()
        {
            find(p, &builds, id, body, p.params(id).len(), &mut sites);
        }
    }
    apply(p, sites, &known, limit);
}

fn apply(p: &mut Program, sites: Vec<Site>, known: &Recognised, limit: usize) {
    let mut workers = HashMap::default();
    let mut changed = Vec::new();
    for site in sites {
        let pair = (site.build, site.read);
        let Some(worker) = *workers.entry(pair).or_insert_with(|| {
            let arms = reader(p, known, site.read, limit)?;
            let mut tails = Vec::new();
            let body = p.function(site.build).body()?;
            nodes(p, site.build, body, p.params(site.build).len(), &mut tails)?;
            let worker = make(p, site.build, site.read, arms, &tails);
            changed.push(worker);
            Some(worker)
        }) else {
            continue;
        };
        p.write(site.start, Expr::Call(worker, site.args));
        p.write(site.end, Expr::Atom(site.value));
        changed.push(site.caller);
    }
    changed.sort_unstable();
    changed.dedup();
    normalize::resimplify(p, &changed);
}

struct Site {
    caller: FnId,
    start: ExprId,
    build: FnId,
    args: Range,
    value: Atom,
    end: ExprId,
    read: FnId,
}

fn find(
    p: &Program,
    builds: &[bool],
    caller: FnId,
    body: Body,
    base: usize,
    sites: &mut Vec<Site>,
) {
    let bindings = p.bindings(body.bindings);
    for (at, &start) in bindings.iter().chain([&body.tail]).enumerate() {
        match p.expr(start) {
            Expr::Match(_, arms) => {
                for arm in p.arms(arms) {
                    find(
                        p,
                        builds,
                        caller,
                        arm.body,
                        base + at + p.fields(arm.ctor).len(),
                        sites,
                    );
                }
            }
            Expr::Call(build, args) if at < bindings.len() && builds[build.index()] => {
                let value = Atom(Local::at(base + at));
                let later = bindings[at + 1..].iter().copied().chain([body.tail]);
                let mut uses =
                    walk::nested(p, later).filter(|&id| walk::operands(p, id).any(|a| a == value));
                if let Some(end) = uses.next()
                    && uses.next().is_none()
                    && let Expr::Call(read, operands) = p.expr(end)
                    && p.atoms(operands) == [value]
                {
                    sites.push(Site {
                        caller,
                        start,
                        build,
                        args,
                        value,
                        end,
                        read,
                    });
                }
            }
            _ => {}
        }
    }
}

fn producer(p: &Program, known: &Recognised, id: FnId, limit: usize) -> bool {
    let ty = p.function(id).result;
    if !p.branches(ty) {
        return false;
    }
    let Some(body) = p.function(id).body() else {
        return false;
    };
    inline::cost(p, body) <= limit && tree::role(p, known, id) == TreeRole::Builder
}

// Follow constructor results through the alternatives that choose them.
// Only the result constructor may see a recursive answer. Every child
// comes from this builder, even when two fields share a child.
fn nodes(p: &Program, id: FnId, body: Body, base: usize, tails: &mut Vec<ExprId>) -> Option<()> {
    let ty = p.function(id).result;
    let bindings = p.bindings(body.bindings);
    let mut children = Vec::new();
    for (i, &binding) in bindings.iter().enumerate() {
        if matches!(p.expr(binding), Expr::Call(f, _) if f == id) {
            children.push(Atom(Local::at(base + i)));
        } else if walk::nested(p, [binding]).any(|e| {
            matches!(p.expr(e), Expr::Call(f, _) if f == id)
                || walk::operands(p, e).any(|a| children.contains(&a))
        }) {
            return None;
        }
    }
    match p.expr(body.tail) {
        Expr::Match(_, arms) if children.is_empty() => {
            for arm in p.arms(arms) {
                let level = base + bindings.len() + p.fields(arm.ctor).len();
                nodes(p, id, arm.body, level, tails)?;
            }
        }
        Expr::Static(_) if children.is_empty() => tails.push(body.tail),
        Expr::Con(c, args)
            if p.fields(c)
                .iter()
                .zip(p.atoms(args))
                .all(|(&t, a)| (t == ty) == children.contains(a)) =>
        {
            tails.push(body.tail);
        }
        _ => return None,
    }
    Some(())
}

// A fold may run earlier, including before effects. It must terminate on
// every finite input. Allow direct descent and total arithmetic only.
fn reader(p: &Program, known: &Recognised, id: FnId, limit: usize) -> Option<Range> {
    let body = p.function(id).body()?;
    let input = walk::top_match(p, body)?;
    if known.is_recognised(id)
        || tree::role(p, known, id) != TreeRole::Reader
        || inline::cost(p, body) > limit
    {
        return None;
    }
    for arm in p.arms(input.arms) {
        reads_children(p, known, id, *arm)?;
    }
    Some(input.arms)
}

fn reads_children(p: &Program, known: &Recognised, id: FnId, arm: crate::Arm) -> Option<()> {
    let ty = p.params(id)[0];
    let fields = p.fields(arm.ctor);
    let child = |a: Atom| a.0.index().checked_sub(1).and_then(|i| fields.get(i)) == Some(&ty);
    let mut remaining = fields.iter().filter(|&&t| t == ty).count();
    for expr in walk::within(p, arm.body) {
        match p.expr(expr) {
            Expr::Call(f, args) if f == id && child(p.atoms(args)[0]) => {
                let level = p.atoms(args)[0].0.index();
                if walk::reads(p, walk::within(p, arm.body), level) != 1 {
                    return None;
                }
                remaining -= 1;
                continue;
            }
            Expr::Call(f, _) if known.operations[f.index()].is_none() => return None,
            // A scalar choice can combine the answers. A recursive
            // call under that choice could skip a subtree.
            Expr::Match(_, arms)
                if arms.is_empty() || p.arms(arms).iter().any(|a| walk::calls(p, a.body, id)) =>
            {
                return None;
            }
            _ => {}
        }
        if walk::operands(p, expr).any(|a| a.0.index() == 0 || child(a)) {
            return None;
        }
    }
    (remaining == 0).then_some(())
}

fn make(p: &mut Program, build: FnId, read: FnId, arms: Range, tails: &[ExprId]) -> FnId {
    let params = p.params(build).to_vec();
    let name = format!(
        "{}+{}",
        p.name(p.function(build).name),
        p.name(p.function(read).name)
    );
    let worker = p.declare(&name, &params, p.function(read).result);
    let body = p.function(build).body().unwrap();
    let locals = (0..params.len()).map(|i| Atom(Local::at(i))).collect();
    let result = copy::body(
        p,
        body,
        locals,
        params.len(),
        Some(&mut |p, scope, id, term| match term {
            Expr::Call(f, args) if f == build => Expr::Call(worker, args),
            Expr::Con(c, args) if tails.contains(&id) => {
                let arm = p.arms(arms).iter().find(|a| a.ctor == c).unwrap();
                let body = arm.body;
                step(p, scope, read, body, args)
            }
            Expr::Static(_) if tails.contains(&id) => {
                let value = copy::push(p, scope, term);
                Expr::Call(read, p.terms.store_atoms(std::iter::once(value)))
            }
            _ => term,
        }),
    );
    p.replace_body(worker, result);
    worker
}

fn step(p: &mut Program, scope: &mut copy::Scope, read: FnId, body: Body, args: Range) -> Expr {
    let mut locals = vec![super::UNREAD];
    locals.extend_from_slice(p.atoms(args));
    Expr::Atom(copy::into(
        p,
        body,
        locals,
        scope,
        Some(&mut |p, _, _, expr| match expr {
            Expr::Call(f, args) if f == read => Expr::Atom(p.atoms(args)[0]),
            _ => expr,
        }),
    ))
}
