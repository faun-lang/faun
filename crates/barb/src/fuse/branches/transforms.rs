//! Compose two private tree walks before forward construction hides the
//! recursive map. Each node can pass different arguments to its children.

mod additive;
mod reduce;

use super::{
    Atom, Binding, Body, Expr, ExprId, FnId, HashMap, InlineLimits, Local, Program, copy, inline,
    visit, walk,
};
use crate::{Arm, TypeId, calls, interchange, sequence};

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

#[derive(Clone, Copy)]
struct Transform {
    id: FnId,
    arm: Arm,
    child: usize,
    map: ExprId,
}

pub(crate) fn fuse(p: &mut Program) {
    let mut limits = InlineLimits::for_program(p);
    let transforms: HashMap<_, _> = p
        .function_ids()
        .filter_map(|id| Some((id, transform(p, id)?)))
        .collect();
    if transforms.is_empty() {
        return;
    }
    let known = p.recognised().clone();
    let pure = calls::pure(p, &known);
    let mut sites = Vec::new();
    let mut reductions = Vec::new();
    for id in p.function_ids() {
        if known.is_recognised(id) {
            continue;
        }
        let Some(body) = p.function(id).body() else {
            continue;
        };
        let mut scope = vec![Binding::Other; p.params(id).len()];
        visit(p, body, &mut scope, &mut |end, locals, body, base| {
            if let Some(site) = pair(p, &transforms, &pure, body, base, end) {
                sites.push(site);
            } else if let Some(site) =
                reduce::site(p, body, base, locals.len(), end, &transforms, &pure)
            {
                reductions.push((id, site));
            }
            Binding::Other
        });
    }
    apply(p, sites, &transforms, &mut limits);
    reduce::fuse(p, &reductions, limits, &known);
}

fn apply(
    p: &mut Program,
    sites: Vec<(ExprId, ExprId)>,
    transforms: &HashMap<FnId, Transform>,
    limits: &mut InlineLimits,
) {
    let mut workers = HashMap::default();
    for (start, end) in sites {
        let (Expr::Call(a, first), Expr::Call(b, second)) = (p.expr(start), p.expr(end)) else {
            continue;
        };
        // A previous pair in a longer chain may already own this call.
        let (Some(&left), Some(&right)) = (transforms.get(&a), transforms.get(&b)) else {
            continue;
        };
        let worker = *workers.entry((a, b)).or_insert_with(|| {
            let cost = inline::cost(p, left.arm.body) + inline::cost(p, right.arm.body);
            if cost > limits.per_function.min(limits.total) {
                return None;
            }
            limits.total -= cost;
            Some(compose(p, left, right))
        });
        if let Some(worker) = worker {
            let mut args = p.atoms(first).to_vec();
            p.write(start, Expr::Atom(args[0]));
            args.extend_from_slice(&p.atoms(second)[1..]);
            let args = p.terms.store_atoms(args.into_iter());
            p.write(end, Expr::Call(worker, args));
        }
    }
}

fn pair(
    p: &Program,
    transforms: &HashMap<FnId, Transform>,
    pure: &[bool],
    body: Body,
    base: usize,
    end: ExprId,
) -> Option<(ExprId, ExprId)> {
    let Expr::Call(b, args) = p.expr(end) else {
        return None;
    };
    let right = transforms.get(&b)?;
    let level = p.atoms(args)[0].0.index();
    let start = walk::bound(p, body, base, level)?;
    let Expr::Call(a, _) = p.expr(start) else {
        return None;
    };
    let left = transforms.get(&a)?;
    if !pure[a.index()] || !pure[b.index()] || left.child != right.child {
        return None;
    }
    let later = &p.bindings(body.bindings)[level - base + 1..];
    let uses = walk::nested(p, later.iter().copied().chain([body.tail]));
    if walk::reads(p, uses, level) != 1 {
        return None;
    }
    for &e in later.iter().take_while(|&&e| e != end) {
        match p.expr(e) {
            Expr::Call(f, _) if pure[f.index()] => (),
            Expr::Con(..) | Expr::Static(_) | Expr::Atom(_) => (),
            _ => return None,
        }
    }
    Some((start, end))
}

fn transform(p: &Program, id: FnId) -> Option<Transform> {
    let params = p.params(id);
    if *params.first()? != p.function(id).result {
        return None;
    }
    let input = walk::top_match(p, p.function(id).body()?)?;
    let &[arm] = p.arms(input.arms) else {
        return None;
    };
    let Expr::Con(ctor, output) = p.expr(arm.body.tail) else {
        return None;
    };
    if input.subject != 0 || ctor != arm.ctor {
        return None;
    }
    if walk::reads(p, walk::within(p, arm.body), 0) != 0 {
        return None;
    }
    let base = params.len() + p.fields(ctor).len();
    for (child, field) in p.atoms(output).iter().enumerate() {
        let Some(map) = walk::bound(p, arm.body, base, field.0.index()) else {
            continue;
        };
        let Expr::Call(f, args) = p.expr(map) else {
            continue;
        };
        let subject = params.len() + child;
        if p.atoms(args).first() != Some(&local(subject)) || mapped(p, f) != Some(id) {
            continue;
        }
        if private(p, arm.body, base, subject, field.0.index()) {
            return Some(Transform {
                id,
                arm,
                child,
                map,
            });
        }
    }
    None
}

// Both the input children and their mapped value have a sole reader.
// Ignore dead record constructors left by destructuring the node.
fn private(p: &Program, body: Body, base: usize, subject: usize, result: usize) -> bool {
    walk::live_reads(p, body, base)[result - base] == 1 && sole_reader(p, body, base, subject)
}

fn sole_reader(p: &Program, body: Body, base: usize, subject: usize) -> bool {
    let reads = walk::live_reads(p, body, base);
    let live = p
        .bindings(body.bindings)
        .iter()
        .enumerate()
        .filter(|&(i, &e)| reads[i] != 0 || !matches!(p.expr(e), Expr::Con(..)))
        .map(|(_, &e)| e)
        .chain([body.tail]);
    walk::reads(p, walk::nested(p, live), subject) == 1
}

// A direct call or a forwarding lambda may put the child before the captures.
fn mapped(p: &Program, id: FnId) -> Option<FnId> {
    let params = p.params(id);
    let seq = sequence::sequence(p, *params.first()?)?;
    let head = interchange::map_step(p, id, seq)?;
    let Expr::Call(f, args) = p.expr(head) else {
        return None;
    };
    let n = params.len();
    let mut expected: Vec<_> = (0..n).map(local).collect();
    expected[0] = local(n + 1 - seq.recursive);
    let supplied = p.atoms(args);
    let body = p.function(f).body()?;
    if body.bindings.is_empty()
        && let Expr::Call(inner, forwarded) = p.expr(body.tail)
    {
        return p
            .atoms(forwarded)
            .iter()
            .map(|a| supplied[a.0.index()])
            .eq(expected)
            .then_some(inner);
    }
    (supplied == expected).then_some(f)
}

// Defer the first map, passing its unmodified children and computed fields
// to the second body. Its map is the only reader of those children, so it
// can perform both steps with the two sets of recursive arguments.
fn compose(p: &mut Program, left: Transform, right: Transform) -> FnId {
    let mut params = p.params(left.id).to_vec();
    let split = params.len();
    params.extend_from_slice(&p.params(right.id)[1..]);
    let id = p.declare("transform", &params, params[0]);
    let ctor = left.arm.ctor;
    let list = p.fields(ctor)[left.child];
    params[0] = list;
    let map = mapper(p, id, &params);
    let base = params.len() + p.fields(ctor).len();
    let mut scope = copy::Scope::at(base);
    let mut locals: Vec<_> = (0..split).chain(params.len()..base).map(local).collect();
    let mut children = Vec::new();
    for e in p.bindings(left.arm.body.bindings).to_vec() {
        let value = if e == left.map {
            children = arguments(p, e, &locals);
            children[0]
        } else {
            copy::expr(p, e, &locals, &mut scope, None)
        };
        locals.push(value);
    }
    let Expr::Con(_, fields) = p.expr(left.arm.body.tail) else {
        unreachable!()
    };
    let mut next = vec![local(0)];
    next.extend((split..params.len()).map(local));
    next.extend(p.atoms(fields).iter().map(|a| locals[a.0.index()]));
    let body = finish(p, right, map, next, children, scope);
    let arms = p.terms.store_arms(&[Arm { ctor, body }]);
    let tail = p.terms.push(Expr::Match(local(0), arms));
    let body = p.terms.store_body(&[], tail);
    p.replace_body(id, body);
    id
}

fn finish(
    p: &mut Program,
    right: Transform,
    map: FnId,
    next: Vec<Atom>,
    mut children: Vec<Atom>,
    mut scope: copy::Scope,
) -> Body {
    let mut replace = |p: &mut Program, _: &mut copy::Scope, e, expr| {
        if e != right.map {
            return expr;
        }
        let Expr::Call(_, args) = expr else {
            unreachable!()
        };
        children.extend_from_slice(&p.atoms(args)[1..]);
        Expr::Call(map, p.terms.store_atoms(children.iter().copied()))
    };
    let result = copy::into(p, right.arm.body, next, &mut scope, Some(&mut replace));
    copy::close(p, scope, result)
}

fn arguments(p: &Program, e: ExprId, locals: &[Atom]) -> Vec<Atom> {
    let Expr::Call(_, args) = p.expr(e) else {
        unreachable!()
    };
    p.atoms(args).iter().map(|a| locals[a.0.index()]).collect()
}

fn mapper(p: &mut Program, node: FnId, params: &[TypeId]) -> FnId {
    let list = params[0];
    let seq = sequence::sequence(p, list).unwrap();
    let map = p.declare("transform_children", params, list);
    p.define(map, |b, args| {
        b.match_(args[0], list, |b, c, fields| {
            if c == seq.empty {
                return b.con(c, &[]);
            }
            let mut call = args.to_vec();
            call[0] = fields[1 - seq.recursive];
            let first = b.call(node, &call);
            call[0] = fields[seq.recursive];
            let rest = b.call(map, &call);
            let mut values = [first; 2];
            values[seq.recursive] = rest;
            b.con(c, &values)
        })
    });
    map
}
