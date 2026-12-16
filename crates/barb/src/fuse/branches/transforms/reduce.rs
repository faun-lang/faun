//! Keep the transformed tree and compute a second result on the same walk.
//! Keep sibling folds separate unless an exact sum can pass through the tree.

use super::super::projection;
use super::{
    Arm, Atom, Body, Expr, ExprId, FnId, HashMap, InlineLimits, Program, Transform, TypeId, copy,
    inline, local, mapped, sequence, sole_reader, transform, walk,
};
use crate::{CtorId, interchange::call};

struct Reduction {
    body: Body,
    map: ExprId,
    fold: ExprId,
    seed: Expr,
    // None when the recursive call already includes the incoming state.
    combine: Option<FnId>,
}

pub(super) struct Site {
    start: ExprId,
    end: ExprId,
    read: FnId,
}

// Keep the second result only when another reader still needs the tree.
// A private intermediate can instead disappear through ordinary fusion.
pub(super) fn site(
    p: &Program,
    body: Body,
    base: usize,
    level: usize,
    end: ExprId,
    transforms: &HashMap<FnId, Transform>,
    pure: &[bool],
) -> Option<Site> {
    let Expr::Call(read, args) = p.expr(end) else {
        return None;
    };
    if level == base || p.atoms(args) != [local(level - 1)] {
        return None;
    }
    let bindings = p.bindings(body.bindings);
    let start = bindings[level - base - 1];
    let Expr::Call(f, _) = p.expr(start) else {
        return None;
    };
    if !transforms.contains_key(&f)
        || !pure[f.index()]
        || !pure[read.index()]
        || p.function(read).result == p.function(f).result
    {
        return None;
    }
    let later = bindings.get(level - base + 1..)?;
    let expressions = walk::nested(p, later.iter().copied().chain([body.tail]));
    (walk::reads(p, expressions, level - 1) > 0).then_some(Site { start, end, read })
}

pub(super) fn fuse(
    p: &mut Program,
    sites: &[(FnId, Site)],
    mut limits: InlineLimits,
    known: &crate::facts::Recognised,
) {
    let mut workers = HashMap::default();
    for group in sites.chunk_by(|a, b| a.0 == b.0) {
        let id = group[0].0;
        let mut edits = HashMap::default();
        for (_, Site { start, end, read }) in group {
            // Composition may have changed the producer since the scan.
            let Expr::Call(f, _) = p.expr(*start) else {
                continue;
            };
            let worker = workers.entry((f, *read)).or_insert_with(|| {
                let t = transform(p, f)?;
                let r = reduction(p, t, *read, known)?;
                let cost = inline::cost(p, t.arm.body) + inline::cost(p, r.body);
                if cost > limits.total.min(limits.per_function) {
                    return None;
                }
                limits.total -= cost;
                Some(worker(p, t, *read, &r))
            });
            if let Some((f, c)) = *worker {
                edits.insert(*start, (*end, f, c));
            }
        }
        if !edits.is_empty() {
            rewrite(p, id, &edits);
        }
    }
}

fn rewrite(p: &mut Program, id: FnId, edits: &HashMap<ExprId, (ExprId, FnId, CtorId)>) {
    let body = p.function(id).body().unwrap();
    let n = p.params(id).len();
    let mut second = HashMap::default();
    let mut edit = |p: &mut Program, scope: &mut copy::Scope, e, expr| {
        if let Some(&(end, f, c)) = edits.get(&e)
            && let Expr::Call(_, args) = expr
        {
            let pair = copy::push(p, scope, Expr::Call(f, args));
            second.insert(end, (pair, c));
            return projection(p, scope.level, pair, c, 1);
        }
        if let Some(&(pair, c)) = second.get(&e) {
            return projection(p, scope.level, pair, c, 0);
        }
        expr
    };
    let new = copy::body(p, body, (0..n).map(local).collect(), n, Some(&mut edit));
    p.replace_body(id, new);
}

fn reduction(
    p: &Program,
    t: Transform,
    id: FnId,
    known: &crate::facts::Recognised,
) -> Option<Reduction> {
    let body = p.function(id).body()?;
    let input = walk::top_match(p, body)?;
    let &[arm] = p.arms(input.arms) else {
        return None;
    };
    let child = 1 + t.child;
    let base = 1 + p.fields(arm.ctor).len();
    if arm.ctor != t.arm.ctor
        || input.subject != 0
        || !sole_reader(p, arm.body, base, child)
        || walk::reads(p, walk::within(p, arm.body), 0) != 0
    {
        return None;
    }
    let (inner, level, i) = child_map(p, id, arm.body, base, child)?;
    let map = p.bindings(inner.bindings)[i];
    if walk::reads(
        p,
        walk::nested(
            p,
            p.bindings(inner.bindings)[i + 1..]
                .iter()
                .copied()
                .chain([inner.tail]),
        ),
        level + i,
    ) != 1
    {
        return None;
    }
    let (fold, seed, combine) = following_fold(p, inner, level, i, p.function(id).result)?;
    Some(Reduction {
        body,
        map,
        fold,
        seed,
        combine: (!super::additive::carries(p, known, inner, level, fold, seed, combine))
            .then_some(combine),
    })
}

// Only descend through unconditional record projections.
fn child_map(
    p: &Program,
    id: FnId,
    mut inner: Body,
    mut level: usize,
    child: usize,
) -> Option<(Body, usize, usize)> {
    loop {
        let bindings = p.bindings(inner.bindings);
        for (i, &map) in bindings.iter().enumerate() {
            if let Some(f) = call(p, map, &[local(child)])
                && mapped(p, f) == Some(id)
            {
                return Some((inner, level, i));
            }
        }
        let Expr::Match(_, arms) = p.expr(inner.tail) else {
            return None;
        };
        let &[next] = p.arms(arms) else { return None };
        level += bindings.len() + p.fields(next.ctor).len();
        inner = next.body;
    }
}

// A named reduction can close over its initial value. An explicit
// fold instead binds the seed between the map and the fold call.
fn following_fold(
    p: &Program,
    body: Body,
    base: usize,
    i: usize,
    result: TypeId,
) -> Option<(ExprId, Expr, FnId)> {
    let bindings = p.bindings(body.bindings);
    let value = local(base + i);
    let next = bindings.get(i + 1).copied().unwrap_or(body.tail);
    let (end, init, fold) = if let Some(wrapper) = call(p, next, &[value]) {
        let body = p.function(wrapper).body()?;
        let &[init] = p.bindings(body.bindings) else {
            return None;
        };
        (next, init, call(p, body.tail, &[local(0), local(1)])?)
    } else {
        let end = bindings.get(i + 2).copied().unwrap_or(body.tail);
        (end, next, call(p, end, &[value, local(base + i + 1)])?)
    };
    if walk::operands(p, init).next().is_some() || p.function(fold).result != result {
        return None;
    }
    Some((end, p.expr(init), fold_step(p, fold)?))
}

fn fold_step(p: &Program, fold: FnId) -> Option<FnId> {
    let list = p.params(fold)[0];
    let seq = sequence::sequence(p, list)?;
    let input = walk::top_match(p, p.function(fold).body()?)?;
    let [done, step] = walk::split_arms(p, input.arms, seq.empty, seq.push)?;
    if input.subject != 0
        || !done.body.bindings.is_empty()
        || !matches!(p.expr(done.body.tail), Expr::Atom(a) if a == local(1))
    {
        return None;
    }
    let &[item] = p.bindings(step.body.bindings) else {
        return None;
    };
    let combine = call(p, item, &[local(1), local(3 - seq.recursive)])?;
    if call(p, step.body.tail, &[local(2 + seq.recursive), local(4)])? != fold {
        return None;
    }
    Some(combine)
}

fn pair(p: &mut Program, state: TypeId, value: TypeId) -> TypeId {
    let ty = p.declare_type("Measured");
    p.define_type(ty, &[crate::constructor("Measured", &[state, value])]);
    ty
}

fn worker(p: &mut Program, t: Transform, read: FnId, r: &Reduction) -> (FnId, CtorId) {
    let mut params = p.params(t.id).to_vec();
    let state = p.function(read).result;
    let result = pair(p, state, params[0]);
    let ctor = p.ctor_at(result, 0);
    let root = p.declare("transform_fold", &params, result);
    let index = params.len();
    let (node, seed) = if r.combine.is_none() {
        params.push(state);
        let node = p.declare("transform_step", &params, result);
        params.pop();
        (node, Expr::Atom(local(index)))
    } else {
        (root, r.seed)
    };
    params[0] = p.fields(t.arm.ctor)[t.child];
    params.insert(1, state);
    let list = pair(p, state, params[0]);
    let children = p.declare("transform_fold_children", &params, list);
    mapper(p, children, node, r.combine, result, list);
    step(p, t, r, node, children, list, seed);
    if root != node {
        let start = p.terms.push(r.seed);
        let args = p.terms.store_atoms((0..p.params(node).len()).map(local));
        let end = p.terms.push(Expr::Call(node, args));
        let body = p.terms.store_body(&[start], end);
        p.replace_body(root, body);
    }
    (root, ctor)
}

fn step(
    p: &mut Program,
    t: Transform,
    r: &Reduction,
    node: FnId,
    children: FnId,
    list: TypeId,
    seed: Expr,
) {
    let ctor = p.ctor_at(p.function(node).result, 0);
    let base = p.params(node).len() + p.fields(t.arm.ctor).len();
    let mut scope = copy::Scope::at(base);
    let (tree, sum) = update(p, t, children, list, seed, &mut scope);
    let mut replace = |_: &mut Program, _: &mut copy::Scope, e, expr| {
        if e == r.map || e == r.fold {
            Expr::Atom(sum)
        } else {
            expr
        }
    };
    let value = copy::into(p, r.body, vec![tree], &mut scope, Some(&mut replace));
    let args = p.terms.store_atoms([value, tree].into_iter());
    let out = copy::push(p, &mut scope, Expr::Con(ctor, args));
    let body = copy::close(p, scope, out);
    let arms = p.terms.store_arms(&[Arm {
        ctor: t.arm.ctor,
        body,
    }]);
    let tail = p.terms.push(Expr::Match(local(0), arms));
    let body = p.terms.store_body(&[], tail);
    p.replace_body(node, body);
}

fn update(
    p: &mut Program,
    t: Transform,
    children: FnId,
    list: TypeId,
    seed: Expr,
    scope: &mut copy::Scope,
) -> (Atom, Atom) {
    let base = scope.level;
    let mut sum = None;
    let mut edit = |p: &mut Program, s: &mut copy::Scope, e, expr| {
        if e != t.map {
            return expr;
        }
        let Expr::Call(_, args) = expr else {
            unreachable!()
        };
        let mut args = p.atoms(args).to_vec();
        args.insert(1, copy::push(p, s, seed));
        let args = p.terms.store_atoms(args.into_iter());
        let out = copy::push(p, s, Expr::Call(children, args));
        let c = p.ctor_at(list, 0);
        let first = projection(p, s.level, out, c, 0);
        sum = Some(copy::push(p, s, first));
        projection(p, s.level, out, c, 1)
    };
    let tree = copy::into(
        p,
        t.arm.body,
        (0..base)
            .filter(|&i| !matches!(seed,Expr::Atom(a) if local(i)==a))
            .map(local)
            .collect(),
        scope,
        Some(&mut edit),
    );
    (tree, sum.expect("the transformation maps its children"))
}

fn mapper(
    p: &mut Program,
    id: FnId,
    node: FnId,
    combine: Option<FnId>,
    result: TypeId,
    list: TypeId,
) {
    let input = p.params(id)[0];
    let seq = sequence::sequence(p, input).unwrap();
    let pair = p.ctor_at(list, 0);
    p.define(id, |b, args| {
        b.match_(args[0], input, |b, c, fields| {
            if c == seq.empty {
                let nil = b.con(c, &[]);
                return b.con(pair, &[args[1], nil]);
            }
            let mut a = vec![fields[1 - seq.recursive]];
            a.extend_from_slice(&args[2..]);
            if combine.is_none() {
                a.push(args[1]);
            }
            let first = b.call(node, &a);
            b.match_(first, result, |b, _, head| {
                let mut next = args.to_vec();
                next[0] = fields[seq.recursive];
                next[1] = combine.map_or(head[0], |f| b.call(f, &[args[1], head[0]]));
                let rest = b.call(id, &next);
                b.match_(rest, list, |b, _, tail| {
                    let mut fields = [head[1]; 2];
                    fields[seq.recursive] = tail[1];
                    let output = b.con(c, &fields);
                    b.con(pair, &[tail[0], output])
                })
            })
        })
    });
}
