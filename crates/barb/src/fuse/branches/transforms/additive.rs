//! A child fold can inherit the sibling accumulator if the node adds
//! its own contribution to the child sum. Check the zero and addition
//! equations, including both signs of an unbounded integer.

use super::{Body, Expr, ExprId, FnId, Program, local, walk};
use crate::{
    ConstantView, CtorId, Operation, arithmetic, descent, facts::Recognised, interchange::call,
};

pub(super) fn carries(
    p: &Program,
    known: &Recognised,
    body: Body,
    level: usize,
    fold: ExprId,
    seed: Expr,
    combine: FnId,
) -> bool {
    let Some(i) = p.bindings(body.bindings).iter().position(|&e| e == fold) else {
        return false;
    };
    let Expr::Call(f, args) = p.expr(body.tail) else {
        return false;
    };
    if !p.atoms(args).contains(&local(level + i)) || walk::live_reads(p, body, level)[i] != 1 {
        return false;
    }
    let forward = p
        .function(combine)
        .body()
        .filter(|b| b.bindings.is_empty())
        .and_then(|b| call(p, b.tail, &[local(0), local(1)]));
    if f != combine && Some(f) != forward {
        return false;
    }
    if known.operations.get(f.index()) == Some(&Some(Operation::Add)) {
        return literal(p, seed, 0)
            || named(p, seed)
                .is_some_and(|init| init.bindings.is_empty() && literal(p, p.expr(init.tail), 0));
    }
    signed(p, known, f, seed) == Some(true)
}

fn literal(p: &Program, expr: Expr, n: u64) -> bool {
    let Expr::Static(c) = expr else { return false };
    matches!(p.constant(c).view(), ConstantView::Natural(v) if v.try_u64() == Ok(n))
}

fn wraps(p: &Program, e: ExprId, c: CtorId, i: usize) -> bool {
    matches!(p.expr(e), Expr::Con(ctor, fields) if ctor == c && p.atoms(fields) == [local(i)])
}

fn named(p: &Program, seed: Expr) -> Option<Body> {
    let Expr::Call(zero, args) = seed else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    p.function(zero).body()
}

fn signed_zero(p: &Program, seed: Expr) -> Option<(CtorId, CtorId)> {
    let init = named(p, seed)?;
    let &[n] = p.bindings(init.bindings) else {
        return None;
    };
    let Expr::Con(pos, fields) = p.expr(init.tail) else {
        return None;
    };
    if !literal(p, p.expr(n), 0) || p.atoms(fields) != [local(0)] {
        return None;
    }
    let &[ty] = p.fields(pos) else { return None };
    let (_, succ) = arithmetic::natural(p, ty)?;
    Some((pos, succ))
}

fn signed(p: &Program, known: &Recognised, f: FnId, seed: Expr) -> Option<bool> {
    let (pos, succ) = signed_zero(p, seed)?;
    let outer = walk::top_match(p, p.function(f).body()?)?;
    let &[first, second] = p.arms(outer.arms) else {
        return None;
    };
    let neg = if first.ctor == pos {
        second.ctor
    } else {
        first.ctor
    };
    if outer.subject != 0 || p.fields(neg) != p.fields(pos) {
        return None;
    }
    let [left, right] = walk::split_arms(p, outer.arms, pos, neg)?;
    let split = |body| {
        let m = walk::top_match(p, body)?;
        if m.subject != 1 {
            return None;
        }
        Some(walk::split_arms(p, m.arms, pos, neg)?.map(|a| a.body))
    };
    let [pp, pn] = split(left.body)?;
    let [np, nn] = split(right.body)?;
    let mixed = |body: Body, x, y| {
        let &[step] = p.bindings(body.bindings) else {
            return None;
        };
        let diff = call(p, body.tail, &[local(x), local(4)])?;
        Some(wraps(p, step, succ, y) && descent::signed_difference(p, diff, pos, neg))
    };
    Some(mixed(pn, 2, 3)? && mixed(np, 3, 2)? && same_sign(p, known, pp, nn, pos, neg)?)
}

fn same_sign(
    p: &Program,
    known: &Recognised,
    pp: Body,
    nn: Body,
    pos: CtorId,
    neg: CtorId,
) -> Option<bool> {
    let &[sum] = p.bindings(pp.bindings) else {
        return None;
    };
    let &[both, one, last] = p.bindings(nn.bindings) else {
        return None;
    };
    let adds = |e, x, y| {
        let f = call(p, e, &[local(x), local(y)])?;
        Some(known.operations.get(f.index()) == Some(&Some(Operation::Add)))
    };
    Some(
        adds(sum, 2, 3)?
            && wraps(p, pp.tail, pos, 4)
            && adds(both, 2, 3)?
            && literal(p, p.expr(one), 1)
            && adds(last, 4, 5)?
            && wraps(p, nn.tail, neg, 6),
    )
}
