//! Addition equations shared by recursive fold fusion and machine lowering.
//! A child fold also needs a proof that its initial value is zero.

use super::{Atom, Body, Expr, ExprId, FnId, Local, Program, walk};
use crate::{
    ConstantView, CtorId, Operation, arithmetic, descent, facts::Recognised, interchange::call,
};

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

pub(crate) fn carries(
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
    if p.fields(neg) != p.fields(pos) {
        return None;
    }
    equations(p, known, f, [[pos, neg]; 3], succ)
}

/// After the simultaneous descent has become two saturating subtractions,
/// the same equations still identify addition. Require the positive tag
/// first so the backend knows which payload is the complement. Each operand
/// and the sum may be a type of its own, as when each has its own bound.
pub(crate) fn signed_add(p: &Program, known: &Recognised, f: FnId) -> Option<bool> {
    let &[left, right] = p.params(f) else {
        return None;
    };
    let signs = |ty| {
        if p.ctors(ty).len() != 2 {
            return None;
        }
        let [pos, neg] = [p.ctor_at(ty, 0), p.ctor_at(ty, 1)];
        let &[nat] = p.fields(pos) else { return None };
        (p.fields(neg) == [nat]).then_some(([pos, neg], nat))
    };
    let [(left, nat), (right, other), (sum, last)] =
        [signs(left)?, signs(right)?, signs(p.function(f).result)?];
    if other != nat || last != nat {
        return None;
    }
    let (_, succ) = arithmetic::natural(p, nat)?;
    equations(p, known, f, [left, right, sum], succ)
}

/// Takes the positive and negative constructors of the left operand, of the
/// right operand and of the sum.
fn equations(
    p: &Program,
    known: &Recognised,
    f: FnId,
    [left, right, [pos, neg]]: [[CtorId; 2]; 3],
    succ: CtorId,
) -> Option<bool> {
    let outer = walk::top_match(p, p.function(f).body()?)?;
    if outer.subject != 0 {
        return None;
    }
    let [positive, negative] = walk::split_arms(p, outer.arms, left[0], left[1])?;
    let split = |body| {
        let m = walk::top_match(p, body)?;
        if m.subject != 1 {
            return None;
        }
        Some(walk::split_arms(p, m.arms, right[0], right[1])?.map(|a| a.body))
    };
    let [pp, pn] = split(positive.body)?;
    let [np, nn] = split(negative.body)?;
    let mixed = |body: Body, x, y| {
        if let &[step, difference] = p.bindings(body.bindings) {
            return Some(
                wraps(p, step, succ, y)
                    && lowered_difference(p, known, difference, body.tail, x, [pos, neg])?,
            );
        }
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

// x - (y + 1) is positive or zero if (y + 1) - x saturates.
// Otherwise the negative payload is the predecessor of that difference.
fn lowered_difference(
    p: &Program,
    known: &Recognised,
    difference: ExprId,
    tail: ExprId,
    x: usize,
    [pos, neg]: [CtorId; 2],
) -> Option<bool> {
    let monus = |expr, a, b| {
        let f = call(p, expr, &[local(a), local(b)])?;
        Some(known.operations.get(f.index()) == Some(&Some(Operation::Monus)))
    };
    let Expr::Match(on, arms) = p.expr(tail) else {
        return None;
    };
    let (zero, succ) = arithmetic::natural(p, p.fields(pos)[0])?;
    let [positive, negative] = walk::split_arms(p, arms, zero, succ)?;
    let &[reverse] = p.bindings(positive.body.bindings) else {
        return None;
    };
    Some(
        on == local(5)
            && monus(difference, 4, x)?
            && monus(reverse, x, 4)?
            && wraps(p, positive.body.tail, pos, 6)
            && negative.body.bindings.is_empty()
            && wraps(p, negative.body.tail, neg, 6),
    )
}
