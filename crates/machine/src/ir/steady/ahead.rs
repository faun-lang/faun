//! Advance a loop's scalar state by one application. When x is only
//! read by f(x), every back edge passes f(x) and the step also needs
//! f(f(x)), start with f(seed) and carry the second result instead.
//! Only total operations qualify: even an empty loop computes f(seed).
use crate::ir::{Binary, Class, Op, Program, RegionId, ValueId};
use std::cell::OnceCell;

pub(super) struct Advance {
    pub at: usize,
    pub param: ValueId,
    pub first: ValueId,
    pub second: ValueId,
    pub chain: Vec<(Op, ValueId)>,
}

pub(super) fn find(
    p: &Program,
    body: RegionId,
    rounds: &[Vec<ValueId>],
    uses: &OnceCell<Vec<usize>>,
) -> Option<Advance> {
    let params = p.values(p.region(body).params);
    let next = rounds.first()?;
    let Op::If {
        then_region,
        else_region,
        ..
    } = *p.ops(body).last()?
    else {
        return None;
    };
    for (at, &param) in params.iter().enumerate() {
        let first = next[at];
        if param == first
            || p.class(first) != p.class(param)
            || p.class(first).width().is_none()
            || !rounds.iter().all(|args| args[at] == first)
        {
            continue;
        }
        for step in [then_region, else_region] {
            if let Some((chain, second)) = pair(p, step, param, first, uses) {
                return Some(Advance {
                    at,
                    param,
                    first,
                    second,
                    chain,
                });
            }
        }
    }
    None
}

// Bound the search to two adjacent chains in a straight-line step.
// A shared result used on every back edge dominates all those edges.
fn pair(
    p: &Program,
    step: RegionId,
    param: ValueId,
    first: ValueId,
    uses: &OnceCell<Vec<usize>>,
) -> Option<(Vec<(Op, ValueId)>, ValueId)> {
    let mut ops = p
        .walk(step)
        .take(64)
        .filter(|(op, _)| !matches!(op, Op::Constant { .. }))
        .skip_while(|(op, _)| !p.operands(op).any(|x| x == param));
    let mut chain = Vec::new();
    for (&op, out) in ops.by_ref().take(16) {
        let &[v] = out else { return None };
        if !total(op, p.class(v)) {
            return None;
        }
        chain.push((op, v));
        if v == first {
            break;
        }
    }
    if chain.len() < 2 || chain.last()?.1 != first {
        return None;
    }
    let second = matching(p, &chain, ops, param, first, uses)?;
    Some((chain, second))
}

fn matching<'a>(
    p: &Program,
    chain: &[(Op, ValueId)],
    mut ops: impl Iterator<Item = (&'a Op, &'a [ValueId])>,
    param: ValueId,
    first: ValueId,
    uses: &OnceCell<Vec<usize>>,
) -> Option<ValueId> {
    let mut pairs = vec![(param, first, 0)];
    for &(op, v) in chain {
        let (&other, &[y]) = ops.next()? else {
            return None;
        };
        if p.class(v) != p.class(y) || !same(op, other) {
            return None;
        }
        for (a, b) in p.operands(&op).zip(p.operands(&other)) {
            let (_, expected, count) = pairs.iter_mut().find(|(x, _, _)| *x == a)?;
            if *expected != b {
                return None;
            }
            *count += 1;
        }
        pairs.push((v, y, 0));
    }
    let (_, second, _) = pairs.pop()?;
    let uses = uses.get_or_init(|| p.use_counts());
    pairs
        .iter()
        .all(|&(x, _, count)| count > 0 && uses[x.index()] == count)
        .then_some(second)
}

// Restrict arithmetic to wrapping classes. A conversion may truncate
// explicitly to a smaller bit width, never assume a narrower interval.
fn total(op: Op, class: Class) -> bool {
    match op {
        Op::Convert { .. } => class.width().is_some_and(|w| class == Class::fixed(w)),
        Op::Shift { .. }
        | Op::Binary {
            op: Binary::Xor | Binary::Or | Binary::And | Binary::Add | Binary::Sub | Binary::Mul,
            ..
        } => class == Class::fixed(64),
        _ => false,
    }
}

fn same(left: Op, right: Op) -> bool {
    match (left, right) {
        (
            Op::Shift {
                direction: d, by, ..
            },
            Op::Shift {
                direction: e,
                by: k,
                ..
            },
        ) => d == e && by == k,
        (Op::Convert { .. }, Op::Convert { .. }) => true,
        (Op::Binary { op, .. }, Op::Binary { op: other, .. }) => op == other,
        _ => false,
    }
}
