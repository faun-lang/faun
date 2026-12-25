//! Turn a repeated map over a list into a map that repeats its step on each
//! element.
//!
//! If a pure map is applied `n` times, each element can go through all `n`
//! steps before the next element starts. Each element is then read and written
//! once instead of once per round. The pass runs while the map is still written
//! with constructors, so that the usual forwarding and fusion apply to the new
//! loop.
//!
//! A list of fixed-size numbers is only rewritten if every count is known and
//! at most [`ROUNDS_WRITTEN`]. Otherwise the steps for one element would form a
//! loop in which each step waits for the one before. A map can process several
//! fixed-size numbers at once, and finishing each element first took up to
//! twelve times as long. A `Nat` has no fixed size, and its value is often
//! bounded or summed across the rounds.

use crate::{
    Atom, Expr, ExprId, FnId, Local, Program, TypeShape, numeric,
    scoped::{self, Origin},
    sequence, type_shape, walk,
};

/// The largest known number of rounds that machine IR unrolls completely.
pub const ROUNDS_WRITTEN: usize = 16;

pub(super) fn interchange(program: &mut Program) {
    let recognised = program.recognised().clone();
    let pure = program.graph().pure(program, &recognised);
    let found: Vec<_> = program
        .function_ids()
        .filter_map(|id| {
            if recognised.is_recognised(id) || !pure[id.index()] {
                return None;
            }
            Some((id, repeated_map(program, id)?))
        })
        .collect();
    for (id, step) in found {
        rewrite(program, id, step);
    }
}

fn local(at: usize) -> Atom {
    Atom(Local::at(at))
}

pub(super) fn call(p: &Program, expr: ExprId, expected: &[Atom]) -> Option<FnId> {
    let Expr::Call(f, args) = p.expr(expr) else {
        return None;
    };
    (p.atoms(args) == expected).then_some(f)
}

fn repeated_map(p: &Program, id: FnId) -> Option<FnId> {
    let &[n, list] = p.params(id) else {
        return None;
    };
    let TypeShape::Natural { empty, push, .. } = type_shape(p, n) else {
        return None;
    };
    let seq = sequence::sequence(p, list)?;
    let input = walk::top_match(p, p.function(id).body()?)?;
    let [zero, succ] = walk::split_arms(p, input.arms, empty, push)?;
    if input.subject != 0
        || !zero.body.bindings.is_empty()
        || !matches!(p.expr(zero.body.tail), Expr::Atom(a) if a == local(1))
    {
        return None;
    }
    let &[apply] = p.bindings(succ.body.bindings) else {
        return None;
    };
    if call(p, succ.body.tail, &[local(2), local(3)])? != id {
        return None;
    }
    let map = call(p, apply, &[local(1)])?;
    let step = mapped_item(p, map, seq)?;
    let item = p.fields(seq.push)[1 - seq.recursive];
    let natural = matches!(type_shape(p, item), TypeShape::Natural { .. });
    (natural || !numeric::counts(p, item) || rounds_written(p, id)).then_some(step)
}

/// Returns whether every other definition that calls `repeat` passes a known
/// count that will be unrolled. There must be at least one such call.
fn rounds_written(p: &Program, repeat: FnId) -> bool {
    let mut counts = Vec::new();
    for id in p.function_ids().filter(|&id| id != repeat) {
        let Some(body) = p.function(id).body() else {
            continue;
        };
        scoped::visit(p, body, &mut scoped::parameters(p, id), &mut |e, scope| {
            if let Expr::Call(called, args) = p.expr(e)
                && called == repeat
            {
                counts.push(match scope[p.atoms(args)[0].0.index()] {
                    Origin::Binding(count) => scoped::literal(p, count),
                    _ => None,
                });
            }
        });
    }
    let written = |count: &Option<u64>| {
        count.is_some_and(|count| usize::try_from(count).is_ok_and(|count| count <= ROUNDS_WRITTEN))
    };
    !counts.is_empty() && counts.iter().all(written)
}

fn mapped_item(p: &Program, mut map: FnId, seq: sequence::SequenceConstructors) -> Option<FnId> {
    // `map` can be a wrapper that only passes its parameter to the real map.
    let body = p.function(map).body()?;
    if body.bindings.is_empty()
        && let Some(f) = call(p, body.tail, &[local(0)])
    {
        map = f;
    }
    call(p, map_step(p, map, seq)?, &[local(2 - seq.recursive)])
}

// Returns the expression that computes each element of a map. The map must
// build one element per input element and pass its other parameters on
// unchanged. The caller checks what the expression does.
pub(super) fn map_step(
    p: &Program,
    map: FnId,
    seq: sequence::SequenceConstructors,
) -> Option<ExprId> {
    let input = walk::top_match(p, p.function(map).body()?)?;
    let output = sequence::sequence(p, p.function(map).result)?;
    let [nil, cons] = walk::split_arms(p, input.arms, seq.empty, seq.push)?;
    if input.subject != 0
        || !nil.body.bindings.is_empty()
        || !matches!(p.expr(nil.body.tail), Expr::Con(c, _) if c == output.empty)
    {
        return None;
    }
    let &[item, rest] = p.bindings(cons.body.bindings) else {
        return None;
    };
    let n = p.params(map).len();
    let mut args: Vec<_> = (0..n).map(local).collect();
    args[0] = local(n + seq.recursive);
    if call(p, rest, &args)? != map {
        return None;
    }
    let Expr::Con(c, fields) = p.expr(cons.body.tail) else {
        return None;
    };
    let fields = p.atoms(fields);
    (c == output.push
        && fields[output.recursive] == local(n + 3)
        && fields[1 - output.recursive] == local(n + 2))
    .then_some(item)
}

fn rewrite(p: &mut Program, id: FnId, step: FnId) {
    let count = p.params(id)[0];
    let list = p.params(id)[1];
    let item = p.params(step)[0];
    let seq = sequence::sequence(p, list).unwrap();
    let each = p.declare("iterate", &[count, item], item);
    p.define(each, |b, a| {
        b.match_(a[0], count, |b, _, fields| {
            let [previous] = fields else { return a[1] };
            let next = b.call(step, &[a[1]]);
            b.call(each, &[*previous, next])
        })
    });
    let map = p.declare("map_iterations", &[list, count], list);
    p.define(map, |b, a| {
        b.match_(a[0], list, |b, c, fields| {
            if c == seq.empty {
                return b.con(c, &[]);
            }
            let head = b.call(each, &[a[1], fields[1 - seq.recursive]]);
            let tail = b.call(map, &[fields[seq.recursive], a[1]]);
            let mut values = [head; 2];
            values[seq.recursive] = tail;
            b.con(c, &values)
        })
    });
    p.define(id, |b, a| {
        b.match_(a[0], count, |b, _, fields| {
            if fields.is_empty() {
                a[1]
            } else {
                b.call(map, &[a[1], a[0]])
            }
        })
    });
}
