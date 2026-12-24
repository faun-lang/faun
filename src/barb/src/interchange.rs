//! A counted repetition of a pure pointwise map can finish one element
//! before starting the next, which reads and writes each once rather than
//! once a round. Do this while map still builds constructors, so ordinary
//! forwarding and fusion see the new walk.
//!
//! A list of numbers of a fixed size is left as it is, unless every count
//! is known and at most [`ROUNDS_WRITTEN`]. A loop of more rounds stays one,
//! in which each round waits for the last, where a map works on several
//! numbers at once: finishing each first took up to twelve times as long.
//! A natural has no such size, and is often bounded or summed across its
//! rounds.

use crate::{
    Atom, Expr, ExprId, FnId, Local, Program, TypeShape, numeric,
    scoped::{self, Origin},
    sequence, type_shape, walk,
};

/// The most known rounds machine IR writes out one after another.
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

/// Whether every call of `repeat` from elsewhere is for a known count of
/// rounds that will be written out.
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
    // A lambda passing its only parameter straight through to map.
    let body = p.function(map).body()?;
    if body.bindings.is_empty()
        && let Some(f) = call(p, body.tail, &[local(0)])
    {
        map = f;
    }
    call(p, map_step(p, map, seq)?, &[local(2 - seq.recursive)])
}

// A pointwise map passes its captures unchanged to the tail. The caller
// checks which transformation it applies to the head.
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
