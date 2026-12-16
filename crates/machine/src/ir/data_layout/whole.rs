//! A slice can name fewer slots than its buffer owns.
//! Only omit a recursive list's bounds when every store gives the complete
//! initialized interval of a buffer grown by appending from slot zero.

use crate::ir::{Binary, Class, Exit, FunctionId, Op, Program, RegionId, ShapeId, ValueId, reuse};
use std::collections::BTreeSet;

// A shape can serve unrelated types. Reject it if even one writer
// can put a partial slice there, regardless of the type name.
pub(super) fn shapes(p: &Program, maps: &reuse::Maps) -> BTreeSet<ShapeId> {
    let mut candidates = super::shapes_of(p, |op| {
        let Op::BufferAppend { shape, operands } = op else {
            return None;
        };
        recursive(p, shape, operands).then_some(shape)
    });
    if candidates.is_empty() {
        return candidates;
    }
    let steps = whole_steps(p, maps);
    for (region, r) in p.regions.iter_enumerated() {
        for &op in &p.ops[r.ops.range()] {
            match op {
                Op::BufferAppend { shape, operands }
                    if steps.contains(&region) && recursive(p, shape, operands) => {}
                Op::BufferRoom { .. } => {}
                _ => {
                    if let Some(shape) = super::written_shape(op) {
                        candidates.remove(&shape);
                    }
                }
            }
        }
    }
    candidates
}

fn recursive(p: &Program, shape: ShapeId, operands: crate::ir::Range) -> bool {
    let args = p.values(operands);
    matches!(
        p.shaped(shape),
        [Class::Buffer(_), Class::Word, Class::Word, ..]
    ) && p.class(args[0]) == p.class(args[3])
}

// A recognized map reads exactly this child slice, recurses on it
// and writes back the result. Both copying and in-place reuse preserve
// a whole slice. The builders below establish it in the first place.
fn whole_steps(p: &Program, maps: &reuse::Maps) -> BTreeSet<RegionId> {
    p.functions
        .iter_enumerated()
        .filter_map(|(id, f)| {
            if let Some(map) = maps.get(&id) {
                return Some(map.step);
            }
            let round = reuse::tail_loop(p, f.body()?)?;
            let state = p.values(p.region(round).params);
            let step = branch(p, round, state)?;
            builds(p, id, step, state).then_some(step)
        })
        .collect()
}

fn branch(p: &Program, round: RegionId, state: &[ValueId]) -> Option<RegionId> {
    let [.., buffer, start, len] = *state else {
        return None;
    };
    let mut branches = p.walk(round).filter_map(|(op, values)| match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => Some((then_region, else_region, values)),
        _ => None,
    });
    let (then, step, results) = branches.next()?;
    let end = p.region(round).terminator?;
    let done = p.region(then).terminator?;
    (end.exit == Exit::Return
        && p.values(end.values) == results
        && done.exit == Exit::Yield
        && p.values(done.values).ends_with(&[buffer, start, len])
        && p.ops(then).is_empty()
        && !p.ops(round).iter().any(|op| matches!(op, Op::Loop { .. }))
        && branches.next().is_none())
    .then_some(step)
}

// The recursive call starts with an empty buffer. Its loop either returns
// the trailing slice or appends to it and continues with one more element.
fn builds(p: &Program, id: FunctionId, step: RegionId, state: &[ValueId]) -> bool {
    let Some(next) = p.region(step).terminator else {
        return false;
    };
    let [.., out, first, count] = *p.values(next.values) else {
        return false;
    };
    let slice = &state[state.len() - 3..];
    if next.exit != Exit::Continue
        || !straight(p, step)
        || !reuse::is_step(p, step, count, Binary::Add, slice[2])
    {
        return false;
    }
    let mut writes = p.walk(step).filter_map(|(op, values)| match op {
        Op::BufferAppend { operands, shape } => Some((p.values(*operands), *shape, values)),
        _ => None,
    });
    let Some((args, shape, written)) = writes.next() else {
        return false;
    };
    if writes.next().is_some() || written != [out, first] || &args[..3] != slice {
        return false;
    }
    let Some(children) = args.get(3..6) else {
        return false;
    };
    p.walk(step).any(|(op, result)| {
        let Op::Call { function, args } = *op else {
            return false;
        };
        function == id && result.ends_with(children) && empty(p, step, p.values(args), shape)
    })
}

fn straight(p: &Program, step: RegionId) -> bool {
    p.ops(step).iter().all(|op| match *op {
        Op::Loop { .. } => false,
        Op::If {
            then_region,
            else_region,
            ..
        } => [then_region, else_region].into_iter().all(|r| {
            p.region(r)
                .terminator
                .is_some_and(|e| e.exit == Exit::Yield)
                && straight(p, r)
        }),
        _ => true,
    })
}

fn empty(p: &Program, r: RegionId, args: &[ValueId], shape: ShapeId) -> bool {
    let [.., buffer, start, len] = *args else {
        return false;
    };
    let zero = |v| {
        p.walk(r)
            .any(|(op, result)| result == [v] && *op == Op::Constant { value: 0 })
    };
    zero(start) && zero(len) && fresh(p, r, buffer, shape)
}

fn fresh(p: &Program, r: RegionId, buffer: ValueId, shape: ShapeId) -> bool {
    p.walk(r).any(|(op, result)| {
        if result != [buffer] {
            return false;
        }
        match *op {
            Op::BufferEmpty { shape: s } | Op::BufferRoom { shape: s, .. } => s == shape,
            Op::If {
                then_region,
                else_region,
                ..
            } => [then_region, else_region].into_iter().all(|arm| {
                let Some(end) = p.region(arm).terminator else {
                    return false;
                };
                let &[value] = p.values(end.values) else {
                    return false;
                };
                end.exit == Exit::Yield && fresh(p, arm, value, shape)
            }),
            _ => false,
        }
    })
}
