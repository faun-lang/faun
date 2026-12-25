//! Finds recursive lists whose bounds don't have to be stored.
//!
//! In a tree whose nodes each hold a list of nodes, an element of a buffer
//! contains a child list: a buffer, a start and a length. A slice can cover
//! only a part of its buffer, so the start and length normally have to be
//! stored. They can be left out if every child list that is stored covers its
//! whole buffer, which was built by appending from the first slot.

use crate::ir::{Binary, Class, Exit, FunctionId, Op, Program, RegionId, ShapeId, ValueId, reuse};
use std::collections::BTreeSet;

// Returns the element shapes whose child list is always a whole buffer. Several
// types can share a shape, so one operation that could store a partial slice
// rules the shape out for all of them.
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

// Returns the loop steps that append only elements whose child is a whole
// buffer. A step of a map that `reuse` found qualifies: it reads a child, calls
// itself on it and stores the result, so a whole slice stays whole. The other
// steps are those that `builds` accepts, which create whole slices in the first
// place.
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
    let done = p.yielded(then)?;
    (end.exit == Exit::Return
        && p.values(end.values) == results
        && done.ends_with(&[buffer, start, len])
        && p.ops(then).is_empty()
        && !p.ops(round).iter().any(|op| matches!(op, Op::Loop { .. }))
        && branches.next().is_none())
    .then_some(step)
}

// Returns whether each round of the loop either returns the list it has built
// or appends one element to it, where the element's child is a whole buffer.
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
    whole(p, id, &[step], children, shape)
}

/// Returns whether `slice` covers its whole buffer. It does if it is empty, if
/// it is the result of calling `id` with an empty buffer, or if a branch yields
/// one of those from each arm.
///
/// The values of `slice` must be defined in one of `scopes`.
fn whole(
    p: &Program,
    id: FunctionId,
    scopes: &[RegionId],
    slice: &[ValueId],
    shape: ShapeId,
) -> bool {
    empty(p, scopes, slice, shape)
        || defined(p, scopes).any(|(op, result)| match *op {
            Op::Call { function, args, .. } => {
                function == id && result.ends_with(slice) && empty(p, scopes, p.values(args), shape)
            }
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                result.ends_with(slice)
                    && [then_region, else_region].into_iter().all(|arm| {
                        let mut inner = scopes.to_vec();
                        inner.push(arm);
                        p.yielded(arm).is_some_and(|values| {
                            whole(p, id, &inner, &values[values.len() - slice.len()..], shape)
                        })
                    })
            }
            _ => false,
        })
}

fn defined<'a>(
    p: &'a Program,
    scopes: &'a [RegionId],
) -> impl Iterator<Item = (&'a Op, &'a [ValueId])> {
    scopes.iter().flat_map(|&scope| p.walk(scope))
}

fn straight(p: &Program, step: RegionId) -> bool {
    p.ops(step).iter().all(|op| match *op {
        Op::Loop { .. } => false,
        Op::If {
            then_region,
            else_region,
            ..
        } => [then_region, else_region]
            .into_iter()
            .all(|r| p.yielded(r).is_some() && straight(p, r)),
        _ => true,
    })
}

fn empty(p: &Program, scopes: &[RegionId], args: &[ValueId], shape: ShapeId) -> bool {
    let [.., buffer, start, len] = *args else {
        return false;
    };
    let zero = |v| {
        defined(p, scopes).any(|(op, result)| result == [v] && *op == Op::Constant { value: 0 })
    };
    zero(start) && zero(len) && fresh(p, scopes, buffer, shape)
}

fn fresh(p: &Program, scopes: &[RegionId], buffer: ValueId, shape: ShapeId) -> bool {
    defined(p, scopes).any(|(op, result)| {
        if result != [buffer] {
            return false;
        }
        match *op {
            Op::BufferEmpty { shape: s } | Op::BufferRoom { shape: s, .. } => s == shape,
            Op::If {
                then_region,
                else_region,
                ..
            } => [then_region, else_region].into_iter().all(
                |arm| matches!(p.yielded(arm), Some(&[value]) if fresh(p, &[arm], value, shape)),
            ),
            _ => false,
        }
    })
}
