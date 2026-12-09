//! One byte workspace for a builder. Only a local append scan and read
//! fold can share it, since the next scan overwrites the previous one.

use rustc_hash::FxHashSet as Set;

use crate::ir::{Binary, Class, Exit, FunctionId, Op, Program, RegionId, ValueId};

use super::forest::{regions, sites};

#[derive(Default)]
pub(in crate::ir) struct Scratch {
    pub(in crate::ir) starts: Set<ValueId>,
    pub(in crate::ir) appends: Set<ValueId>,
    pub(in crate::ir) producers: Set<RegionId>,
}

impl Scratch {
    pub(super) fn of(p: &Program, builders: &Set<FunctionId>) -> Self {
        let mut scratch = Self::default();
        for &builder in builders {
            let Some(body) = p.function(builder).body() else {
                continue;
            };
            for region in regions(p, body) {
                let steps: Vec<_> = p
                    .walk(region)
                    .filter(|(op, results)| !scalar_setup(p, op, results))
                    .collect();
                for window in steps.windows(4) {
                    let Some(plan) = candidate(p, body, window) else {
                        continue;
                    };
                    scratch.starts.insert(plan.empty);
                    scratch.appends.insert(plan.append);
                    scratch.producers.insert(plan.producer);
                }
            }
        }
        scratch
    }
}

struct Local {
    empty: ValueId,
    append: ValueId,
    producer: RegionId,
}

fn scalar_setup(p: &Program, op: &Op, results: &[ValueId]) -> bool {
    matches!(
        op,
        Op::Constant { .. } | Op::NaturalConstant(_) | Op::Convert { .. }
    ) && p
        .operands(op)
        .chain(results.iter().copied())
        .all(|v| p.class(v).is_number())
}

fn candidate(p: &Program, owner: RegionId, window: &[(&Op, &[ValueId])]) -> Option<Local> {
    let &[
        (&Op::BufferEmpty { shape }, &[empty]),
        (
            &Op::Loop {
                initial,
                body: producer,
            },
            &[root, start, len],
        ),
        (
            &Op::Loop {
                initial: input,
                body: reader,
            },
            read,
        ),
        (&Op::Release { value }, _),
    ] = window
    else {
        return None;
    };
    if value != root
        || !byte_slice(p, shape, empty, [root, start, len])
        || read.iter().any(|&v| p.class(v).is_object())
        || uses(p, owner, root) != 2
        || uses(p, owner, empty) != 1
    {
        return None;
    }
    let input = p.values(input);
    let root_at = input.iter().position(|&arg| arg == root)?;
    check_reader(p, reader, root_at)?;
    let index = accumulator(p, owner, p.values(initial), empty)?;
    let append = check_producer(p, owner, producer, index, shape)?;
    Some(Local {
        empty,
        append,
        producer,
    })
}

fn byte_slice(p: &Program, shape: crate::ir::ShapeId, empty: ValueId, slice: [ValueId; 3]) -> bool {
    let [buffer, start, len] = slice;
    p.shaped(shape) == [Class::fixed(8)]
        && p.class(buffer) == p.class(empty)
        && [start, len].iter().all(|&v| p.class(v).is_number())
}

fn accumulator(p: &Program, owner: RegionId, initial: &[ValueId], empty: ValueId) -> Option<usize> {
    let index = initial.iter().position(|&arg| arg == empty)?;
    let [start, len] = initial.get(index + 1..index + 3)? else {
        return None;
    };
    if !is_zero(p, owner, *start) || !is_zero(p, owner, *len) {
        return None;
    }
    Some(index)
}

fn uses(p: &Program, owner: RegionId, value: ValueId) -> usize {
    let terms = regions(p, owner)
        .filter_map(|region| p.region(region).terminator)
        .flat_map(|term| p.values(term.values).iter().copied());
    let operands = p.every(owner).flat_map(|op| p.operands(op));
    terms.chain(operands).filter(|&arg| arg == value).count()
}

fn can_read(p: &Program, op: &Op, results: &[ValueId]) -> bool {
    match *op {
        Op::BufferField { .. } => results.iter().all(|&v| !p.class(v).is_object()),
        Op::If { .. } => true,
        Op::Call { .. }
        | Op::Loop { .. }
        | Op::Load { .. }
        | Op::Store { .. }
        | Op::Block { .. } => false,
        _ => p
            .operands(op)
            .chain(results.iter().copied())
            .all(|v| !p.class(v).is_object()),
    }
}

fn check_reader(p: &Program, body: RegionId, index: usize) -> Option<()> {
    let buffer = *p.values(p.region(body).params).get(index)?;
    let terms = regions(p, body).map(|r| p.region(r).terminator);
    if !terms.into_iter().all(|term| {
        term.is_some_and(|term| match term.exit {
            Exit::Continue => p.values(term.values).get(index) == Some(&buffer),
            Exit::Yield | Exit::Break => p
                .values(term.values)
                .iter()
                .all(|&v| !p.class(v).is_object()),
            _ => false,
        })
    }) {
        return None;
    }
    p.walk_within(body)
        .all(|(op, results)| can_read(p, op, results))
        .then_some(())
}

fn check_producer(
    p: &Program,
    owner: RegionId,
    body: RegionId,
    index: usize,
    shape: crate::ir::ShapeId,
) -> Option<ValueId> {
    let params = p.values(p.region(body).params);
    let [buffer, start, len] = params.get(index..index + 3)? else {
        return None;
    };
    let mut append = None;
    for (op, results) in p.walk_within(body) {
        if let Op::BufferAppend {
            operands,
            shape: written,
        } = *op
        {
            let [from, first, length, _] = p.values(operands) else {
                return None;
            };
            let [next, at] = *results else { return None };
            if written != shape || [from, first, length] != [buffer, start, len] {
                return None;
            }
            if append.replace((next, at)).is_some() {
                return None;
            }
        } else if !can_read(p, op, results) {
            return None;
        }
    }
    let (next, at) = append?;
    let advances = advances(p, owner, body, *len);
    let carried = Carried {
        index,
        next,
        start: at,
    };
    back_edges(p, body, params, carried, &advances).then_some(next)
}

#[derive(Clone, Copy)]
struct Carried {
    index: usize,
    next: ValueId,
    start: ValueId,
}

fn back_edges(
    p: &Program,
    body: RegionId,
    params: &[ValueId],
    carried: Carried,
    advances: &Set<ValueId>,
) -> bool {
    let Carried { index, next, start } = carried;
    regions(p, body).all(|region| {
        p.region(region)
            .terminator
            .is_some_and(|term| match term.exit {
                Exit::Continue => {
                    let values = p.values(term.values);
                    values.get(index) == Some(&next)
                        && values.get(index + 1) == Some(&start)
                        && values.get(index + 2).is_some_and(|v| advances.contains(v))
                        && values
                            .iter()
                            .zip(params)
                            .enumerate()
                            .all(|(pos, (&value, &param))| {
                                pos == index || !p.class(param).is_object() || value == param
                            })
                }
                Exit::Yield | Exit::Break => true,
                _ => false,
            })
    })
}

fn is_zero(p: &Program, owner: RegionId, value: ValueId) -> bool {
    p.walk_within(owner)
        .any(|(op, results)| matches!(op, Op::Constant { value: 0 }) && results == [value])
}

fn advances(p: &Program, owner: RegionId, body: RegionId, len: ValueId) -> Set<ValueId> {
    let one: Set<_> = sites(p, owner)
        .filter(|(_, op, _)| matches!(op, Op::Constant { value: 1 }))
        .map(|(_, _, values)| values[0])
        .collect();
    p.walk_within(body)
        .filter_map(|(op, values)| {
            let Op::Binary {
                op: Binary::Add,
                left,
                right,
            } = *op
            else {
                return None;
            };
            ((left == len && one.contains(&right)) || (right == len && one.contains(&left)))
                .then(|| values[0])
        })
        .collect()
}
