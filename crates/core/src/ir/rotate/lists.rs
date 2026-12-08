use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{Shape, shape};
use crate::ir::{Binary, Class, Exit, Function, Op, Program, RegionId, ValueId, steady};

pub(super) fn plans(source: &Program, word_bits: u16) -> HashMap<RegionId, Shape> {
    let mut lists = None;
    source
        .functions()
        .iter()
        .filter_map(Function::body)
        .flat_map(|body| source.every(body))
        .filter_map(|op| {
            let Op::Loop { body, .. } = *op else {
                return None;
            };
            let mut shape = shape(source, body, |arms| has_build(source, arms.step))?;
            let lists = lists.get_or_insert_with(|| Lists {
                uses: source.use_counts(),
                word_bits,
            });
            shape.hoisted = Some(lists.build(source, &shape)?);
            Some((body, shape))
        })
        .collect()
}

fn has_build(source: &Program, step: RegionId) -> bool {
    source
        .region(step)
        .terminator
        .is_some_and(|exit| exit.exit == Exit::Continue)
        && source
            .walk(step)
            .any(|(op, _)| matches!(op, Op::BufferPush { .. }))
}

#[derive(Clone)]
pub(super) struct Build {
    ops: Vec<(Op, Vec<ValueId>)>,
    definitions: HashSet<ValueId>,
}

impl Build {
    fn new(ops: Vec<(Op, Vec<ValueId>)>) -> Self {
        let definitions = ops.iter().map(|(_, results)| results[0]).collect();
        Self { ops, definitions }
    }

    pub(super) fn ops(&self) -> &[(Op, Vec<ValueId>)] {
        &self.ops
    }

    pub(super) fn contains(&self, results: &[ValueId]) -> bool {
        results
            .first()
            .is_some_and(|first| self.definitions.contains(first))
    }
}

struct Lists {
    uses: Vec<usize>,
    word_bits: u16,
}

impl Lists {
    fn build(&self, source: &Program, shape: &Shape) -> Option<Build> {
        if !source.region(shape.arms.exit).ops.is_empty()
            || !shape
                .header
                .iter()
                .all(|(op, _)| matches!(op, Op::Constant { .. } | Op::Compare { .. }))
        {
            return None;
        }
        let step = shape.arms.step;
        let rounds = steady::continues(source, step);
        let [next] = rounds.as_slice() else {
            return None;
        };
        let varying = shape
            .params
            .iter()
            .copied()
            .zip(next)
            .filter_map(|(param, &next)| (next != param).then_some(param));
        let mut prefix = Prefix {
            varying: varying.collect(),
            buffer: None,
            build: Vec::new(),
            through_push: 0,
        };
        for (op, results) in source.walk(step) {
            if !self.extend(source, &mut prefix, *op, results) {
                break;
            }
        }
        let buffer = prefix.buffer?;
        if prefix.through_push == 0 {
            return None;
        }
        prefix.build.truncate(prefix.through_push);
        let build = Build::new(dependencies(source, prefix.build, buffer));
        self.can_share(source, step, buffer, &build)
            .then_some(build)
    }

    fn can_share(&self, source: &Program, step: RegionId, buffer: ValueId, build: &Build) -> bool {
        let mut reads = 0;
        // The list stays live until exit, so reject other allocations in the step.
        for (op, results) in source.walk_within(step) {
            match *op {
                Op::BufferEmpty { .. } | Op::BufferPush { .. } if build.contains(results) => {}
                Op::BufferField { buffer: read, .. } if self.is_word(source.class(results[0])) => {
                    reads += usize::from(read == buffer);
                }
                Op::If { .. } | Op::Loop { .. } => {}
                _ if self.is_scalar(source, op, results) => {}
                _ => return false,
            }
        }
        reads > 0 && reads == self.uses[buffer.index()]
    }

    fn extend(&self, source: &Program, prefix: &mut Prefix, op: Op, results: &[ValueId]) -> bool {
        let invariant = source.operands(&op).all(|v| !prefix.varying.contains(&v));
        match op {
            Op::BufferEmpty { .. } if prefix.buffer.is_none() => {
                prefix.buffer = Some(results[0]);
            }
            Op::BufferPush { operands, shape }
                if invariant
                    && prefix.buffer.is_some_and(|buffer| {
                        source.values(operands)[0] == buffer && self.uses[buffer.index()] == 1
                    })
                    && source
                        .shaped(shape)
                        .iter()
                        .all(|&class| self.is_word(class)) =>
            {
                prefix.buffer = Some(results[0]);
                prefix.through_push = prefix.build.len() + 1;
            }
            _ if self.is_scalar(source, &op, results) => {
                if !invariant {
                    prefix.varying.extend(results);
                    return true;
                }
            }
            _ => return false,
        }
        prefix.build.push((op, results.to_vec()));
        true
    }

    fn is_scalar(&self, source: &Program, op: &Op, results: &[ValueId]) -> bool {
        matches!(
            op,
            Op::Constant { .. }
                | Op::Convert { .. }
                | Op::Shift { .. }
                | Op::Compare { .. }
                | Op::Binary {
                    op: Binary::Add
                        | Binary::Sub
                        | Binary::Monus
                        | Binary::Mul
                        | Binary::Div
                        | Binary::Mod,
                    ..
                }
        ) && source
            .operands(op)
            .chain(results.iter().copied())
            .all(|v| self.is_word(source.class(v)))
    }

    fn is_word(&self, class: Class) -> bool {
        class == Class::Word || class.width().is_some_and(|bits| bits <= self.word_bits)
    }
}

fn dependencies(
    source: &Program,
    mut prefix: Vec<(Op, Vec<ValueId>)>,
    buffer: ValueId,
) -> Vec<(Op, Vec<ValueId>)> {
    let mut needed: HashSet<_> = std::iter::once(buffer).collect();
    prefix.reverse();
    prefix.retain(|(op, results)| {
        if results.iter().any(|result| needed.contains(result)) {
            needed.extend(source.operands(op));
            true
        } else {
            false
        }
    });
    prefix.reverse();
    prefix
}

struct Prefix {
    varying: HashSet<ValueId>,
    buffer: Option<ValueId>,
    build: Vec<(Op, Vec<ValueId>)>,
    through_push: usize,
}
