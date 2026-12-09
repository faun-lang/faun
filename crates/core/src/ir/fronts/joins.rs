//! Adjacent joins whose intermediate byte slices have no other reader.

use std::num::NonZeroU64;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::super::rewrite::Rebuild;
use super::super::{
    Binary, BufferSlice, Builder, Effects, Op, Program, RegionId, ShapeId, ValueId,
};

#[derive(Default)]
pub(super) struct Joins {
    joined: HashMap<ValueId, Concat>,
    removed: HashSet<ValueId>,
}

impl Joins {
    pub(super) fn of(source: &Program, uses: &[usize], sequence_limit: Option<u64>) -> Self {
        let mut joins = Self::default();
        for (region, _) in source.regions.iter_enumerated() {
            joins.region(source, uses, region, sequence_limit);
        }
        joins
    }

    pub(super) fn is_empty(&self) -> bool {
        self.joined.is_empty()
    }

    pub(super) fn covers(&self, value: ValueId) -> bool {
        self.joined.contains_key(&value) || self.removed.contains(&value)
    }

    pub(super) fn write(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        shape: ShapeId,
        results: &[ValueId],
    ) -> bool {
        if let Some(concat) = self.joined.get(&results[0]) {
            let value = |old| rebuild.value(old);
            let parts: Vec<_> = concat
                .parts
                .iter()
                .map(|part| {
                    BufferSlice::new(value(part.buffer), value(part.start), value(part.len))
                })
                .collect();
            let written = b.buffer_concat(&parts, shape, concat.maximum);
            let start = b.constant(super::super::Class::Word, 0);
            rebuild.stands_for(results[0], written);
            rebuild.stands_for(results[1], start);
            return true;
        }
        self.removed.contains(&results[0])
    }

    fn region(
        &mut self,
        source: &Program,
        uses: &[usize],
        region: RegionId,
        sequence_limit: Option<u64>,
    ) {
        if source
            .walk(region)
            .filter(|(op, _)| matches!(op, Op::BufferExtend { .. }))
            .take(2)
            .count()
            < 2
        {
            return;
        }
        let mut scan = Scan {
            source,
            uses,
            wrote: HashMap::default(),
            ends: Vec::new(),
            run: 0,
        };
        for (&op, results) in source.walk(region) {
            scan.note(op, results);
        }
        for end in scan.ends.iter().rev() {
            if self.removed.contains(&end.buffer) {
                continue;
            }
            let mut joined = Joined::default();
            for part in end.inputs {
                scan.collect(part, end.run, &mut joined);
            }
            if joined.parts.len() >= 3 && scan.starts_with_literal(&joined.parts) {
                let maximum = scan.maximum(&joined.parts, sequence_limit);
                self.removed.extend(joined.removed);
                self.joined.insert(
                    end.buffer,
                    Concat {
                        parts: joined.parts,
                        maximum,
                    },
                );
            }
        }
    }
}

struct Concat {
    parts: Vec<BufferSlice>,
    maximum: Option<NonZeroU64>,
}

#[derive(Default)]
struct Joined {
    parts: Vec<BufferSlice>,
    removed: Vec<ValueId>,
}

struct Join {
    buffer: ValueId,
    start: ValueId,
    inputs: [BufferSlice; 2],
    run: usize,
}

struct Scan<'a> {
    source: &'a Program,
    uses: &'a [usize],
    wrote: HashMap<ValueId, Op>,
    ends: Vec<Join>,
    run: usize,
}

impl Scan<'_> {
    fn note(&mut self, op: Op, results: &[ValueId]) {
        match op {
            Op::BufferExtend { operands, shape } if super::byte_shape(self.source, shape) => {
                let inputs = self.source.values(operands);
                self.ends.push(Join {
                    buffer: results[0],
                    start: results[1],
                    inputs: [BufferSlice::read(inputs), BufferSlice::read(&inputs[3..])],
                    run: self.run,
                });
            }
            _ if observable(self.source, op) => self.run += 1,
            _ => {}
        }
        self.wrote.extend(results.iter().map(|&value| (value, op)));
    }

    fn collect(&self, part: BufferSlice, run: usize, joined: &mut Joined) {
        let Some(earlier) = self.child(part, run).filter(|_| joined.removed.len() < 15) else {
            joined.parts.push(part);
            return;
        };
        joined.removed.push(part.buffer);
        for input in earlier.inputs {
            self.collect(input, run, joined);
        }
    }

    fn child(&self, part: BufferSlice, run: usize) -> Option<&Join> {
        let index = self
            .ends
            .binary_search_by_key(&part.buffer, |join| join.buffer)
            .ok()?;
        let join = &self.ends[index];
        if join.run != run
            || join.start != part.start
            || [part.buffer, part.start]
                .iter()
                .any(|value| self.uses[value.index()] != 1)
        {
            return None;
        }
        let [a, b] = join.inputs.map(|input| input.len);
        let sum = match self.wrote.get(&part.len) {
            Some(Op::Binary {
                op: Binary::Add,
                left,
                right,
            }) => [*left, *right] == [a, b] || [*right, *left] == [a, b],
            Some(Op::Constant { value }) => {
                self.number(a)
                    .zip(self.number(b))
                    .and_then(|(a, b)| a.checked_add(b))
                    == Some(*value)
            }
            _ => false,
        };
        sum.then_some(join)
    }

    fn starts_with_literal(&self, parts: &[BufferSlice]) -> bool {
        let first = parts[0];
        matches!(self.wrote.get(&first.buffer), Some(Op::Known(_)))
            && self.number(first.len).is_some_and(|len| len > 0)
    }

    fn number(&self, value: ValueId) -> Option<u64> {
        match self.wrote.get(&value) {
            Some(Op::Constant { value }) => Some(*value),
            _ => None,
        }
    }

    fn maximum(&self, parts: &[BufferSlice], sequence_limit: Option<u64>) -> Option<NonZeroU64> {
        parts
            .iter()
            .try_fold(0u64, |sum, part| {
                let maximum = self.number(part.len).or(sequence_limit)?;
                sum.checked_add(maximum)
            })
            .and_then(NonZeroU64::new)
    }
}

fn observable(source: &Program, op: Op) -> bool {
    let reads_effect = |region| {
        source
            .walk_within(region)
            .any(|(&op, _)| effect_here(source, op))
    };
    match op {
        Op::If {
            then_region,
            else_region,
            ..
        } => reads_effect(then_region) || reads_effect(else_region),
        Op::Loop { body, .. } => reads_effect(body),
        _ => effect_here(source, op),
    }
}

fn effect_here(source: &Program, op: Op) -> bool {
    match op {
        Op::Call { function, .. } => {
            source.function(function).contract.effects == Effects::Observable
        }
        Op::Block { block, .. } => block.writes(),
        Op::Store { .. } | Op::Claim { .. } | Op::Release { .. } => true,
        _ => false,
    }
}
