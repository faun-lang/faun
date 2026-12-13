//! Fuse a private list of slices with its filter or join before placing claims.
mod join;
pub(super) use join::joined;

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{
    Binary, BufferSlice, Builder, Class, Exit, Op, Program, RegionId, Relation, ShapeId, ValueId,
};
use rustc_hash::{FxHashMap as Map, FxHashSet as Set};

#[derive(Default)]
struct Fusion {
    filters: Set<RegionId>,
    lengths: Map<ValueId, ValueId>,
    replaced: Set<ValueId>,
}

pub(super) fn nonempty(p: &Program) -> Option<Program> {
    let mut plan = Fusion::default();
    let mut index = None;
    for (region, _) in p.regions.iter_enumerated() {
        let mut loops = p.walk(region).filter_map(|(op, r)| match *op {
            Op::Loop { body, initial } => Some((body, p.values(initial), r)),
            _ => None,
        });
        let Some(mut previous) = loops.next() else {
            continue;
        };
        for next in loops {
            let (producer, seed, values) = previous;
            previous = next;
            let (filter, input, output) = next;
            if !connected(p, values, input, output) {
                continue;
            }
            let scan = index.get_or_insert_with(|| Scan::new(p));
            if !scan.empty(&input[3..]) || !values.iter().all(|v| scan.uses[v.index()] == 1) {
                continue;
            }
            let Some(shape) = scan.filter(filter) else {
                continue;
            };
            let Some(producer) = scan.producer(producer, seed, shape, Exit::Break) else {
                continue;
            };
            for (append, len) in producer.writes {
                plan.lengths.insert(append, len);
                plan.replaced.insert(len);
            }
            plan.filters.insert(filter);
        }
    }
    (!plan.filters.is_empty()).then(|| rewrite::rebuild(p, &mut plan))
}

fn connected(p: &Program, values: &[ValueId], input: &[ValueId], output: &[ValueId]) -> bool {
    input.len() == 6
        && values.len() == 3
        && input[..3] == *values
        && output.len() == 3
        && p.class(values[0]).is_buffer()
        && values
            .iter()
            .zip(output)
            .all(|(&a, &b)| p.class(a) == p.class(b))
}

struct Producer {
    at: usize,
    writes: [(ValueId, ValueId); 2],
}

struct Scan<'a> {
    p: &'a Program,
    defs: Definitions<'a>,
    uses: Vec<usize>,
}

fn steps(p: &Program, id: RegionId) -> Vec<(&Op, &[ValueId])> {
    p.walk(id)
        .filter(|(op, _)| !matches!(op, Op::Constant { .. }))
        .collect()
}

impl<'a> Scan<'a> {
    fn new(p: &'a Program) -> Self {
        let mut uses = vec![0; p.values_count()];
        for (id, _) in p.regions.iter_enumerated() {
            for v in p
                .ops(id)
                .iter()
                .flat_map(|op| p.operands(op))
                .chain(p.outgoing(id).iter().copied())
            {
                uses[v.index()] += 1;
            }
        }
        Self {
            p,
            defs: p.definitions(),
            uses,
        }
    }

    fn zero(&self, v: ValueId) -> bool {
        matches!(self.defs.op(v), Some(Op::Constant { value: 0 }))
    }

    fn empty(&self, seq: &[ValueId]) -> bool {
        let &[buf, start, len] = seq else {
            return false;
        };
        matches!(self.defs.op(buf), Some(Op::BufferEmpty { .. }))
            && self.zero(start)
            && self.zero(len)
    }

    fn step(&self, result: ValueId, kind: Binary, input: ValueId) -> bool {
        let Some(Op::Binary { op, left, right }) = self.defs.op(result) else {
            return false;
        };
        op == kind
            && left == input
            && matches!(self.defs.op(right), Some(Op::Constant { value: 1 }))
    }

    fn test(&self, id: RegionId, expected: ValueId) -> Option<(RegionId, RegionId)> {
        let p = self.p;
        let (
            &Op::If {
                condition,
                then_region,
                else_region,
                ..
            },
            results,
        ) = p.walk(id).next_back()?
        else {
            return None;
        };
        let Op::Compare {
            relation: Relation::Equal,
            left,
            right,
        } = self.defs.op(condition)?
        else {
            return None;
        };
        (left == expected && self.zero(right) && p.outgoing(id) == results)
            .then_some((then_region, else_region))
    }

    fn exits(&self, id: RegionId, exit: Exit, values: &[ValueId]) -> bool {
        self.p
            .region(id)
            .terminator
            .is_some_and(|t| t.exit == exit && self.p.values(t.values) == values)
    }

    fn filter(&self, id: RegionId) -> Option<ShapeId> {
        let p = self.p;
        let &[buf, i, n, out, start, len] = p.values(p.region(id).params) else {
            return None;
        };
        let (done, read) = self.test(id, n)?;
        if steps(p, id).len() != 2
            || p.region(id).terminator?.exit != Exit::Break
            || !steps(p, done).is_empty()
            || !self.exits(done, Exit::Yield, &[out, start, len])
        {
            return None;
        }
        self.read(read, [buf, i, n], [out, start, len])
    }

    fn read(
        &self,
        read: RegionId,
        [buf, at, count]: [ValueId; 3],
        [out, start, len]: [ValueId; 3],
    ) -> Option<ShapeId> {
        let p = self.p;
        let ops = steps(p, read);
        let [
            (_, [field]),
            (_, [pos]),
            (_, [size]),
            (_, [next]),
            (_, [left]),
            (Op::Compare { .. }, _),
            (Op::If { .. }, []),
        ] = ops.as_slice()
        else {
            return None;
        };
        let (skip, keep) = self.test(read, *size)?;
        if p.region(read).terminator.is_some()
            || !steps(p, skip).is_empty()
            || !self.step(*next, Binary::Add, at)
            || !self.step(*left, Binary::Sub, count)
            || !self.exits(skip, Exit::Continue, &[buf, *next, *left, out, start, len])
        {
            return None;
        }
        let fields = [*field, *pos, *size];
        let shape = self.keep(keep, [buf, *next, *left], [out, start, len], fields)?;
        self.reads_element(fields, buf, at, shape).then_some(shape)
    }

    fn reads_element(
        &self,
        fields: [ValueId; 3],
        input: ValueId,
        at: ValueId,
        expected: ShapeId,
    ) -> bool {
        (0..).zip(fields).all(|(index, value)| {
            let Some(Op::BufferField {
                buffer,
                start,
                index: field,
                shape,
            }) = self.defs.op(value)
            else {
                return false;
            };
            (buffer, start, field, shape) == (input, at, index, expected)
        })
    }

    fn keep(
        &self,
        keep: RegionId,
        [buf, next, left]: [ValueId; 3],
        [out, start, len]: [ValueId; 3],
        fields: [ValueId; 3],
    ) -> Option<ShapeId> {
        let p = self.p;
        let writes = steps(p, keep);
        let [
            (Op::BufferAppend { operands, shape }, [new, at]),
            (_, [more]),
        ] = writes.as_slice()
        else {
            return None;
        };
        let args = p.values(*operands);
        if args[..3] != [out, start, len]
            || args[3..] != fields
            || !self.step(*more, Binary::Add, len)
            || !self.exits(keep, Exit::Continue, &[buf, next, left, *new, *at, *more])
        {
            return None;
        }
        Some(*shape)
    }

    fn producer(
        &self,
        id: RegionId,
        seed: &[ValueId],
        shape: ShapeId,
        exit: Exit,
    ) -> Option<Producer> {
        let p = self.p;
        let params = p.values(p.region(id).params);
        let [finish, write, skip] = self.branches(id, exit)?;
        let end = p.outgoing(finish);
        let Op::BufferAppend { operands, .. } = self.defs.op(*end.first()?)? else {
            return None;
        };
        let source = p.values(operands).get(..3)?;
        let at = params.windows(3).position(|s| s == source)?;
        let range = at..at + 3;
        if !self.empty(seed.get(range.clone())?)
            || p.outgoing(skip).get(range.clone())? != source
            || [write, skip].iter().any(|&r| {
                !p.region(r)
                    .terminator
                    .is_some_and(|t| t.exit == Exit::Continue)
            })
        {
            return None;
        }
        // Each append and the unchanged back edge take the triple.
        // The two increments each read the length once more.
        for (&v, n) in source.iter().zip([3, 3, 5]) {
            if self.uses[v.index()] != n {
                return None;
            }
        }
        if !self.only_edges(id, [id, write, skip]) {
            return None;
        }
        let first = self.write(write, p.outgoing(write).get(range)?, shape, source)?;
        let last = self.write(finish, end, shape, source)?;
        Some(Producer {
            at,
            writes: [first, last],
        })
    }

    fn branches(&self, id: RegionId, exit: Exit) -> Option<[RegionId; 3]> {
        let p = self.p;
        let (
            &Op::If {
                then_region: finish,
                else_region: read,
                ..
            },
            results,
        ) = p.walk(id).next_back()?
        else {
            return None;
        };
        if !self.exits(id, exit, results)
            || p.region(finish).terminator?.exit != Exit::Yield
            || p.region(read).terminator.is_some()
        {
            return None;
        }
        let (
            &Op::If {
                then_region: write,
                else_region: skip,
                ..
            },
            [],
        ) = p.walk(read).next_back()?
        else {
            return None;
        };
        Some([finish, write, skip])
    }

    fn only_edges(&self, id: RegionId, allowed: [RegionId; 3]) -> bool {
        let p = self.p;
        let mut work = vec![id];
        while let Some(region) = work.pop() {
            if !allowed.contains(&region)
                && p.region(region)
                    .terminator
                    .is_some_and(|t| t.exit != Exit::Yield)
            {
                return false;
            }
            for op in p.ops(region) {
                if let Op::If {
                    then_region,
                    else_region,
                    ..
                } = *op
                {
                    work.extend([then_region, else_region]);
                }
            }
        }
        true
    }

    fn write(
        &self,
        id: RegionId,
        values: &[ValueId],
        shape: ShapeId,
        source: &[ValueId],
    ) -> Option<(ValueId, ValueId)> {
        let p = self.p;
        let &[next, start, more] = values else {
            return None;
        };
        let ops: Vec<_> = p
            .walk(id)
            .filter(|(op, _)| !matches!(op, Op::Constant { .. } | Op::Convert { .. }))
            .collect();
        let [
            ..,
            (Op::BufferAppend { operands, shape: s }, pair),
            (_, [len]),
        ] = ops.as_slice()
        else {
            return None;
        };
        let args = p.values(*operands);
        (*s == shape
            && *pair == [next, start]
            && *len == more
            && args.len() == 6
            && &args[..3] == source
            && p.class(args[5]) == Class::Word
            && p.class(more) == Class::Word
            && p.class(source[2]) == Class::Word
            && self.step(more, Binary::Add, source[2])
            && values.iter().all(|v| self.uses[v.index()] == 1))
        .then_some((next, more))
    }
}

impl Pass for Fusion {
    fn op(&mut self, r: &Rebuild, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::Loop { body, initial } if self.filters.contains(&body) => {
                r.stand(results, &r.args(initial)[..3]);
            }
            Op::BufferAppend { operands, shape } if self.lengths.contains_key(&results[0]) => {
                let args = r.args(operands);
                let mut classes = r.classes(results);
                classes.push(Class::Word);
                let values = b.if_(
                    args[5],
                    &classes,
                    |b| {
                        let [next, at] = b.buffer_append(
                            BufferSlice::new(args[0], args[1], args[2]),
                            shape,
                            &args[3..],
                        );
                        let one = b.constant(Class::Word, 1);
                        let n = b.binary(Binary::Add, args[2], one);
                        b.yield_(&[next, at, n]);
                    },
                    |b| b.yield_(&args[..3]),
                );
                r.stand(results, &values[..2]);
                r.stands_for(self.lengths[&results[0]], values[2]);
            }
            Op::Binary { .. } if self.replaced.contains(&results[0]) => (),
            _ => return false,
        }
        true
    }
}
