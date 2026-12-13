//! Feed a private list of slices straight into its join. Keep the producer's
//! decisions about where pieces end. Every write except the final one is
//! followed by another piece, even when that piece is empty.
use super::super::rewrite::{self, Pass, Rebuild};
use super::super::{
    Binary, BufferSlice, Builder, Class, Exit, FunctionId, Op, Program, Range, RegionId, ShapeId,
    ValueId,
};
use super::{Producer, Scan, steps};
use rustc_hash::{FxHashMap as Map, FxHashSet as Set};

#[derive(Default)]
struct Pairs {
    skip: Set<ValueId>,
    calls: Map<ValueId, Pair>,
    helpers: Map<(FunctionId, FunctionId), FunctionId>,
}

struct Pair {
    split: FunctionId,
    args: Range,
    body: RegionId,
    producer: Producer,
    element: ShapeId,
}

pub(in crate::ir) fn joined(p: &Program) -> Option<Program> {
    let mut pairs = Pairs::default();
    let mut scan = None;
    for id in p.regions.ids() {
        let mut prev: Option<(FunctionId, Range, &[ValueId])> = None;
        for (op, results) in p.walk(id) {
            match *op {
                Op::Constant { .. } | Op::Known(_) | Op::BufferEmpty { .. } => (),
                Op::Call { function, args } if results.len() == 3 => {
                    let input = p.values(args);
                    if let Some((split, seed, values)) = prev
                        && input.len() == 10
                        && input[..3] == *values
                        && let Some(pair) = scan
                            .get_or_insert_with(|| Scan::new(p))
                            .pair(split, seed, function, input)
                    {
                        pairs.skip.insert(input[0]);
                        pairs.calls.insert(results[0], pair);
                    }
                    prev = Some((function, args, results));
                }
                _ => prev = None,
            }
        }
    }
    (!pairs.calls.is_empty()).then(|| super::super::prune(&rewrite::rebuild(p, &mut pairs)))
}

impl Scan<'_> {
    fn walk_body(&self, f: FunctionId) -> Option<RegionId> {
        let p = self.p;
        let entry = p.function(f).body()?;
        let ops: Vec<_> = p.walk(entry).collect();
        let [(Op::Loop { initial, body }, [])] = ops.as_slice() else {
            return None;
        };
        (p.region(entry).terminator.is_none()
            && p.values(*initial) == p.values(p.region(entry).params))
        .then_some(*body)
    }

    fn pair(
        &self,
        split: FunctionId,
        args: Range,
        join: FunctionId,
        input: &[ValueId],
    ) -> Option<Pair> {
        if !self.p.class(input[3]).is_buffer()
            || !input[..3].iter().all(|v| self.uses[v.index()] == 1)
            || !self.empty(&input[3..6])
            || !self.zero(input[9])
        {
            return None;
        }
        let body = self.walk_body(split)?;

        let (list, element) = self.join(self.walk_body(join)?, input[8])?;

        let producer = self.producer(body, self.p.values(args), list, Exit::Return)?;
        if !self.local(body) {
            return None;
        }
        Some(Pair {
            split,
            args,
            body,
            producer,
            element,
        })
    }

    fn local(&self, body: RegionId) -> bool {
        // A nested loop can leave the whole function, bypassing the final piece.

        let mut pending = vec![body];
        while let Some(id) = pending.pop() {
            if id != body
                && self
                    .p
                    .region(id)
                    .terminator
                    .is_some_and(|t| t.exit.is_leaving())
            {
                return false;
            }
            for op in self.p.ops(id) {
                match *op {
                    Op::If {
                        then_region,
                        else_region,
                        ..
                    } => pending.extend([then_region, else_region]),
                    Op::Loop { body, .. } => pending.push(body),
                    Op::BufferAppend { .. }
                    | Op::BufferField { .. }
                    | Op::Compare { .. }
                    | Op::Binary { .. }
                    | Op::Constant { .. }
                    | Op::Convert { .. } => (),
                    _ => return false,
                }
            }
        }
        true
    }

    fn join(&self, id: RegionId, length: ValueId) -> Option<(ShapeId, ShapeId)> {
        let p = self.p;
        let &[buf, i, n, out, start, len, sep, at, size, flag] = p.values(p.region(id).params)
        else {
            return None;
        };
        let (done, read) = self.test(id, n)?;
        if steps(p, id).len() != 2
            || p.region(id).terminator?.exit != Exit::Return
            || !steps(p, done).is_empty()
            || !self.exits(done, Exit::Yield, &[out, start, len])
        {
            return None;
        }
        let (first, more) = self.test(read, flag)?;
        let (shape, fields) = self.piece(read, [buf, i, n])?;
        let rest = p.outgoing(first).get(..3)?;
        if !steps(p, first).is_empty() {
            return None;
        }
        let element = self.extensions(more, [out, start, len], fields, [sep, at, size], length)?;
        for (branch, joined) in [(first, fields), (more, element.result)] {
            let edge = p.outgoing(branch);
            if p.region(branch).terminator?.exit != Exit::Continue
                || edge.len() != 10
                || &edge[..3] != rest
                || edge[3..6] != joined
                || edge[6..8] != [sep, at]
                || !self.same_size(edge[8], size, length)
                || !matches!(self.defs.op(edge[9]), Some(Op::Constant { value: 1 }))
            {
                return None;
            }
        }
        Some((shape, element.shape))
    }

    fn piece(
        &self,
        read: RegionId,
        [buf, index, count]: [ValueId; 3],
    ) -> Option<(ShapeId, [ValueId; 3])> {
        let ops = steps(self.p, read);
        let [
            (Op::BufferField { shape, .. }, [piece]),
            (_, [start]),
            (_, [len]),
            (_, [next]),
            (_, [left]),
            (Op::Compare { .. }, _),
            (Op::If { then_region, .. }, []),
        ] = ops.as_slice()
        else {
            return None;
        };
        let fields = [*piece, *start, *len];
        (self.p.region(read).terminator.is_none()
            && self.reads_element(fields, buf, index, *shape)
            && self.step(*next, Binary::Add, index)
            && self.step(*left, Binary::Sub, count)
            && self.p.outgoing(*then_region).get(..3)? == [buf, *next, *left])
        .then_some((*shape, fields))
    }

    fn same_size(&self, value: ValueId, param: ValueId, actual: ValueId) -> bool {
        value == param
            || matches!((self.defs.op(value),self.defs.op(actual)),
            (Some(Op::Constant{value:a}),Some(Op::Constant{value:b})) if a==b)
    }

    fn extensions(
        &self,
        id: RegionId,
        out: [ValueId; 3],
        fields: [ValueId; 3],
        [sep, at, size]: [ValueId; 3],
        length: ValueId,
    ) -> Option<Joined> {
        let ops = steps(self.p, id);
        let [first, first_len, second, second_len] = ops.as_slice() else {
            return None;
        };
        let prefix = self.extension(*first, *first_len, out, |value| {
            self.same_size(value, size, length)
        })?;
        let joined = self.extension(*second, *second_len, prefix.result, |value| {
            value == fields[2]
        })?;
        (joined.shape == prefix.shape && prefix.tail == [sep, at] && joined.tail == fields[..2])
            .then_some(joined)
    }

    fn extension(
        &self,
        extend: (&Op, &[ValueId]),
        add: (&Op, &[ValueId]),
        head: [ValueId; 3],
        matches: impl Fn(ValueId) -> bool,
    ) -> Option<Joined> {
        let (Op::BufferExtend { operands, shape }, [buffer, start]) = extend else {
            return None;
        };
        let (
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            },
            [len],
        ) = add
        else {
            return None;
        };
        let args = self.p.values(*operands);
        (args[..3] == head && *right == head[2] && matches(*left) && matches(args[5])).then_some(
            Joined {
                shape: *shape,
                result: [*buffer, *start, *len],
                tail: [args[3], args[4]],
            },
        )
    }
}

struct Joined {
    tail: [ValueId; 2],
    shape: ShapeId,
    result: [ValueId; 3],
}

impl Pass for Pairs {
    fn op(&mut self, r: &Rebuild, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Call { function, args } = op else {
            return false;
        };
        let Some(&key) = results.first() else {
            return false;
        };
        if self.skip.contains(&key) {
            return true;
        }
        let Some(pair) = self.calls.get(&key) else {
            return false;
        };
        let input = r.source().values(args);
        let mut actual = r.args(pair.args);
        let at = pair.producer.at;
        for i in 0..3 {
            actual[at + i] = r.value(input[6 + i]);
        }

        let helper = *self
            .helpers
            .entry((pair.split, function))
            .or_insert_with(|| pair.define(r, b, results));
        r.stand(results, &b.call(helper, &actual));
        true
    }
}

impl Pair {
    fn define(&self, r: &Rebuild, b: &mut Builder, results: &[ValueId]) -> FunctionId {
        let at = self.producer.at;

        let p = r.source();
        let mut params = r.classes(p.values(p.region(self.body).params));
        let output = r.classes(results);
        params[at..at + 3].copy_from_slice(&output);

        b.define_routine("seq.join_slices", &params, &output, |b, params| {
            // Passing the separator in the accumulator's place keeps the
            // helper within the producer's argument budget on small targets.
            let sep = &params[at..at + 3];
            let mut initial = params.to_vec();
            initial[at] = b.buffer_empty(r.object_type(results[0]), self.element);
            let zero = b.constant(Class::Word, 0);
            initial[at + 1..at + 3].fill(zero);
            let mut write = Write {
                pair: self,
                sep,
                output: &output,
            };
            b.loop_(&initial, &[], |b, state| {
                Rebuild::new(p).region(b, self.body, state, &mut write);
            });
        })
    }
}

struct Write<'a> {
    pair: &'a Pair,
    sep: &'a [ValueId],
    output: &'a [Class],
}

impl Pass for Write<'_> {
    fn op(&mut self, r: &Rebuild, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let writes = self.pair.producer.writes;
        match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } if results == r.source().outgoing(self.pair.body) => {
                let fresh = b.if_(
                    r.value(condition),
                    self.output,
                    |b| r.region(b, then_region, &[], &mut Write { ..*self }),
                    |b| r.region(b, else_region, &[], &mut Write { ..*self }),
                );
                r.stand(results, &fresh);
            }
            Op::BufferAppend { operands, .. } if writes.iter().any(|w| w.0 == results[0]) => {
                self.write(r, b, results, &r.args(operands));
            }
            Op::Binary { .. } if writes.iter().any(|w| w.1 == results[0]) => (),
            _ => return false,
        }
        true
    }
}

impl Write<'_> {
    fn write(&self, r: &Rebuild, b: &mut Builder, results: &[ValueId], args: &[ValueId]) {
        let writes = self.pair.producer.writes;
        let shape = self.pair.element;
        let piece = b.if_(
            args[2],
            self.output,
            |b| {
                let all = extend(b, &args[..3], &args[3..], shape);
                b.yield_(&all);
            },
            |b| b.yield_(&args[3..]),
        );
        let (first, len) = writes[0];
        if first == results[0] {
            let joined = extend(b, &piece, self.sep, shape);
            r.stand(results, &joined);
            r.stands_for(len, joined[2]);
        } else {
            r.stand(results, &piece);
            r.stands_for(writes[1].1, piece[2]);
        }
    }
}

fn extend(b: &mut Builder, x: &[ValueId], y: &[ValueId], shape: ShapeId) -> [ValueId; 3] {
    let slice = |v: &[ValueId]| BufferSlice::new(v[0], v[1], v[2]);
    let [buf, at] = b.buffer_extend(slice(x), slice(y), shape);
    let len = b.binary_at(Class::Word, Binary::Add, y[2], x[2]);
    [buf, at, len]
}
