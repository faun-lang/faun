//! Feed slices into a single forward consumer before placing claims.
//! The consumer supplies the step, including its branches and its own
//! accumulator. The splitter supplies the two places to run that step.
mod write;
use super::definitions::Definitions;
use super::{
    Binary, Class, Exit, FunctionId, Op, Program, Range, RegionId, Relation, ShapeId, ValueId,
};
use rustc_hash::FxHashMap as Map;

#[derive(Clone, Copy)]
struct Walk {
    function: Option<FunctionId>,
    body: RegionId,
    initial: Range,
}

impl Walk {
    fn of(p: &Program, op: Op) -> Option<Self> {
        match op {
            Op::Loop { body, initial } => Some(Self {
                function: None,
                body,
                initial,
            }),
            Op::Call { function, args } => {
                let entry = p.function(function).body()?;
                let mut ops = p.walk(entry);
                let (&Op::Loop { body, initial }, []) = ops.next()? else {
                    return None;
                };
                (ops.next().is_none()
                    && p.region(entry).terminator.is_none()
                    && p.values(initial) == p.values(p.region(entry).params))
                .then_some(Self {
                    function: Some(function),
                    body,
                    initial: args,
                })
            }
            _ => None,
        }
    }

    const fn exit(self) -> Exit {
        if self.function.is_some() {
            Exit::Return
        } else {
            Exit::Break
        }
    }
}

struct Pair {
    /// Where two zero words are omitted from the helper arguments.
    omitted: Option<usize>,
    split: Walk,
    fold: Walk,
    producer: Producer,
    consumer: Consumer,
}

struct Consumer {
    read: RegionId,
    result: usize,
    shape: ShapeId,
    advance: [ValueId; 2],
}

pub(super) fn slices(p: &Program) -> Option<Program> {
    let mut scan = None;
    let mut pairs = Map::default();
    for region in p.regions.ids() {
        let mut previous = None;
        for (op, results) in p.walk(region) {
            if matches!(
                op,
                Op::Constant { .. } | Op::Known(_) | Op::BufferEmpty { .. } | Op::Convert { .. }
            ) {
                continue;
            }
            let Some(walk) = Walk::of(p, *op) else {
                previous = None;
                continue;
            };
            let input = p.values(walk.initial);
            if let Some((split, values)) = previous
                && input.len() > 3
                && input.get(..3) == Some(values)
                && !results.is_empty()
                && let Some(pair) = scan.get_or_insert_with(|| Scan::new(p)).pair(split, walk)
            {
                pairs.insert(results[0], pair);
                previous = None;
                continue;
            }
            previous =
                (results.len() == 3 && p.class(results[0]).is_buffer()).then_some((walk, results));
        }
    }
    (!pairs.is_empty()).then(|| write::apply(p, pairs))
}

struct Producer {
    at: usize,
    writes: [Write; 2],
}

#[derive(Clone, Copy)]
struct Write {
    buffer: ValueId,
    length: ValueId,
    piece: [ValueId; 3],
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

    fn branch(&self, id: RegionId, exit: Exit) -> Option<(ValueId, RegionId, RegionId)> {
        let (
            &Op::If {
                condition,
                then_region,
                else_region,
            },
            results,
        ) = self.p.walk(id).next_back()?
        else {
            return None;
        };
        self.exits(id, exit, results)
            .then_some((condition, then_region, else_region))
    }

    fn exits(&self, id: RegionId, exit: Exit, values: &[ValueId]) -> bool {
        self.p
            .region(id)
            .terminator
            .is_some_and(|t| t.exit == exit && self.p.values(t.values) == values)
    }

    fn pair(&self, split: Walk, fold: Walk) -> Option<Pair> {
        let p = self.p;
        let input = p.values(fold.initial);
        if split.function.is_some() != fold.function.is_some()
            || input[..3].iter().any(|v| self.uses[v.index()] != 1)
        {
            return None;
        }
        // The helper takes the splitter state minus its list and the fold
        // state minus the input list. Omit two zero words if it would exceed
        // the 6502 limit of sixteen parameters.
        let split_args = p.values(split.initial).len();
        let arity = (split_args + input.len()).saturating_sub(6);
        let omit = fold.function.is_some() && arity > 16;
        if omit
            && (arity > 18
                || !input.get(4..6)?.iter().all(|&v| self.zero(v))
                || !p.values(p.region(fold.body).params)[4..6]
                    .iter()
                    .all(|&v| p.class(v) == Class::Word))
        {
            return None;
        }
        for function in [split.function, fold.function].into_iter().flatten() {
            let entry = p.function(function).body()?;
            if p.values(p.region(entry).params)
                .iter()
                .any(|v| self.uses[v.index()] != 1)
            {
                return None;
            }
        }
        let consumer = self.consumer(fold)?;
        let producer = self.producer(split, consumer.shape)?;
        Some(Pair {
            omitted: omit.then(|| split_args - 2),
            split,
            fold,
            producer,
            consumer,
        })
    }

    fn consumer(&self, walk: Walk) -> Option<Consumer> {
        let p = self.p;
        let id = walk.body;
        let params = p.values(p.region(id).params);
        let (condition, done, read) = self.branch(id, walk.exit())?;
        let Op::Compare {
            relation: Relation::Equal,
            left,
            right,
        } = self.defs.op(condition)?
        else {
            return None;
        };
        let result = p.outgoing(done).len();
        if steps(p, id).len() != 2
            || left != params[2]
            || !self.zero(right)
            || self.uses[condition.index()] != 1
            || !steps(p, done).is_empty()
            || result == 0
            || !self.exits(done, Exit::Yield, params.get(3..3 + result)?)
        {
            return None;
        }
        self.reader(read, result, params)
    }

    fn reader(&self, read: RegionId, result: usize, params: &[ValueId]) -> Option<Consumer> {
        let p = self.p;
        let ops = steps(p, read);
        let (Op::BufferField { shape, .. }, _) = ops.first()? else {
            return None;
        };
        let fields = ops
            .iter()
            .take_while(|(op, _)| {
                matches!(op,
                    Op::BufferField{buffer,start,index:0..=2,shape:field}
                        if [*buffer,*start]==params[..2] && field==shape
                )
            })
            .count();
        let [(_, [next]), (_, [left]), ..] = &ops[fields..] else {
            return None;
        };
        let (next, left) = (*next, *left);
        let edges = self.edges(read, Some(params[0]))?;
        if edges
            .iter()
            .any(|&id| p.outgoing(id).get(..3) != Some(&[params[0], next, left]))
        {
            return None;
        }
        let edges = edges.len();
        // No other observation of the list, the cursor or the remaining count.
        if !self.step(next, Binary::Add, params[1])
            || !self.step(left, Binary::Sub, params[2])
            || [params[0], params[1], params[2], next, left].map(|v| self.uses[v.index()])
                != [fields + edges, fields + 1, 2, edges, edges]
        {
            return None;
        }
        Some(Consumer {
            read,
            result,
            shape: *shape,
            advance: [next, left],
        })
    }

    // The only exits below the loop test must be back edges. A consumer
    // may read the current slice, but cannot inspect another list element.
    fn edges(&self, id: RegionId, input: Option<ValueId>) -> Option<Vec<RegionId>> {
        let p = self.p;
        let mut pending = vec![id];
        let mut edges = Vec::new();
        while let Some(region) = pending.pop() {
            for op in p.ops(region) {
                match *op {
                    Op::If {
                        then_region,
                        else_region,
                        ..
                    } => pending.extend([then_region, else_region]),
                    Op::BufferField { buffer, .. }
                        if input.is_none_or(|v| region == id && v == buffer) => {}
                    Op::Loop { body, .. } if input.is_none() && self.passthrough(body) => (),
                    Op::Known(_)
                    | Op::Constant { .. }
                    | Op::Binary { .. }
                    | Op::Compare { .. }
                    | Op::Convert { .. }
                    | Op::BufferExtend { .. }
                    | Op::BufferAppend { .. } => (),
                    _ => return None,
                }
            }
            if region != id || input.is_some() {
                match p.region(region).terminator.map(|t| t.exit) {
                    Some(Exit::Continue) => edges.push(region),
                    Some(Exit::Yield) if region != id => (),
                    None => (),
                    _ => return None,
                }
            }
        }
        (!edges.is_empty()).then_some(edges)
    }

    fn passthrough(&self, body: RegionId) -> bool {
        self.p
            .ops(body)
            .iter()
            .all(|op| matches!(op, Op::Constant { .. } | Op::Convert { .. }))
            && self
                .p
                .region(body)
                .terminator
                .is_some_and(|t| t.exit == Exit::Break)
    }

    fn producer(&self, walk: Walk, shape: ShapeId) -> Option<Producer> {
        let p = self.p;
        let id = walk.body;
        let seed = p.values(walk.initial);
        let (_, finish, read) = self.branch(id, walk.exit())?;
        if p.region(finish).terminator?.exit != Exit::Yield || p.region(read).terminator.is_some() {
            return None;
        }
        let end = p.outgoing(finish);
        let Op::BufferAppend { operands, .. } = self.defs.op(*end.first()?)? else {
            return None;
        };
        let source = p.values(operands).get(..3)?;
        let params = p.values(p.region(id).params);
        let at = params.windows(3).position(|s| s == source)?;
        let range = at..at + 3;
        if !self.empty(seed.get(range.clone())?) {
            return None;
        }
        let mut append = None;
        let edges = self.edges(id, None)?;
        for &edge in &edges {
            let values = p.outgoing(edge).get(range.clone())?;
            if values != source
                && append
                    .replace(self.write(edge, values, shape, source)?)
                    .is_some()
            {
                return None;
            }
        }
        // Each edge passes the list or appends to it. The final write
        // takes it once more. Only the two increments may read its length.
        for (&v, extra) in source.iter().zip([0, 0, 2]) {
            if self.uses[v.index()] != edges.len() + 1 + extra {
                return None;
            }
        }
        let last = self.write(finish, end, shape, source)?;
        Some(Producer {
            at,
            writes: [append?, last],
        })
    }

    fn write(
        &self,
        id: RegionId,
        values: &[ValueId],
        shape: ShapeId,
        source: &[ValueId],
    ) -> Option<Write> {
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
        .then(|| Write {
            buffer: next,
            length: more,
            piece: [args[3], args[4], args[5]],
        })
    }
}
