//! A recursive map that returns one record for each input slot.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::ir::ownership::OwnedParameters;
use crate::ir::{
    Binary, Class, Exit, FunctionId, Op, Program, RegionId, Relation, ShapeId, Terminator, ValueId,
};

pub(in crate::ir) struct Map {
    carried: usize,
    pub(in crate::ir) round: RegionId,
    pub(in crate::ir) step: RegionId,
    pub(in crate::ir) shape: ShapeId,
    pub(in crate::ir) child: ValueId,
    pub(in crate::ir) unchanged: Vec<bool>,
    pub(in crate::ir) retained: Vec<ValueId>,
    pub(in crate::ir) fallback_reads: Vec<Option<ValueId>>,
}

/// Find maps whose callers always start with the empty accumulator. Inside
/// the loop, the sole back edge advances the source and appends one record.
pub(in crate::ir) fn maps(source: &Program) -> HashMap<FunctionId, Map> {
    if source.word().bits() < 32 {
        return HashMap::default();
    }
    let mut maps: HashMap<_, _> = source
        .functions
        .iter_enumerated()
        .filter_map(|(id, function)| Some((id, Map::of(source, id, function.body()?)?)))
        .collect();
    if !maps.is_empty() {
        keep_empty_entries(source, &mut maps);
    }
    maps
}

fn keep_empty_entries(source: &Program, maps: &mut HashMap<FunctionId, Map>) {
    let mut zero = HashSet::default();
    let mut empty = HashSet::default();
    for (op, results) in source.ops.iter().zip(&source.results) {
        let Some(&result) = source.values(*results).first() else {
            continue;
        };
        match *op {
            Op::Constant { value: 0 } => {
                zero.insert(result);
            }
            Op::BufferEmpty { .. } => {
                empty.insert(result);
            }
            _ => {}
        }
    }
    let starts_empty = |args: &[ValueId]| {
        let [buffer, start, len] = tail(args);
        empty.contains(&buffer) && zero.contains(&start) && zero.contains(&len)
    };
    for op in &source.ops {
        if let Op::Call { function, args, .. } = *op
            && maps.contains_key(&function)
            && !starts_empty(source.values(args))
        {
            maps.remove(&function);
        }
    }
    for region in &source.regions {
        if let Some(end) = region.terminator
            && let Exit::TailCall(function) = end.exit
            && maps.contains_key(&function)
            && !starts_empty(source.values(end.values))
        {
            maps.remove(&function);
        }
    }
}

impl Map {
    pub(in crate::ir) fn outputs(&self, state: &[ValueId]) -> Vec<ValueId> {
        map_outputs(state, self.carried).expect("the map returns its state and output slice")
    }

    // No nonempty buffer of this recursive type ever gains a second
    // owner. Only empty lists, fresh rooms and appends can create one.
    // The sole permitted claim is the child this very map transfers
    // directly from its slot when the parent is unique.
    pub(in crate::ir) fn private(&self, p: &Program, owned: &OwnedParameters) -> bool {
        isolated(p, p.class(self.child)) && self.transfers_only(p, owned)
    }

    fn transfers_only(&self, p: &Program, owned: &OwnedParameters) -> bool {
        let tree = |v| p.class(v) == p.class(self.child);
        let transfers = |id: FunctionId, args| {
            p.function(id).body().is_some()
                && p.values(args)
                    .iter()
                    .enumerate()
                    .all(|(at, &v)| !tree(v) || owned[id][at])
        };
        for region in &p.regions {
            if let Some(end) = region.terminator
                && let Exit::TailCall(id) = end.exit
                && p.values(end.values).iter().copied().any(tree)
                && !transfers(id, end.values)
            {
                return false;
            }
        }
        p.bodies()
            .flat_map(|id| p.walk_within(id))
            .all(|(&op, results)| {
                let produces = results.iter().copied().any(tree);
                if !produces && !p.operands(&op).any(tree) {
                    return true;
                }
                match op {
                    Op::Claim { value } => value == self.child,
                    Op::Release { .. } | Op::Loop { .. } | Op::If { .. } => true,
                    Op::BufferField { buffer, shape, .. } => {
                        tree(buffer)
                            && shape == self.shape
                            && (!produces || results == [self.child])
                    }
                    Op::BufferAppend { shape, .. }
                    | Op::BufferEmpty { shape }
                    | Op::BufferRoom { shape, .. } => shape == self.shape && tree(results[0]),
                    Op::Call { function, args, .. } => transfers(function, args),
                    _ => false,
                }
            })
    }

    fn of(source: &Program, id: FunctionId, body: RegionId) -> Option<Self> {
        input(source, source.values(source.region(body).params))?;
        let round = tail_loop(source, body)?;
        let input = source.values(source.region(body).params)[0];
        let (step, carried) = map_step(source, round, input)?;
        Step::of(source, id, round, step, carried)
    }
}

// A slot can pass a buffer under a different type at a call or join.
// Exact class checks are sufficient only outside such families.
fn isolated(p: &Program, class: Class) -> bool {
    let Class::Buffer(ty) = class else {
        return false;
    };
    p.type_(ty).members.is_empty() && !p.type_ids().any(|id| p.type_(id).members.contains(&ty))
}

pub(in crate::ir) fn tail_loop(source: &Program, body: RegionId) -> Option<RegionId> {
    let params = source.values(source.region(body).params);

    let mut ops = source.walk(body);
    let (
        &Op::Loop {
            initial,
            body: round,
        },
        results,
    ) = ops.next()?
    else {
        return None;
    };
    if ops.next().is_some()
        || source.values(initial) != params
        || !results.is_empty()
        || source.region(body).terminator.is_some()
    {
        return None;
    }
    Some(round)
}

pub(in crate::ir) fn is_step(
    source: &Program,
    region: RegionId,
    value: ValueId,
    operation: Binary,
    before: ValueId,
) -> bool {
    let Some(right) = source.walk(region).find_map(|(op, results)| match *op {
        Op::Binary { op, left, right }
            if results == [value] && op == operation && left == before =>
        {
            Some(right)
        }
        _ => None,
    }) else {
        return false;
    };
    source
        .walk(region)
        .any(|(op, results)| results == [right] && *op == Op::Constant { value: 1 })
}

fn map_step(source: &Program, round: RegionId, input: ValueId) -> Option<(RegionId, usize)> {
    let state = source.values(source.region(round).params);
    let mut walk = source.walk(round);
    let (&Op::Constant { value: 0 }, &[zero]) = walk.next()? else {
        return None;
    };
    let (test, &[done]) = walk.next()? else {
        return None;
    };
    let expected = Op::Compare {
        relation: Relation::Equal,
        left: state[2],
        right: zero,
    };
    let (
        &Op::If {
            condition,
            then_region,
            else_region,
        },
        results,
    ) = walk.next()?
    else {
        return None;
    };
    let carried = results.len().checked_sub(3)?;
    let outputs = map_outputs(state, carried)?;
    let release = walk.next();
    if release.is_some_and(|(op, _)| *op != Op::Release { value: input })
        || walk.next().is_some()
        || *test != expected
        || condition != done
        || !source.ops(then_region).is_empty()
        || !exits(source, then_region, Exit::Yield, &outputs)
        || !exits(source, round, Exit::Return, results)
    {
        return None;
    }
    Some((else_region, carried))
}

// A map with a reduction returns the scalar state just after the
// input slice, followed by the output slice at the end of the loop state.
fn map_outputs(state: &[ValueId], carried: usize) -> Option<Vec<ValueId>> {
    let mut out = state[..state.len() - 3].get(3..3 + carried)?.to_vec();
    out.extend(tail(state));
    Some(out)
}

fn input(source: &Program, params: &[ValueId]) -> Option<ValueId> {
    let &[input, start, len, ref rest @ ..] = params else {
        return None;
    };
    if rest.len() < 3 {
        return None;
    }
    let [output, first, count] = tail(rest);
    let class = source.class(input);
    (class.is_buffer()
        && source.class(output) == class
        && [start, len, first, count]
            .into_iter()
            .all(|v| source.class(v) == Class::Word)
        && rest[..rest.len() - 3]
            .iter()
            .all(|&v| scalar(source.class(v))))
    .then_some(input)
}

const fn scalar(class: Class) -> bool {
    matches!(class, Class::Word | Class::Bounded(_) | Class::Natural)
}

fn exits(source: &Program, region: RegionId, exit: Exit, values: &[ValueId]) -> bool {
    source
        .region(region)
        .terminator
        .is_some_and(|end| end.exit == exit && source.values(end.values) == values)
}

fn tail(values: &[ValueId]) -> [ValueId; 3] {
    values[values.len() - 3..]
        .try_into()
        .expect("three slice operands")
}

struct Step<'a> {
    source: &'a Program,
    state: &'a [ValueId],
    carried: usize,
    region: RegionId,
    shape: ShapeId,
    reads: Vec<Option<ValueId>>,
    copies: HashMap<ValueId, ValueId>,
}

impl<'a> Step<'a> {
    fn of(
        source: &'a Program,
        id: FunctionId,
        round: RegionId,
        step: RegionId,
        carried: usize,
    ) -> Option<Map> {
        let state = source.values(source.region(round).params);
        let (&Op::BufferAppend { operands, shape }, written) = source
            .walk(step)
            .find(|(op, _)| matches!(op, Op::BufferAppend { .. }))?
        else {
            return None;
        };
        let leaves = source.shaped(shape);
        let [child, Class::Word, Class::Word, rest @ ..] = leaves else {
            return None;
        };
        // The recursive slice starts the flat record. A by-value sum has
        // a tag before its payload and cannot use this rule.
        if !child.is_buffer() || rest.is_empty() || !rest.iter().copied().all(scalar) {
            return None;
        }
        let mut scan = Self {
            source,
            state,
            carried,
            region: step,
            shape,
            reads: vec![None; leaves.len()],
            copies: HashMap::default(),
        };
        let append = source.values(operands);
        if append[..3] != tail(state) || !scan.advances(written) {
            return None;
        }
        let recursive = scan.read_step(id)?;
        scan.finish(round, &recursive, &append[3..])
    }

    fn advances(&self, written: &[ValueId]) -> bool {
        let Some(end) = self.source.region(self.region).terminator else {
            return false;
        };
        let next = self.source.values(end.values);
        let at = next.len().saturating_sub(3);
        let [_, _, len] = tail(self.state);
        end.exit == Exit::Continue
            && next.len() == self.state.len()
            && next[0] == self.state[0]
            && next[3 + self.carried..at] == self.state[3 + self.carried..at]
            && next[at..at + 2] == *written
            && is_step(
                self.source,
                self.region,
                next[1],
                Binary::Add,
                self.state[1],
            )
            && is_step(
                self.source,
                self.region,
                next[2],
                Binary::Sub,
                self.state[2],
            )
            && is_step(self.source, self.region, next[at + 2], Binary::Add, len)
    }

    fn read_step(&mut self, id: FunctionId) -> Option<Recursive<'a>> {
        let mut recursive = None;
        let mut appended = false;
        for (op, results) in self.source.walk(self.region) {
            match *op {
                Op::BufferField {
                    buffer,
                    start,
                    index,
                    shape,
                } if [buffer, start] == self.state[..2] && shape == self.shape => {
                    let read = self.reads.get_mut(usize::try_from(index).ok()?)?;
                    if read.replace(results[0]).is_some() {
                        return None;
                    }
                }
                Op::Call { function, args, .. } if id == function && recursive.is_none() => {
                    recursive = Some(Recursive {
                        args: self.source.values(args),
                        results,
                    });
                }
                Op::BufferEmpty { shape } if shape == self.shape => {}
                Op::BufferAppend { shape, .. } if shape == self.shape && !appended => {
                    appended = true;
                }
                Op::Claim { .. } | Op::Release { .. } => {}
                _ if self.computation(*op, results) => {}
                _ => return None,
            }
        }
        recursive
    }

    fn computation(&mut self, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::If {
                then_region,
                else_region,
                ..
            } => self.branches([then_region, else_region], results),
            Op::Loop { initial, body } => {
                let mut held = self.source.values(initial).iter().chain(results);
                held.all(|&v| scalar(self.source.class(v))) && self.rounds(body)
            }
            Op::Constant { .. }
            | Op::NaturalConstant(_)
            | Op::Binary { .. }
            | Op::Compare { .. }
            | Op::Convert { .. }
            | Op::Shift { .. }
            | Op::Select { .. }
            | Op::Float { .. }
            | Op::Count { .. }
            | Op::SwapBytes { .. }
            | Op::Truncate { .. } => self
                .source
                .operands(&op)
                .chain(results.iter().copied())
                .all(|v| scalar(self.source.class(v))),
            // A scalar helper cannot keep the child or share the input.
            // Only the recursive call takes ownership of a child.
            Op::Call { args, .. } => self
                .source
                .values(args)
                .iter()
                .chain(results)
                .all(|&v| scalar(self.source.class(v))),
            Op::Release { value } => self.source.class(value) == Class::Natural,
            _ => false,
        }
    }

    /// Whether `region`, in a loop, only computes and stays in the function.
    fn rounds(&mut self, region: RegionId) -> bool {
        let source = self.source;
        let leaves = |end: Terminator| end.exit.is_leaving();
        !source.region(region).terminator.is_some_and(leaves)
            && source.walk(region).all(|(&op, results)| match op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => self.rounds(then_region) && self.rounds(else_region),
                _ => self.computation(op, results),
            })
    }

    fn branches(&mut self, arms: [RegionId; 2], results: &[ValueId]) -> bool {
        for arm in arms {
            if self.source.yielded(arm).is_none()
                || !self
                    .source
                    .walk(arm)
                    .all(|(op, results)| self.computation(*op, results))
            {
                return false;
            }
        }
        if !results.iter().all(|&v| scalar(self.source.class(v))) {
            return false;
        }
        for ((&left, &right), &result) in self
            .source
            .outgoing(arms[0])
            .iter()
            .zip(self.source.outgoing(arms[1]))
            .zip(results)
        {
            let left = self.origin(left);
            if left == self.origin(right) {
                self.copies.insert(result, left);
            }
        }
        true
    }

    fn origin(&self, value: ValueId) -> ValueId {
        self.copies.get(&value).copied().unwrap_or(value)
    }

    fn finish(self, round: RegionId, recursive: &Recursive<'a>, fields: &[ValueId]) -> Option<Map> {
        let [child, start, len] = <[ValueId; 3]>::try_from(recursive.args.get(..3)?).ok()?;
        if self.source.class(child) != self.source.class(self.state[0])
            || self.reads[..3] != [Some(child), Some(start), Some(len)]
            || fields[..3] != tail(recursive.results)
        {
            return None;
        }
        let mut unchanged: Vec<_> = fields
            .iter()
            .zip(&self.reads)
            .map(|(&built, read)| Some(self.origin(built)) == *read)
            .collect();
        unchanged[2] = true;
        let retained = self.natural_leaves(fields, &unchanged)?;
        self.check_uses(child, &retained)?;
        let fallback_reads = self.fallback_reads(fields, &retained);
        Some(Map {
            carried: self.carried,
            round,
            step: self.region,
            shape: self.shape,
            child,
            unchanged,
            retained,
            fallback_reads,
        })
    }

    fn fallback_reads(&self, fields: &[ValueId], retained: &[ValueId]) -> Vec<Option<ValueId>> {
        let mut used = HashSet::default();
        for op in self.source.every(self.region) {
            match *op {
                Op::BufferAppend { .. } => continue,
                Op::Claim { value } if retained.contains(&value) => continue,
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    used.extend(self.source.outgoing(then_region));
                    used.extend(self.source.outgoing(else_region));
                }
                _ => {}
            }
            used.extend(self.source.operands(op));
        }
        used.extend(self.source.outgoing(self.region));
        self.reads
            .iter()
            .zip(fields)
            .map(|(&read, &field)| read.filter(|&value| value == field && !used.contains(&value)))
            .collect()
    }

    fn natural_leaves(&self, fields: &[ValueId], unchanged: &[bool]) -> Option<Vec<ValueId>> {
        let mut retained = Vec::new();
        for (at, &class) in self.source.shaped(self.shape).iter().enumerate().skip(3) {
            if class == Class::Natural {
                if !unchanged[at] || self.reads[at] != Some(fields[at]) {
                    return None;
                }
                retained.push(fields[at]);
            }
        }
        Some(retained)
    }

    fn check_uses(&self, child: ValueId, retained: &[ValueId]) -> Option<()> {
        let input = self.state[0];
        let transfers = |value| value == child || retained.contains(&value);
        let mut claims = HashSet::default();
        for op in self.source.every(self.region) {
            match *op {
                Op::Claim { value } => {
                    let accepts = if transfers(value) {
                        claims.insert(value)
                    } else {
                        scalar(self.source.class(value))
                    };
                    if !accepts {
                        return None;
                    }
                }
                Op::Call { args, .. }
                    if self
                        .source
                        .values(args)
                        .iter()
                        .any(|v| retained.contains(v)) =>
                {
                    return None;
                }
                Op::Release { value } | Op::Convert { value }
                    if transfers(value) || value == input =>
                {
                    return None;
                }
                Op::Release { value } if !scalar(self.source.class(value)) => return None,
                _ => {}
            }
        }
        Some(())
    }
}

struct Recursive<'a> {
    args: &'a [ValueId],
    results: &'a [ValueId],
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Holds, ListForm};

    #[test]
    fn a_buffer_can_gain_another_owner_through_a_slot() {
        let (mut p, _) = Program::new("main");
        let lists = Holds::Elements(ListForm::Slice);
        let a = p.declare_type("A", lists);
        let b = p.declare_type("B", lists);
        let other = p.declare_type("C", lists);
        assert!(isolated(&p, Class::Buffer(a)));
        let slot = p.declare_slot(&[a, b]);
        assert!(!isolated(&p, Class::Buffer(a)));
        assert!(!isolated(&p, Class::Buffer(slot)));
        assert!(isolated(&p, Class::Buffer(other)));
    }
}
