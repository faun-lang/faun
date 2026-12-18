//! Run a guarded map up to the next change of its coordinates.
//! A successful column bound holds to the last interior column. Tests
//! on the row stay true throughout. Stop sooner if the input ends.

use super::{
    Binary, Builder, Class, HashSet, Invariant, Op, Pass, Plan, ReadInvariant, Reading, Rebuild,
    RegionId, Relation, Round, ValueId,
};

#[derive(Clone, Copy)]
pub(super) struct Run {
    index: ValueId,
    next: ValueId,
    end: ValueId,
    body: RegionId,
    converted: Option<ValueId>,
    margin: u64,
    gate: usize,
    inside: RegionId,
}

pub(super) fn find(
    read: &ReadInvariant<'_, '_>,
    plan: &Plan,
    body: RegionId,
    index: ValueId,
) -> Option<Run> {
    let r = read.reading;
    let Invariant::Outside(width) = plan.divisor else {
        return None;
    };
    if plan.start.is_some()
        || r.initial.len() != 1
        || !r.source.class(width).fits(plan.class, r.source.word())
        || !plan.class.fits(Class::Word, r.source.word())
    {
        return None;
    }
    let end = limit(r, body, index)?;
    if read.locals.contains(&end) || !r.source.class(end).fits(plan.class, r.source.word()) {
        return None;
    }
    let next = r.rounds[0][0];
    let guard = Guard {
        r,
        width,
        locals: read.locals,
        coords: plan.outputs,
    };
    // The repeated suffix must be straight-line.
    let (gate, inside, margin) = guard.last_branch(body)?;
    let mut run = Run {
        margin,
        index,
        next,
        end,
        body,
        converted: None,
        gate,
        inside,
    };
    (margin != 0 && run.supported(read)).then_some(run)
}

// Follow only the index test and branches already decided by the compiler.
fn limit(r: &Reading<'_>, body: RegionId, index: ValueId) -> Option<ValueId> {
    let p = r.source;
    let mut here = r.body;
    let mut limit = None;
    while here != body {
        let (last, rest) = p.ops(here).split_last()?;
        if !rest.iter().all(pure) {
            return None;
        }
        let &Op::If {
            condition,
            then_region,
            else_region,
        } = last
        else {
            return None;
        };
        if let Some(value) = r.constant(condition) {
            here = if value == 0 { else_region } else { then_region };
        } else {
            let Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            } = r.definitions.op(condition)?
            else {
                return None;
            };
            if left != index || limit.is_some() {
                return None;
            }
            limit = Some(right);
            here = else_region;
        }
    }
    limit
}

struct Guard<'a, 'b> {
    r: &'a Reading<'b>,
    width: ValueId,
    locals: &'a HashSet<ValueId>,
    coords: [ValueId; 2],
}

impl Guard<'_, '_> {
    fn last_branch(&self, body: RegionId) -> Option<(usize, RegionId, u64)> {
        let p = self.r.source;
        for at in p.region(body).ops.range().rev() {
            if let Op::If {
                condition,
                else_region,
                ..
            } = p.ops[at]
            {
                let mut budget = 48;
                let margin = self.margin(condition, false, &mut budget)?;
                return Some((at, else_region, margin));
            }
        }
        None
    }

    // Given this outcome, how many columns must be left at the end of
    // the row? Zero means the outcome holds to the boundary. None means
    // we could not prove it persists.
    fn margin(&self, value: ValueId, want: bool, left_to_check: &mut usize) -> Option<u64> {
        *left_to_check = left_to_check.checked_sub(1)?;
        match self.r.definitions.op(value)? {
            Op::Constant { value } => ((value != 0) == want).then_some(0),
            Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            } if self.r.is_zero(right) => {
                if self.column(left) {
                    return (!want).then_some(0);
                }
                if left == self.coords[1] {
                    return Some(0);
                }
                self.margin(left, !want, left_to_check)
            }
            Op::Compare {
                relation: Relation::Less,
                left,
                right,
            } if !self.locals.contains(&right) || self.r.constant(right).is_some() => {
                self.less(left, right, want)
            }
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                let (test, answer) = self.path([then_region, else_region], want)?;
                Some(
                    self.margin(condition, test, left_to_check)?
                        .max(self.margin(answer, want, left_to_check)?),
                )
            }
            _ => None,
        }
    }

    // A narrowed column must not wrap back across the lower bound.
    fn column(&self, v: ValueId) -> bool {
        let col = self.coords[0];
        if v != col
            && !matches!(self.r.definitions.op(v), Some(Op::Convert { value }) if value == col)
        {
            return false;
        }
        let p = self.r.source;
        p.class(self.width)
            .facts()
            .and_then(|b| b.high)
            .is_some_and(|n| {
                [col, v].into_iter().all(|id| {
                    p.class(id)
                        .width()
                        .is_some_and(|bits| bits >= 64 || n <= 1u64 << bits)
                })
            })
    }

    // Row tests stay fixed even for a separate height. Once a column
    // reaches a lower bound, it stays above it until the row ends.
    fn less(&self, sum: ValueId, bound: ValueId, want: bool) -> Option<u64> {
        if sum == self.coords[1] || (!want && self.column(sum)) {
            return Some(0);
        }
        let Op::Binary {
            op: Binary::Add,
            left,
            right,
        } = self.r.definitions.op(sum)?
        else {
            return None;
        };
        let offset = self.r.constant(right)?;
        if left == self.coords[1] {
            return Some(0);
        }
        // Even the last column plus the offset must fit without wrapping.
        let p = self.r.source;
        let high = p.class(self.width).facts()?.high?;
        let last = high.checked_sub(1)?;
        let bits = p.class(sum).width()?;
        let fits = |n: u64, width: u16| width >= 64 || n < (1u64 << width);
        (want && self.column(left) && bound == self.width && fits(last.checked_add(offset)?, bits))
            .then_some(offset)
    }

    fn path(&self, arms: [RegionId; 2], want: bool) -> Option<(bool, ValueId)> {
        let [a] = *self.r.source.yielded(arms[0])? else {
            return None;
        };
        let [b] = *self.r.source.yielded(arms[1])? else {
            return None;
        };
        let impossible = |v| self.r.constant(v).is_some_and(|n| (n != 0) != want);
        if impossible(a) {
            Some((false, b))
        } else if impossible(b) {
            Some((true, a))
        } else {
            None
        }
    }
}

impl Run {
    // The prefix runs only once. The selected arm and suffix run for
    // every element, so neither may capture a value computed for the first.
    fn supported(&mut self, read: &ReadInvariant<'_, '_>) -> bool {
        let p = read.reading.source;
        let prefix = p.region(self.body).ops.range().start..self.gate;
        if !prefix
            .clone()
            .any(|at| p.values(p.results[at]) == [self.next])
            || !prefix.into_iter().all(|at| skippable(p, &p.ops[at]))
        {
            return false;
        }
        let mut available = HashSet::from_iter([self.index, self.next]);
        let Some(outputs) = p.yielded(self.inside) else {
            return false;
        };
        if !self.repeated(read, &mut available, p.region(self.inside).ops.range())
            || outputs
                .iter()
                .any(|v| read.locals.contains(v) && !available.contains(v))
        {
            return false;
        }
        available.extend(p.values(p.results[self.gate]).iter().copied());
        self.repeated(
            read,
            &mut available,
            self.gate + 1..p.region(self.body).ops.range().end,
        )
    }

    fn repeated(
        &mut self,
        read: &ReadInvariant<'_, '_>,
        available: &mut HashSet<ValueId>,
        steps: std::ops::Range<usize>,
    ) -> bool {
        let p = read.reading.source;
        for at in steps {
            let op = &p.ops[at];
            if !pure(op) && !matches!(op, Op::Load { .. } | Op::Store { .. } | Op::Float { .. }) {
                return false;
            }
            for v in p.operands(op) {
                if read.locals.contains(&v) && !available.contains(&v) {
                    if self.converted.is_some_and(|old| old != v)
                        || !matches!(read.reading.definitions.op(v),Some(Op::Convert{value}) if value==self.index)
                    {
                        return false;
                    }
                    self.converted = Some(v);
                }
            }
            available.extend(p.values(p.results[at]).iter().copied());
        }
        true
    }
}

fn skippable(p: &super::Program, op: &Op) -> bool {
    match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => [then_region, else_region]
            .into_iter()
            .all(|arm| p.yielded(arm).is_some() && p.ops(arm).iter().all(|op| skippable(p, op))),
        Op::Load { .. } => true,
        _ => pure(op),
    }
}

const fn pure(op: &Op) -> bool {
    matches!(
        op,
        Op::Constant { .. }
            | Op::Compare { .. }
            | Op::Binary { .. }
            | Op::Convert { .. }
            | Op::Shift { .. }
    )
}

struct CopyArm;
impl Pass for CopyArm {
    fn op(&mut self, _: &Rebuild<'_>, _: &mut Builder, _: Op, _: &[ValueId]) -> bool {
        false
    }
}

impl Run {
    pub(super) fn apply(
        self,
        round: Round,
        r: &Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> bool {
        let Op::If {
            condition,
            then_region,
            else_region,
        } = op
        else {
            return false;
        };
        if else_region != self.inside {
            return false;
        }
        let chosen = b.if_(
            r.value(condition),
            &r.classes(results),
            |b| r.region(b, then_region, &[], &mut CopyArm),
            |b| self.repeat(round, r, b, results),
        );
        r.stand(results, &chosen);
        true
    }

    fn repeat(self, round: Round, r: &Rebuild<'_>, b: &mut Builder, results: &[ValueId]) {
        let [column, row] = round.state;
        let index = r.value(self.index);
        let next = r.value(self.next);
        let class = b.class(index);
        let one = b.constant(class, 1);
        let margin = b.constant(class, self.margin);
        let last = b.binary_at(class, Binary::Sub, round.divisor, margin);
        let room = b.binary_at(class, Binary::Sub, last, column);
        let remaining = b.binary_at(class, Binary::Sub, r.value(self.end), index);
        let short = b.compare(Relation::Less, room, remaining);
        // Select expansion has already run on targets without that instruction.
        let count = b.if_(
            short,
            &[class],
            |b| b.yield_(&[room]),
            |b| b.yield_(&[remaining]),
        )[0];
        let end = b.binary_at(class, Binary::Add, index, count);
        let x = b.binary_at(class, Binary::Add, column, count);
        let saved = self.converted.map(|id| (id, r.value(id)));
        b.loop_(&[index], &[], |b, args| {
            let step = b.binary_at(r.source().class(self.next), Binary::Add, args[0], one);
            r.stands_for(self.index, args[0]);
            r.stands_for(self.next, step);
            if let Some((id, _)) = saved {
                r.stands_for(id, b.convert(r.source().class(id), args[0]));
            }
            self.write(r, b, results);
            let done = b.compare(Relation::Equal, step, end);
            b.if_(done, &[], |b| b.break_(&[]), |b| b.continue_(&[step]));
        });
        if let Some((id, old)) = saved {
            r.stands_for(id, old);
        }
        r.stands_for(self.index, index);
        r.stands_for(self.next, next);
        b.continue_(&[end, x, row]);
    }

    fn write(self, r: &Rebuild<'_>, b: &mut Builder, results: &[ValueId]) {
        let p = r.source();
        for (op, outputs) in p.walk(self.inside) {
            r.plain(b, *op, outputs);
        }
        let values = p.yielded(self.inside).unwrap();
        let old: Vec<_> = results.iter().map(|&v| r.standing(v)).collect();
        for (&to, &from) in results.iter().zip(values) {
            r.stands_for(to, r.value(from));
        }
        for at in self.gate + 1..p.region(self.body).ops.range().end {
            r.plain(b, p.ops[at], p.values(p.results[at]));
        }
        for (&v, old) in results.iter().zip(old) {
            r.restand(v, old);
        }
    }
}
