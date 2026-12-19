//! Carry quotient and remainder of an exact unit-step counter.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

mod runs;

use super::Reading;
use crate::ir::rewrite::{self, Pass, Rebuild};
use crate::ir::steady::{continues, started};
use crate::ir::{
    Binary, Builder, Class, Exit, Op, Program, Range, RegionId, Relation, Terminator, ValueId,
};

pub(super) fn carry(source: &Program) -> Option<Program> {
    let carried = rewrite::rebuild(source, &mut plan(source)?);
    Some(crate::ir::prune::prune(&carried))
}

pub(in crate::ir) fn plan(source: &Program) -> Option<impl Pass> {
    if !source.ops.iter().any(divides) {
        return None;
    }
    let definitions = source.definitions();
    let uses = source.use_counts();
    let plans: HashMap<_, _> = source
        .ops
        .iter()
        .filter_map(|op| {
            let Op::Loop { initial, body } = *op else {
                return None;
            };
            let reading = Reading {
                source,
                definitions: &definitions,
                uses: &uses,
                body,
                initial: source.values(initial),
                rounds: continues(source, body),
            };
            find(&reading).map(|plan| (body, plan))
        })
        .collect();
    if plans.is_empty() {
        return None;
    }
    let also = plans
        .values()
        .flat_map(|plan| {
            let inner = plan.inner.iter().flat_map(|inner| inner.also.iter());
            plan.also.iter().chain(inner).copied()
        })
        .collect();
    Some(Carry {
        plans,
        also,
        active: None,
    })
}

struct Plan {
    run: Option<runs::Run>,
    start: Option<usize>,
    outputs: [ValueId; 2],
    /// Further remainders (0) and quotients (1) of the counter by the
    /// divisor, anywhere in the round outside nested loops.
    also: Vec<(ValueId, usize)>,
    divisor: Invariant,
    /// The carried quotient divided in turn, whose remainder (2) and
    /// quotient (3) step only where the first remainder starts again.
    inner: Option<Inner>,
    class: Class,
}

struct Inner {
    divisor: Invariant,
    also: Vec<(ValueId, usize)>,
}

fn find(reading: &Reading<'_>) -> Option<Plan> {
    if reading.rounds.len() != 1 {
        return None;
    }
    let source = reading.source;
    let region = backedge(source, reading.body)?;
    if !divides_outside_loops(source, region) {
        return None;
    }
    let params = source.values(source.region(reading.body).params);
    let locals: HashSet<_> = source
        .walk_within(reading.body)
        .flat_map(|(_, results)| results.iter().copied())
        .chain(params.iter().copied())
        .collect();
    let invariant = ReadInvariant {
        reading,
        locals: &locals,
    };
    for (at, &counter) in params.iter().enumerate() {
        if reading.is_exact(at)
            && reading.stepped(at, Binary::Add) == Some(1)
            && let Some(mut plan) = candidate(&invariant, region, counter)
        {
            if !reading.is_zero(reading.initial[at]) {
                if !plan.can_seed(source) {
                    continue;
                }
                plan.start = Some(at);
            }
            if plan.also.is_empty() {
                plan.run = runs::find(&invariant, &plan, region, counter);
            }
            if plan.start.is_none() && plan.run.is_none() {
                plan.inner = inner(&invariant, region, &plan);
            }
            return Some(plan);
        }
    }
    None
}

/// Whether the round, in any branch but not in a loop within it, takes
/// a quotient.
fn divides_outside_loops(source: &Program, region: RegionId) -> bool {
    source.walk(region).any(|(op, _)| match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => {
            divides_outside_loops(source, then_region) || divides_outside_loops(source, else_region)
        }
        _ => divides(op),
    })
}

const fn divides(op: &Op) -> bool {
    matches!(
        op,
        Op::Binary {
            op: Binary::Div,
            ..
        }
    )
}

pub(super) fn backedge(source: &Program, body: RegionId) -> Option<RegionId> {
    if source
        .region(body)
        .terminator
        .is_some_and(|end| end.exit == Exit::Continue)
    {
        return Some(body);
    }
    source.walk(body).find_map(|(op, _)| match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => backedge(source, then_region).or_else(|| backedge(source, else_region)),
        _ => None,
    })
}

fn candidate(read: &ReadInvariant<'_, '_>, region: RegionId, counter: ValueId) -> Option<Plan> {
    let source = read.reading.source;
    let class = source.class(counter).down_to_zero();
    let mut coordinates = HashMap::<ValueId, [Option<ValueId>; 2]>::default();
    for (&op, values) in source.walk(region) {
        if let Some((outputs, divisor)) = guarded(read, op, values, counter) {
            return Some(Plan {
                run: None,
                start: None,
                outputs,
                also: Vec::new(),
                divisor,
                inner: None,
                class,
            });
        }
        let [value] = *values else { continue };
        let Some(Part { divisor, quotient }) = part(read.reading, value, counter) else {
            continue;
        };
        let pair = coordinates.entry(divisor).or_default();
        pair[usize::from(quotient)] = Some(value);
        if let [Some(remainder), Some(quotient)] = *pair
            && let Some(divisor) = read.value(divisor, 6)
        {
            return Some(Plan {
                run: None,
                start: None,
                outputs: [remainder, quotient],
                also: Vec::new(),
                divisor,
                inner: None,
                class,
            });
        }
    }
    scattered(read, region, counter, class)
}

/// A remainder or quotient by a divisor not known before the program runs,
/// which the round always takes, carried with every other remainder and
/// quotient by the same divisor, however deep in a branch. One division a
/// round pays for carrying both.
fn scattered(
    read: &ReadInvariant<'_, '_>,
    region: RegionId,
    counter: ValueId,
    class: Class,
) -> Option<Plan> {
    let source = read.reading.source;
    let always: Vec<_> = source
        .walk(region)
        .filter_map(|(_, values)| match *values {
            [value] => Some((value, part(read.reading, value, counter)?)),
            _ => None,
        })
        .collect();
    let mut parts = Vec::new();
    outside_loops(read.reading, region, counter, &mut parts);
    always.iter().find_map(|(_, Part { divisor, .. })| {
        // A constant divisor is a shift or a product already.
        let invariant = read
            .value(*divisor, 6)
            .filter(|invariant| !matches!(invariant, Invariant::Constant(..)))?;
        let also = parts
            .iter()
            .filter(|(_, part)| part.divisor == *divisor)
            .map(|(value, part)| (*value, usize::from(part.quotient)))
            .collect();
        Some(Plan {
            run: None,
            start: None,
            outputs: [counter; 2],
            also,
            divisor: invariant,
            inner: None,
            class,
        })
    })
}

/// The remainders and quotients of the carried quotient by one divisor
/// not known before the program runs, read through conversions that only
/// say it fits.
fn inner(read: &ReadInvariant<'_, '_>, region: RegionId, plan: &Plan) -> Option<Inner> {
    let r = read.reading;
    let quotients: HashSet<ValueId> = plan
        .also
        .iter()
        .filter(|(_, at)| *at == 1)
        .map(|(value, _)| *value)
        .chain((plan.outputs[0] != plan.outputs[1]).then_some(plan.outputs[1]))
        .collect();
    if quotients.is_empty() {
        return None;
    }
    let mut readings: Vec<ValueId> = quotients.iter().copied().collect();
    for (&op, values) in r.source.walk_within(region) {
        if let (Op::Convert { value }, [converted]) = (op, values)
            && quotients.contains(&value)
        {
            readings.push(*converted);
        }
    }
    let mut parts = Vec::new();
    for &quotient in &readings {
        outside_loops(r, region, quotient, &mut parts);
    }
    let (_, first) = parts.first()?;
    let divisor = read
        .value(first.divisor, 6)
        .filter(|invariant| !matches!(invariant, Invariant::Constant(..)))?;
    let also = parts
        .iter()
        .filter(|(_, part)| part.divisor == first.divisor)
        .map(|(value, part)| (*value, 2 + usize::from(part.quotient)))
        .collect();
    Some(Inner { divisor, also })
}

/// Each remainder and quotient of `counter` in `region` and the branches
/// within it, but not in a loop within it, whose rounds the carried
/// state does not follow.
fn outside_loops(
    r: &Reading<'_>,
    region: RegionId,
    counter: ValueId,
    parts: &mut Vec<(ValueId, Part)>,
) {
    for (&op, values) in r.source.walk(region) {
        if let Op::If {
            then_region,
            else_region,
            ..
        } = op
        {
            outside_loops(r, then_region, counter, parts);
            outside_loops(r, else_region, counter, parts);
        }
        if let [value] = *values
            && let Some(part) = part(r, value, counter)
        {
            parts.push((value, part));
        }
    }
}

fn guarded(
    read: &ReadInvariant<'_, '_>,
    op: Op,
    values: &[ValueId],
    counter: ValueId,
) -> Option<([ValueId; 2], Invariant)> {
    let Op::If {
        condition,
        then_region,
        else_region,
    } = op
    else {
        return None;
    };
    let Guarded { outputs, divisor } =
        arms(read.reading, [then_region, else_region], values, counter)?;
    let condition = read.value(condition, 6)?;
    let divisor = read.value(divisor, 6)?;
    Some((
        outputs,
        Invariant::Branch {
            class: Class::Word,
            condition: Box::new(condition),
            sides: Box::new([divisor, Invariant::Constant(Class::Word, 0)]),
        },
    ))
}

struct Guarded {
    outputs: [ValueId; 2],
    divisor: ValueId,
}

fn arms(
    r: &Reading<'_>,
    [then_region, else_region]: [RegionId; 2],
    values: &[ValueId],
    counter: ValueId,
) -> Option<Guarded> {
    let [first, second] = *values else {
        return None;
    };
    let [a, b] = *r.source.yielded(then_region)? else {
        return None;
    };
    let [other_a, other_b] = *r.source.yielded(else_region)? else {
        return None;
    };
    let first_part = part(r, a, counter)?;
    let second_part = part(r, b, counter)?;
    if first_part.divisor != second_part.divisor
        || first_part.quotient == second_part.quotient
        || !safe_arm(r.source, then_region)
        || !safe_arm(r.source, else_region)
    {
        return None;
    }
    let (outputs, fallback) = if first_part.quotient {
        ([second, first], [other_b, other_a])
    } else {
        ([first, second], [other_a, other_b])
    };
    (fallback[0] == counter && r.is_zero(fallback[1])).then_some(Guarded {
        outputs,
        divisor: first_part.divisor,
    })
}

fn safe_arm(source: &Program, region: RegionId) -> bool {
    source.walk(region).all(|(op, results)| match *op {
        Op::Constant { .. } => true,
        Op::Convert { .. } => full(source.class(results[0])),
        Op::Binary {
            op: Binary::Div | Binary::Mod | Binary::Mul | Binary::Sub,
            ..
        } => source.class(results[0]).fits(Class::Word, source.word()),
        _ => false,
    })
}

struct Part {
    divisor: ValueId,
    quotient: bool,
}

fn part(read: &Reading<'_>, value: ValueId, counter: ValueId) -> Option<Part> {
    let source = read.source;
    if !source.class(value).fits(Class::Word, source.word()) {
        return None;
    }
    let Op::Binary { op, left, right } = read.definitions.op(value)? else {
        return None;
    };
    if left != counter {
        return None;
    }
    match op {
        Binary::Div | Binary::Mod if source.class(right).fits(Class::Word, source.word()) => {
            Some(Part {
                divisor: right,
                quotient: op == Binary::Div,
            })
        }
        Binary::Sub => remainder_of(read, right, counter),
        _ => None,
    }
}

fn remainder_of(read: &Reading<'_>, product: ValueId, counter: ValueId) -> Option<Part> {
    let Op::Binary {
        op: Binary::Mul,
        left: quotient,
        right: divisor,
    } = read.definitions.op(product)?
    else {
        return None;
    };
    let Op::Binary {
        op: Binary::Div,
        left,
        right,
    } = read.definitions.op(quotient)?
    else {
        return None;
    };
    let source = read.source;
    let word = source.word();
    let index = source.class(counter);
    (left == counter
        && right == divisor
        && source.class(divisor).fits(Class::Word, word)
        && [quotient, product]
            .into_iter()
            .all(|v| index.fits(source.class(v), word)))
    .then_some(Part {
        divisor,
        quotient: false,
    })
}

fn full(class: Class) -> bool {
    class == Class::Word
        || class
            .width()
            .is_some_and(|bits| class == Class::fixed(bits))
}

enum Invariant {
    Outside(ValueId),
    Constant(Class, u64),
    /// A sum or product of invariants, which cannot trap and is worked
    /// out once before the loop.
    Binary(Class, Binary, Box<[Self; 2]>),
    Convert(Class, Box<Self>),
    Compare(Relation, Box<[Self; 2]>),
    Branch {
        class: Class,
        condition: Box<Self>,
        sides: Box<[Self; 2]>,
    },
}

struct ReadInvariant<'a, 'b> {
    reading: &'a Reading<'b>,
    locals: &'a HashSet<ValueId>,
}

impl ReadInvariant<'_, '_> {
    fn value(&self, value: ValueId, depth: u8) -> Option<Invariant> {
        if !self.locals.contains(&value) {
            return Some(Invariant::Outside(value));
        }
        let depth = depth.checked_sub(1)?;
        let class = self.reading.source.class(value);
        let read = |v| self.value(v, depth);
        match self.reading.definitions.op(value)? {
            Op::Constant { value } => Some(Invariant::Constant(class, value)),
            Op::Convert { value } if full(class) => {
                Some(Invariant::Convert(class, Box::new(read(value)?)))
            }
            Op::Binary {
                op: op @ (Binary::Add | Binary::Mul),
                left,
                right,
            } if class.fits(Class::Word, self.reading.source.word()) => Some(Invariant::Binary(
                class,
                op,
                Box::new([read(left)?, read(right)?]),
            )),
            Op::Compare {
                relation: relation @ (Relation::Equal | Relation::Less),
                left,
                right,
            } => Some(Invariant::Compare(
                relation,
                Box::new([read(left)?, read(right)?]),
            )),
            Op::If {
                condition,
                then_region,
                else_region,
            } => self.branch(class, condition, [then_region, else_region], depth),
            _ => None,
        }
    }

    fn branch(
        &self,
        class: Class,
        condition: ValueId,
        arms: [RegionId; 2],
        depth: u8,
    ) -> Option<Invariant> {
        let [then] = *self.reading.source.yielded(arms[0])? else {
            return None;
        };
        let [otherwise] = *self.reading.source.yielded(arms[1])? else {
            return None;
        };
        let read = |v| self.value(v, depth);
        Some(Invariant::Branch {
            class,
            condition: Box::new(read(condition)?),
            sides: Box::new([read(then)?, read(otherwise)?]),
        })
    }
}

impl Invariant {
    fn emit(&self, rebuild: &Rebuild<'_>, b: &mut Builder) -> ValueId {
        match self {
            Self::Outside(value) => rebuild.value(*value),
            Self::Constant(class, value) => b.constant(*class, *value),
            Self::Convert(class, value) => {
                let value = value.emit(rebuild, b);
                b.convert(*class, value)
            }
            Self::Binary(class, op, operands) => {
                let left = operands[0].emit(rebuild, b);
                let right = operands[1].emit(rebuild, b);
                b.binary_at(*class, *op, left, right)
            }
            Self::Compare(relation, operands) => {
                let left = operands[0].emit(rebuild, b);
                let right = operands[1].emit(rebuild, b);
                b.compare(*relation, left, right)
            }
            Self::Branch {
                class,
                condition,
                sides,
            } => {
                let condition = condition.emit(rebuild, b);
                b.if_(
                    condition,
                    &[*class],
                    |b| {
                        let value = sides[0].emit(rebuild, b);
                        b.yield_(&[value]);
                    },
                    |b| {
                        let value = sides[1].emit(rebuild, b);
                        b.yield_(&[value]);
                    },
                )[0]
            }
        }
    }
}

struct Carry {
    plans: HashMap<RegionId, Plan>,
    /// Which state each further remainder and quotient reads.
    also: HashMap<ValueId, usize>,
    active: Option<Round>,
}

#[derive(Clone, Copy)]
struct Round {
    run: Option<runs::Run>,
    outputs: [ValueId; 2],
    state: [ValueId; 2],
    divisor: ValueId,
    /// The inner remainder and quotient, and their divisor.
    inner: Option<([ValueId; 2], ValueId)>,
}

impl Pass for Carry {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::Loop { initial, body } = op {
            return self.loop_(rebuild, b, initial, body, results);
        }
        let Some(round) = self.active else {
            return false;
        };
        if let Some(run) = round.run
            && run.apply(round, rebuild, b, op, results)
        {
            return true;
        }
        let slot = |value: &ValueId| {
            self.also
                .get(value)
                .copied()
                .or_else(|| round.outputs.iter().rposition(|output| output == value))
        };
        if !results.iter().any(|v| slot(v).is_some()) {
            return false;
        }
        for value in results {
            let Some(at) = slot(value) else {
                continue;
            };
            let value = *value;
            let class = rebuild.source().class(value);
            let state = match (at, round.inner) {
                (0 | 1, _) => round.state[at],
                (_, Some((inner, _))) => inner[at - 2],
                (_, None) => unreachable!("an inner part without inner state"),
            };
            let state = if b.class(state) == class {
                state
            } else {
                b.convert(class, state)
            };
            rebuild.stands_for(value, state);
        }
        true
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        let Some(round) = self.active.filter(|_| terminator.exit == Exit::Continue) else {
            return false;
        };
        let mut values = rebuild.args(terminator.values);
        values.extend(round.advance(b));
        b.continue_(&values);
        true
    }
}

impl Carry {
    fn loop_(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: Range,
        body: RegionId,
        results: &[ValueId],
    ) -> bool {
        let previous = self.active.take();
        let Some(plan) = self.plans.remove(&body) else {
            rebuild.copy(b, Op::Loop { initial, body }, results, self);
            self.active = previous;
            return true;
        };
        let divisor = plan.divisor.emit(rebuild, b);
        let inner = plan
            .inner
            .as_ref()
            .map(|inner| inner.divisor.emit(rebuild, b));
        let mut start = started(rebuild, b, initial, body);
        let count = start.len();
        let coordinates = plan.coordinates(b, &start, divisor);
        start.extend(coordinates);
        if inner.is_some() {
            start.extend([b.constant(plan.class, 0); 2]);
        }
        let fresh = b.loop_(&start, &rebuild.classes(results), |b, values| {
            self.active = Some(Round {
                run: plan.run,
                outputs: plan.outputs,
                state: [values[count], values[count + 1]],
                divisor,
                inner: inner.map(|inner| ([values[count + 2], values[count + 3]], inner)),
            });
            rebuild.region(b, body, &values[..count], self);
        });
        self.active = previous;
        for (&was, now) in results.iter().zip(fresh) {
            rebuild.stands_for(was, now);
        }
        true
    }
}

impl Plan {
    // Seeding happens even for an empty loop. A divisor guarded only
    // inside the loop may be zero at entry.
    fn can_seed(&self, source: &Program) -> bool {
        matches!(self.divisor, Invariant::Outside(width)
            if matches!(source.class(width), Class::Bounded(bounds) if bounds.low > 0))
    }

    fn coordinates(&self, b: &mut Builder, start: &[ValueId], divisor: ValueId) -> [ValueId; 2] {
        let Some(at) = self.start else {
            return [b.constant(self.class, 0); 2];
        };
        let index = start[at];
        let row = b.binary_at(self.class, Binary::Div, index, divisor);
        let base = b.binary_at(self.class, Binary::Mul, row, divisor);
        let column = b.binary_at(self.class, Binary::Sub, index, base);
        [column, row]
    }
}

impl Round {
    fn advance(self, b: &mut Builder) -> Vec<ValueId> {
        let [remainder, quotient] = self.state;
        let class = b.class(remainder);
        let inner = self.inner;
        let carried = 2 + 2 * usize::from(inner.is_some());
        let (next, reset) = step(b, remainder, self.divisor);
        b.if_(
            reset,
            &vec![class; carried],
            |b| {
                let zero = b.constant(class, 0);
                let one = b.constant(class, 1);
                let next = b.binary_at(class, Binary::Add, quotient, one);
                let mut values = vec![zero, next];
                if let Some(([remainder, quotient], divisor)) = inner {
                    let (next, reset) = step(b, remainder, divisor);
                    values.extend(b.if_(
                        reset,
                        &[class; 2],
                        |b| {
                            let next = b.binary_at(class, Binary::Add, quotient, one);
                            b.yield_(&[zero, next]);
                        },
                        |b| b.yield_(&[next, quotient]),
                    ));
                }
                b.yield_(&values);
            },
            |b| {
                let mut values = vec![next, quotient];
                values.extend(inner.iter().flat_map(|(state, _)| *state));
                b.yield_(&values);
            },
        )
    }
}

/// The remainder one more, and whether it has reached the divisor. A
/// counter that cannot wrap never reaches a zero divisor, so the quotient
/// by zero stays zero.
fn step(b: &mut Builder, remainder: ValueId, divisor: ValueId) -> (ValueId, ValueId) {
    let class = b.class(remainder);
    let one = b.constant(class, 1);
    let next = b.binary_at(class, Binary::Add, remainder, one);
    (next, b.compare(Relation::Equal, next, divisor))
}
