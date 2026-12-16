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
    Some(Carry {
        plans,
        active: None,
    })
}

struct Plan {
    run: Option<runs::Run>,
    start: Option<usize>,
    outputs: [ValueId; 2],
    divisor: Invariant,
    class: Class,
}

fn find(reading: &Reading<'_>) -> Option<Plan> {
    if reading.rounds.len() != 1 {
        return None;
    }
    let source = reading.source;
    let region = backedge(source, reading.body)?;
    if !source.walk(region).any(|(op, results)| match *op {
        Op::If { then_region, .. } if results.len() == 2 => {
            source.walk(then_region).any(|(op, _)| divides(op))
        }
        _ => divides(op),
    }) {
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
            plan.run = runs::find(&invariant, &plan, region, counter);
            return Some(plan);
        }
    }
    None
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

fn backedge(source: &Program, body: RegionId) -> Option<RegionId> {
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
                divisor,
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
                divisor,
                class,
            });
        }
    }
    None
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
    let [a, b] = *yielded(r.source, then_region)? else {
        return None;
    };
    let [other_a, other_b] = *yielded(r.source, else_region)? else {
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

fn yielded(source: &Program, region: RegionId) -> Option<&[ValueId]> {
    let end = source.region(region).terminator?;
    (end.exit == Exit::Yield).then(|| source.values(end.values))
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
            } => {
                let [then] = *yielded(self.reading.source, then_region)? else {
                    return None;
                };
                let [otherwise] = *yielded(self.reading.source, else_region)? else {
                    return None;
                };
                Some(Invariant::Branch {
                    class,
                    condition: Box::new(read(condition)?),
                    sides: Box::new([read(then)?, read(otherwise)?]),
                })
            }
            _ => None,
        }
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
    active: Option<Round>,
}

#[derive(Clone, Copy)]
struct Round {
    run: Option<runs::Run>,
    outputs: [ValueId; 2],
    state: [ValueId; 2],
    divisor: ValueId,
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
        if !results.iter().any(|v| round.outputs.contains(v)) {
            return false;
        }
        for &value in results {
            let at = usize::from(value == round.outputs[1]);
            let class = rebuild.source().class(value);
            let state = round.state[at];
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
        let mut start = started(rebuild, b, initial, body);
        let count = start.len();
        let coordinates = plan.coordinates(b, &start, divisor);
        start.extend(coordinates);
        let fresh = b.loop_(&start, &rebuild.classes(results), |b, values| {
            self.active = Some(Round {
                run: plan.run,
                outputs: plan.outputs,
                state: [values[count], values[count + 1]],
                divisor,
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
        let one = b.constant(class, 1);
        let next = b.binary_at(class, Binary::Add, remainder, one);
        // The exact counter cannot wrap. A zero divisor therefore never
        // resets the remainder and the quotient stays zero.
        let reset = b.compare(Relation::Equal, next, self.divisor);
        b.if_(
            reset,
            &[class; 2],
            |b| {
                let zero = b.constant(class, 0);
                let next = b.binary_at(class, Binary::Add, quotient, one);
                b.yield_(&[zero, next]);
            },
            |b| b.yield_(&[next, quotient]),
        )
    }
}
