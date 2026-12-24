//! Carry the quotient and remainder of a counter instead of dividing it.
//!
//! A walk over a grid by one index divides it each round to find its row
//! and column:
//!
//! ```text
//! loop(at = 0):                    loop(at = 0, column = 0, row = 0):
//!   at % width, at / width           column, row
//!   continue(at + 1)                 if column + 1 == width
//!                                      then continue(at + 1, 0, row + 1)
//!                                      else continue(at + 1, column + 1, row)
//! ```
//!
//! A counter that cannot wrap never reaches a width of zero, so the column
//! stays the counter and the row stays zero, as dividing by zero gives.
//!
//! The row is itself a counter then, stepped where the column starts again.
//! A walk over a grid of three dimensions divides it in turn, as in
//! `at / width % height`, and carries that remainder and quotient too.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::Reading;
use crate::ir::rewrite::{self, Pass, Rebuild};
use crate::ir::steady::started;
use crate::ir::{
    Binary, Builder, Class, Exit, Op, Program, Range, RegionId, Relation, Terminator, ValueId,
};

pub(super) fn carry(source: &Program) -> Option<Program> {
    let divides = |op: &Op| {
        matches!(
            op,
            Op::Binary {
                op: Binary::Div | Binary::Mod,
                ..
            }
        )
    };
    if !source.ops.iter().any(divides) {
        return None;
    }
    let definitions = source.definitions();
    let uses = source.use_counts();
    let mut pass = Carry::default();
    for op in &source.ops {
        let Op::Loop { initial, body } = *op else {
            continue;
        };
        let reading = Reading {
            source,
            definitions: &definitions,
            uses: &uses,
            body,
            initial: source.values(initial),
            rounds: source.exits(body, Exit::Continue),
        };
        if let Some((plan, parts)) = find(&reading) {
            pass.plans.insert(body, plan);
            pass.parts.extend(parts);
        }
    }
    if pass.plans.is_empty() {
        return None;
    }
    let carried = rewrite::rebuild(source, &mut pass);
    Some(crate::ir::prune::prune(carried))
}

/// What a loop's counter at `at` is divided by, from before the loop.
struct Plan {
    at: usize,
    steps: Steps,
    from_zero: bool,
    divisor: ValueId,
}

/// When a counter steps by one.
#[derive(Clone, Copy)]
enum Steps {
    EveryRound,
    /// In a round where the test holds.
    Under(ValueId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    Remainder,
    Quotient,
}

/// A counter the round always divides, and each remainder and quotient of
/// it by the same divisor, however deep in a branch: the division it always
/// makes pays for carrying both.
fn find(reading: &Reading<'_>) -> Option<(Plan, Vec<(ValueId, Part)>)> {
    if reading.rounds.len() != 1 {
        return None;
    }
    let source = reading.source;
    let region = backedge(source, reading.body)?;
    let params = reading.params();
    let inside: HashSet<_> = source
        .walk_within(reading.body)
        .flat_map(|(_, results)| results)
        .chain(params)
        .collect();
    params.iter().enumerate().find_map(|(at, &counter)| {
        let steps = Steps::of(reading, at)?;
        let from_zero = reading.is_zero(reading.initial[at]);
        let divisor = source.walk(region).find_map(|(_, results)| {
            let (divisor, _) = part(reading, *results.first()?, counter)?;
            // A constant divisor is a shift or a product already. Another
            // start is divided even where the loop makes no round.
            (!inside.contains(&divisor)
                && source.constant_value(divisor).is_none()
                && (from_zero || is_positive(source.class(divisor))))
            .then_some(divisor)
        })?;
        let mut parts = Vec::new();
        outside_loops(source, region, &mut |value| {
            if let Some((by, part)) = part(reading, value, counter)
                && by == divisor
            {
                parts.push((value, part));
            }
        });
        let plan = Plan {
            at,
            steps,
            from_zero,
            divisor,
        };
        Some((plan, parts))
    })
}

impl Steps {
    fn of(reading: &Reading<'_>, at: usize) -> Option<Self> {
        if !reading.is_exact(at) {
            return None;
        }
        match reading.stepped(at, Binary::Add) {
            Some(step) => (step == 1).then_some(Self::EveryRound),
            None => stepped_under(reading, at).map(Self::Under),
        }
    }
}

/// The test under which a round steps parameter `at` by one, where it
/// otherwise hands it on as it is.
fn stepped_under(reading: &Reading<'_>, at: usize) -> Option<ValueId> {
    let source = reading.source;
    let param = reading.params()[at];
    let [round] = reading.rounds.as_slice() else {
        return None;
    };
    let (op, answer) = reading.definitions.result(round[at])?;
    let Op::If {
        condition,
        then_region,
        else_region,
    } = op
    else {
        return None;
    };
    let next = source.yielded(then_region)?[answer];
    let steps = matches!(
        reading.definitions.op(next),
        Some(Op::Binary { op: Binary::Add, left, right })
            if left == param && source.constant_value(right) == Some(1)
    );
    (steps
        && Reading::is_exact_number(source, next)
        && source.yielded(else_region)?[answer] == param)
        .then_some(condition)
}

const fn is_positive(class: Class) -> bool {
    matches!(class, Class::Bounded(bounds) if bounds.low > 0)
}

/// The region a round comes back from.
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

/// Pass `found` the first result of each instruction of `region` and the
/// branches within it, but not of a loop within it, whose rounds the
/// carried state does not follow.
fn outside_loops(source: &Program, region: RegionId, found: &mut dyn FnMut(ValueId)) {
    for (op, results) in source.walk(region) {
        if let Op::If {
            then_region,
            else_region,
            ..
        } = *op
        {
            outside_loops(source, then_region, found);
            outside_loops(source, else_region, found);
        }
        if let Some(&result) = results.first() {
            found(result);
        }
    }
}

/// What `value` divides `counter` by, and which part of that it is. A
/// remainder may be written as what a quotient leaves of the counter.
fn part(read: &Reading<'_>, value: ValueId, counter: ValueId) -> Option<(ValueId, Part)> {
    let source = read.source;
    let fits = |value| source.class(value).fits(Class::Word, source.word());
    let Op::Binary { op, left, right } = read.definitions.op(value)? else {
        return None;
    };
    let is_counter = left == counter
        || matches!(read.definitions.op(left), Some(Op::Convert { value })
            if value == counter
                && source.class(counter).fits(source.class(left), source.word()));
    if !is_counter || !fits(value) || !fits(right) {
        return None;
    }
    match op {
        Binary::Div => Some((right, Part::Quotient)),
        Binary::Mod => Some((right, Part::Remainder)),
        Binary::Sub => {
            let Op::Binary {
                op: Binary::Mul,
                left: quotient,
                right: divisor,
            } = read.definitions.op(right)?
            else {
                return None;
            };
            let holds = |value| {
                source
                    .class(counter)
                    .fits(source.class(value), source.word())
            };
            (holds(quotient)
                && holds(right)
                && part(read, quotient, counter) == Some((divisor, Part::Quotient)))
            .then_some((divisor, Part::Remainder))
        }
        _ => None,
    }
}

#[derive(Default)]
struct Carry {
    plans: HashMap<RegionId, Plan>,
    parts: HashMap<ValueId, Part>,
    active: Option<Round>,
}

/// The state a round carries, as now written.
#[derive(Clone, Copy)]
struct Round {
    remainder: ValueId,
    quotient: ValueId,
    divisor: ValueId,
    /// When its counter steps, by the test as it was.
    steps: Steps,
}

impl Pass for Carry {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::Loop { initial, body } = op {
            return self.loop_(rebuild, b, initial, body, results);
        }
        let part = results.first().and_then(|result| self.parts.get(result));
        let Some((round, part)) = self.active.zip(part) else {
            return false;
        };
        let state = match part {
            Part::Remainder => round.remainder,
            Part::Quotient => round.quotient,
        };
        let class = rebuild.source().class(results[0]);
        rebuild.stands_for(results[0], b.convert(class, state));
        true
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        let Some(round) = self.active.filter(|_| terminator.exit == Exit::Continue) else {
            return false;
        };
        let mut values = rebuild.args(terminator.values);
        values.extend(match round.steps {
            Steps::EveryRound => round.advance(b),
            Steps::Under(when) => {
                let now = [round.remainder, round.quotient];
                b.if_(
                    rebuild.value(when),
                    &now.map(|part| b.class(part)),
                    |b| {
                        let next = round.advance(b);
                        b.yield_(&next);
                    },
                    |b| b.yield_(&now),
                )
            }
        });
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
        let Some(Plan {
            at,
            steps,
            from_zero,
            divisor,
        }) = self.plans.remove(&body)
        else {
            rebuild.copy(b, Op::Loop { initial, body }, results, self);
            self.active = previous;
            return true;
        };
        let divisor = rebuild.value(divisor);
        let mut start = started(rebuild, b, initial, body);
        let count = start.len();
        let from = start[at];
        let class = b.class(from).down_to_zero();
        if from_zero {
            start.extend([b.constant(class, 0); 2]);
        } else {
            start.extend(split(b, class, from, divisor));
        }
        let fresh = b.loop_(&start, &rebuild.classes(results), |b, values| {
            self.active = Some(Round {
                remainder: values[count],
                quotient: values[count + 1],
                divisor,
                steps,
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

/// The remainder and quotient of `from`, which are at most `from`, whose
/// class is `class`. The divisor can be more than that class holds.
fn split(b: &mut Builder, class: Class, from: ValueId, divisor: ValueId) -> [ValueId; 2] {
    let held = if b.class(divisor).fits(class, b.word()) {
        class
    } else {
        Class::Word
    };
    let quotient = b.binary_at(held, Binary::Div, from, divisor);
    let whole = b.binary_at(held, Binary::Mul, quotient, divisor);
    let remainder = b.binary_at(held, Binary::Sub, from, whole);
    [remainder, quotient].map(|part| b.convert(class, part))
}

impl Round {
    fn advance(self, b: &mut Builder) -> Vec<ValueId> {
        let class = b.class(self.remainder);
        let one = b.constant(class, 1);
        let next = b.binary_at(class, Binary::Add, self.remainder, one);
        let ends = b.compare(Relation::Equal, next, self.divisor);
        b.if_(
            ends,
            &[class; 2],
            |b| {
                let zero = b.constant(class, 0);
                let quotient = b.binary_at(class, Binary::Add, self.quotient, one);
                b.yield_(&[zero, quotient]);
            },
            |b| b.yield_(&[next, self.quotient]),
        )
    }
}
