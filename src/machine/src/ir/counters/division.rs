//! Carries the quotient and remainder of a counter through a loop, so that no
//! iteration has to divide.
//!
//! A loop over a grid may use one index and divide it to find the row and
//! column:
//!
//! ```text
//! loop(at = 0):                    loop(at = 0, column = 0, row = 0):
//!   at % width, at / width           column, row
//!   continue(at + 1)                 if column + 1 == width
//!                                      then continue(at + 1, 0, row + 1)
//!                                      else continue(at + 1, column + 1, row)
//! ```
//!
//! A width of zero also works. Since the counter can't wrap, `column + 1` is
//! never zero. The column then equals the counter and the row stays zero, which
//! is what dividing by zero gives.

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

/// A counter to rewrite: the loop parameter at `at`, and a divisor known before
/// the loop.
struct Plan {
    at: usize,
    from_zero: bool,
    divisor: ValueId,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    Remainder,
    Quotient,
}

/// Finds a counter that every iteration divides, and all of its remainders and
/// quotients by the same divisor.
///
/// Some may be inside branches. The one division that always runs already pays
/// for carrying both.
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
        if !reading.is_exact(at) || reading.stepped(at, Binary::Add) != Some(1) {
            return None;
        }
        let from_zero = reading.is_zero(reading.initial[at]);
        let divisor = source.walk(region).find_map(|(_, results)| {
            let (divisor, _) = part(reading, *results.first()?, counter)?;
            // A division by a constant is already a shift or a product. If the
            // counter doesn't start at zero, its start is divided before the
            // loop, even if the loop then ends at once.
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
            from_zero,
            divisor,
        };
        Some((plan, parts))
    })
}

const fn is_positive(class: Class) -> bool {
    matches!(class, Class::Bounded(bounds) if bounds.low > 0)
}

/// Returns the region that ends with the loop's `Continue`.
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

/// Calls `found` with the first result of each instruction in `region` and its
/// branches. Inner loops are left out, because the carried values don't change
/// during them.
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

/// Returns the divisor if `value` is a quotient or remainder of `counter`, and
/// which of the two it is. A remainder can also be written as
/// `counter - quotient * divisor`.
fn part(read: &Reading<'_>, value: ValueId, counter: ValueId) -> Option<(ValueId, Part)> {
    let source = read.source;
    let fits = |value| source.class(value).fits(Class::Word, source.word());
    let Op::Binary { op, left, right } = read.definitions.op(value)? else {
        return None;
    };
    if left != counter || !fits(value) || !fits(right) {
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

/// The values carried by the current iteration, in the new program.
#[derive(Clone, Copy)]
struct Round {
    remainder: ValueId,
    quotient: ValueId,
    divisor: ValueId,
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
        let Some(Plan {
            at,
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
        let mut held = rebuild.held(body);
        held.extend(start[count..].iter().map(|&value| b.class(value)));
        let fresh = b.loop_at(&held, &start, &rebuild.classes(results), |b, values| {
            self.active = Some(Round {
                remainder: values[count],
                quotient: values[count + 1],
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

/// Returns the remainder and quotient of `from`. Both are at most `from`, so
/// they fit in its class, `class`. The divisor may not fit in it.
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
