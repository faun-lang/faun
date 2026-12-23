//! Whether every index a loop reaches is in range, asked once before it.
//!
//! A walk over a row of a table asks of each element whether its index is
//! within the table. The index goes up with the count and the table stays
//! as long, so all of them are where the last is:
//!
//! ```text
//! loop(at = 0, left = n):               if from + (n - 1) < length then
//!   if left == 0 then done                loop(at = 0, left = n):
//!   else                                    if left == 0 then done
//!     if from + at < length then ...        else ...
//!     continue(at + 1, left - 1)            continue(at + 1, left - 1)
//!                                       else
//!                                         the loop as it was
//! ```
//!
//! An index may be any calculation that never goes down as the count goes
//! up: a sum, a product, or a difference stopping at zero from which every
//! round takes the same. It is worked out for the last round in words, so
//! each step must be one whose bounds show it drops nothing, there and in
//! the loop. A loop that would go no rounds is asked of its first.
//!
//! The loop is written twice, so only a small one holding no other is.

use rustc_hash::FxHashMap as HashMap;

use super::definitions::Definitions;
use super::hoist::tests;
use super::model::Exit;
use super::rewrite::{self, Pass, Rebuild};
use super::unroll::MOST_ROUNDS;
use super::{Binary, Builder, Class, Direction, Op, Program, Range, RegionId, Relation, ValueId};

/// The most instructions a loop written twice may hold.
const MOST_COPIED: usize = 100;

/// The most instructions followed from an index back to the count.
const MOST_FOLLOWED: usize = 12;

/// `source` with each small loop whose indexes are in range where its last
/// is written without asking, under one question of all of them.
#[must_use]
pub(super) fn in_range(source: &Program) -> Option<Program> {
    let definitions = source.definitions();
    let plans: HashMap<_, _> = source
        .ops
        .iter()
        .filter_map(|op| {
            let Op::Loop { initial, body } = *op else {
                return None;
            };
            let plan = Walked::of(source, &definitions, initial, body)?.plan()?;
            Some((body, plan))
        })
        .collect();
    if plans.is_empty() {
        return None;
    }
    let mut pass = InRange {
        plans,
        answers: HashMap::default(),
    };
    Some(rewrite::rebuild(source, &mut pass))
}

/// A value read before the loop that is what one read within it is.
enum Before {
    Value(ValueId),
    Number(u64),
    /// Another, converted as the loop converts it.
    Converted(Box<Self>, Class),
}

/// How many rounds the loop goes at most.
enum Rounds {
    /// What starts a count of those left.
    Left(ValueId),
    /// As many as take the count that starts here to a number no less.
    From(ValueId, Before),
}

/// A number that no round makes less than the one before it did.
struct Rising {
    kind: Kind,
    /// The most it is in any round.
    high: u64,
    /// The most it is where the count is as far as the rounds may take it.
    last: u64,
}

enum Kind {
    /// The count that starts here.
    Count(ValueId),
    Steady(Before),
    Of(Binary, Box<[Rising; 2]>),
    Shifted(Direction, Box<Rising>, u16),
}

impl Rising {
    fn counts(&self) -> bool {
        match &self.kind {
            Kind::Count(_) => true,
            Kind::Steady(_) => false,
            Kind::Of(_, parts) => parts.iter().any(Self::counts),
            Kind::Shifted(_, value, _) => value.counts(),
        }
    }
}

/// A comparison answered alike every round where `index` is less than
/// `length` in the last.
struct Check {
    index: Rising,
    length: Before,
    asked: ValueId,
    /// What it then answers.
    answer: u64,
}

struct Plan {
    rounds: Rounds,
    checks: Vec<Check>,
}

/// One loop being read.
struct Walked<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
    body: RegionId,
    initial: &'a [ValueId],
    rounds: Vec<Vec<ValueId>>,
    /// What each value a round makes is, or the parameter it is.
    made: HashMap<ValueId, Option<usize>>,
}

impl<'a> Walked<'a> {
    fn of(
        source: &'a Program,
        definitions: &'a Definitions<'a>,
        initial: Range,
        body: RegionId,
    ) -> Option<Self> {
        let comes_back = !source.exits(body, Exit::Break).is_empty();
        let small = source.every(body).take(MOST_COPIED + 1).count() <= MOST_COPIED;
        let innermost = !source.every(body).any(|op| matches!(op, Op::Loop { .. }));
        let rounds = source.exits(body, Exit::Continue);
        if !comes_back || !small || !innermost || rounds.is_empty() {
            return None;
        }
        let params = source.values(source.region(body).params);
        let made = source
            .walk_within(body)
            .flat_map(|(_, results)| results.iter().map(|&result| (result, None)))
            .chain(
                params
                    .iter()
                    .enumerate()
                    .map(|(at, &param)| (param, Some(at))),
            )
            .collect();
        Some(Self {
            source,
            definitions,
            body,
            initial: source.values(initial),
            rounds,
            made,
        })
    }

    fn plan(&self) -> Option<Plan> {
        let (rounds, most, work) = self.counted()?;
        // A few known rounds that all run are written out in a line, which
        // a loop around them can then run in vectors.
        if usize::try_from(most).is_ok_and(|most| most < MOST_ROUNDS) && self.runs_on(work) {
            return None;
        }
        let checks: Vec<_> = self
            .source
            .walk_within(work)
            .filter_map(|(op, results)| self.check(most, op, results))
            .collect();
        (!checks.is_empty()).then_some(Plan { rounds, checks })
    }

    /// Whether every round that does `work` goes on to the next, adding to
    /// no buffer, which no vector does.
    fn runs_on(&self, work: RegionId) -> bool {
        let source = self.source;
        if source.every(work).any(grows) {
            return false;
        }
        let end = source.region(work).terminator;
        end.is_some_and(|end| end.exit == Exit::Continue)
            && source.exits(work, Exit::Break).is_empty()
            && source.exits(work, Exit::Return).is_empty()
    }

    /// How many rounds the loop goes, the most that can be, and what it does
    /// in each once it has found that there is one.
    fn counted(&self) -> Option<(Rounds, u64, RegionId)> {
        let (tests, _) = tests(self.source, self.body);
        tests.into_iter().find_map(|test| {
            let Some(Op::Compare {
                relation,
                left,
                right,
            }) = self.definitions.op(test.condition)
            else {
                return None;
            };
            let (rounds, most) = match (relation, test.leaves_first) {
                (Relation::Equal, true) => {
                    self.ends(left, right).or_else(|| self.ends(right, left))
                }
                (Relation::Less, false) => self.ends(left, right),
                _ => None,
            }?;
            Some((rounds, most, test.staying))
        })
    }

    fn ends(&self, count: ValueId, end: ValueId) -> Option<(Rounds, u64)> {
        let at = (*self.made.get(&count)?)?;
        let start = self.initial[at];
        if self.steps(at, Binary::Sub) && self.source.constant_value(end) == Some(0) {
            return Some((Rounds::Left(start), self.high(start)?));
        }
        self.steps(at, Binary::Add).then_some(())?;
        let (end, most) = self.before(end)?;
        Some((Rounds::From(start, end), most))
    }

    /// Whether every round steps the parameter at `at` by one, in a sum or
    /// a difference that cannot wrap.
    fn steps(&self, at: usize, step: Binary) -> bool {
        let param = self.source.values(self.source.region(self.body).params)[at];
        self.rounds.iter().all(|round| {
            // A count of those left has been found not to be zero.
            let exact = step == Binary::Sub || self.exact(round[at]);
            exact
                && matches!(
                    self.definitions.op(round[at]),
                    Some(Op::Binary { op, left, right })
                        if op == step
                            && left == param
                            && self.source.constant_value(right) == Some(1)
                )
        })
    }

    fn check(&self, rounds: u64, op: &Op, results: &[ValueId]) -> Option<Check> {
        let &[asked] = results else {
            return None;
        };
        let (index, length, answer) = match *op {
            Op::Compare {
                relation: Relation::Less,
                left,
                right,
            } => (left, right, 1),
            Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            } if self.source.constant_value(right) == Some(0) => {
                let Some(Op::Binary {
                    op: Binary::Monus,
                    left: length,
                    right: index,
                }) = self.definitions.op(left)
                else {
                    return None;
                };
                (index, length, 0)
            }
            _ => return None,
        };
        let index = self.rising(index, rounds, MOST_FOLLOWED)?;
        let (length, _) = self.before(length)?;
        index.counts().then_some(Check {
            index,
            length,
            asked,
            answer,
        })
    }

    /// `value` as a number that never goes down, where every step to it is
    /// exact.
    fn rising(&self, value: ValueId, rounds: u64, follow: usize) -> Option<Rising> {
        if let Some((before, high)) = self.before(value) {
            return Some(Rising {
                kind: Kind::Steady(before),
                high,
                last: high,
            });
        }
        let follow = follow.checked_sub(1)?;
        if let Some(&Some(at)) = self.made.get(&value) {
            let start = self.initial[at];
            let last = self.high(start)?.checked_add(rounds.saturating_sub(1))?;
            return self.steps(at, Binary::Add).then_some(Rising {
                kind: Kind::Count(start),
                high: self.high(value)?.min(last),
                last,
            });
        }
        let op = self.definitions.op(value)?;
        let rising = match op {
            Op::Convert { value, .. } => self.rising(value, rounds, follow)?,
            Op::Shift {
                direction,
                value,
                by,
            } => shifted(direction, self.rising(value, rounds, follow)?, by)?,
            Op::Binary { op, left, right } => {
                let left = self.rising(left, rounds, follow)?;
                combined(op, left, self.rising(right, rounds, follow)?)?
            }
            _ => return None,
        };
        // A conversion keeps what its class holds, whatever that drops.
        let calculated = matches!(op, Op::Binary { .. }) && self.exact(value);
        let exact = calculated || self.holds(self.source.class(value), rising.high);
        (exact && self.holds(Class::Word, rising.last)).then_some(rising)
    }

    /// Whether the bounds of `value` say that calculating it drops nothing.
    fn exact(&self, value: ValueId) -> bool {
        let class = self.source.class(value);
        matches!(class, Class::Bounded(_)) && !class.wraps()
    }

    /// What `value` is before the loop, where no round changes it and a
    /// word holds it, and the most it can be.
    fn before(&self, value: ValueId) -> Option<(Before, u64)> {
        if let Some(number) = self.source.constant_value(value) {
            return Some((Before::Number(number), number));
        }
        match self.made.get(&value) {
            None => Some((Before::Value(value), self.high(value)?)),
            Some(&Some(at)) => {
                self.rounds
                    .iter()
                    .all(|round| round[at] == value)
                    .then_some(())?;
                // What starts the loop fits the class the loop holds it at.
                let start = self.initial[at];
                let highs = [start, value].map(|value| self.high(value));
                let high = highs.into_iter().flatten().min()?;
                Some((Before::Value(start), high))
            }
            Some(None) => {
                let Some(Op::Convert { value: from, .. }) = self.definitions.op(value) else {
                    return None;
                };
                let (before, high) = self.before(from)?;
                let class = self.source.class(value);
                if self.holds(class, high) {
                    return Some((before, high));
                }
                Some((
                    Before::Converted(Box::new(before), class),
                    self.high(value)?,
                ))
            }
        }
    }

    /// The most `value` can be, where a word holds it.
    fn high(&self, value: ValueId) -> Option<u64> {
        if let Some(number) = self.source.constant_value(value) {
            return Some(number);
        }
        let class = self.source.class(value);
        let most = match class {
            Class::Word => self.most_of_a_word(),
            Class::Bounded(facts) => facts.high.filter(|&high| high <= self.most_of_a_word())?,
            _ => return None,
        };
        // What a conversion keeps is no more than what it reads.
        let read = match self.definitions.op(value) {
            Some(Op::Convert { value, .. }) => self.source.class(value).facts(),
            _ => None,
        };
        Some(most.min(read.and_then(|facts| facts.high).unwrap_or(u64::MAX)))
    }

    /// Whether a value of `class` can be any number up to `high`.
    fn holds(&self, class: Class, high: u64) -> bool {
        match class {
            Class::Natural => true,
            Class::Word => high <= self.most_of_a_word(),
            Class::Bounded(_) => class
                .width()
                .is_none_or(|bits| bits >= 64 || high >> bits == 0),
            _ => false,
        }
    }

    fn most_of_a_word(&self) -> u64 {
        u64::MAX >> (64 - u32::from(self.source.word().bits().min(64)))
    }
}

fn shifted(direction: Direction, value: Rising, by: u16) -> Option<Rising> {
    let moved = |most: u64| match direction {
        Direction::Up => most.checked_mul(1u64.checked_shl(by.into())?),
        Direction::Down => most.checked_shr(by.into()),
    };
    Some(Rising {
        high: moved(value.high)?,
        last: moved(value.last)?,
        kind: Kind::Shifted(direction, Box::new(value), by),
    })
}

/// `op` of two numbers that never go down, where it does not either.
fn combined(op: Binary, left: Rising, right: Rising) -> Option<Rising> {
    let most = |left: u64, right: u64| match op {
        Binary::Add => left.checked_add(right),
        Binary::Mul => left.checked_mul(right),
        Binary::Monus => Some(left),
        _ => None,
    };
    if op == Binary::Monus && right.counts() {
        return None;
    }
    Some(Rising {
        high: most(left.high, right.high)?,
        last: most(left.last, right.last)?,
        kind: Kind::Of(op, Box::new([left, right])),
    })
}

struct InRange {
    plans: HashMap<RegionId, Plan>,
    /// What each comparison of the loop being written answers.
    answers: HashMap<ValueId, u64>,
}

impl Pass for InRange {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let &[result] = results
            && let Some(&answer) = self.answers.get(&result)
        {
            let class = rebuild.source().class(result);
            rebuild.stands_for(result, b.constant(class, answer));
            return true;
        }
        let Op::Loop { body, .. } = op else {
            return false;
        };
        let Some(plan) = self.plans.remove(&body) else {
            return false;
        };
        let within = plan.within(rebuild, b);
        let answered = {
            let pass = std::cell::RefCell::new(&mut *self);
            let written = |b: &mut Builder| {
                rebuild.copy(b, op, results, *pass.borrow_mut());
                let answers: Vec<_> = results.iter().map(|&old| rebuild.value(old)).collect();
                b.yield_(&answers);
            };
            let answers = plan.checks.iter().map(|check| (check.asked, check.answer));
            b.if_(
                within,
                &rebuild.classes(results),
                |b| {
                    pass.borrow_mut().answers = answers.collect();
                    written(b);
                    pass.borrow_mut().answers.clear();
                },
                written,
            )
        };
        rebuild.stand(results, &answered);
        true
    }
}

impl Plan {
    /// Whether every index is in range in the last round.
    fn within(&self, rebuild: &Rebuild<'_>, b: &mut Builder) -> ValueId {
        let one = b.constant(Class::Word, 1);
        let mut within = None;
        let mut rounds = match &self.rounds {
            Rounds::Left(left) => word(rebuild, b, &Before::Value(*left)),
            Rounds::From(start, end) => {
                let start = word(rebuild, b, &Before::Value(*start));
                let end = word(rebuild, b, end);
                let past = b.compare(Relation::Less, end, start);
                let zero = b.constant(Class::Word, 0);
                within = Some(b.compare(Relation::Equal, past, zero));
                b.binary(Binary::Monus, end, start)
            }
        };
        rounds = b.binary(Binary::Monus, rounds, one);
        for check in &self.checks {
            let index = last(rebuild, b, &check.index, rounds);
            let length = word(rebuild, b, &check.length);
            let holds = b.compare(Relation::Less, index, length);
            within = Some(within.map_or(holds, |others| b.binary(Binary::And, others, holds)));
        }
        within.expect("a plan checks something")
    }
}

/// `rising` once its count has been stepped `rounds` times.
fn last(rebuild: &Rebuild<'_>, b: &mut Builder, rising: &Rising, rounds: ValueId) -> ValueId {
    match &rising.kind {
        Kind::Count(start) => {
            let start = word(rebuild, b, &Before::Value(*start));
            b.binary(Binary::Add, start, rounds)
        }
        Kind::Steady(before) => word(rebuild, b, before),
        Kind::Of(op, parts) => {
            let [left, right] = [&parts[0], &parts[1]].map(|part| last(rebuild, b, part, rounds));
            b.binary(*op, left, right)
        }
        Kind::Shifted(direction, value, by) => {
            let value = last(rebuild, b, value, rounds);
            b.shift(Class::Word, *direction, value, *by)
        }
    }
}

fn word(rebuild: &Rebuild<'_>, b: &mut Builder, before: &Before) -> ValueId {
    let value = written(rebuild, b, before);
    b.convert(Class::Word, value)
}

fn written(rebuild: &Rebuild<'_>, b: &mut Builder, before: &Before) -> ValueId {
    match before {
        Before::Number(number) => b.constant(Class::Word, *number),
        Before::Value(value) => rebuild.value(*value),
        Before::Converted(before, class) => {
            let value = written(rebuild, b, before);
            b.convert(*class, value)
        }
    }
}

/// Whether `op` adds to a buffer.
const fn grows(op: &Op) -> bool {
    matches!(
        op,
        Op::BufferPush { .. }
            | Op::BufferAppend { .. }
            | Op::BufferPrepend { .. }
            | Op::BufferExtend { .. }
            | Op::BufferConcat { .. }
            | Op::BufferReserve { .. }
    )
}
