//! A remainder a step or two past one already worked out, stepped from it.
//!
//! A cell that reads its neighbours in a row that wraps asks for
//! `x % width`, `(x + 1) % width` and `(x + 2) % width`: three divisions,
//! where the first says the other two. One past a remainder is one more
//! than it, or zero where that reaches the divisor, so each further
//! remainder is a sum, a test and a choice in place of a division.
//! `Mod(x, 0)` is `x`, and one more than `x` never reaches zero, so a
//! divisor of zero steps as it divides.
//!
//! Only numbers of one word go, only where the dividends are sums and
//! differences that cannot wrap, and only where the earlier remainder is
//! in the same region, so it is worked out wherever the later one is. A
//! constant divisor is left to its multiplication. Enter through
//! [`stepped`].

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, Relation, ValueId};

/// The most steps taken from one remainder to another.
const MOST_STEPS: i64 = 2;

/// `source` with each remainder a few past another of the same divisor in
/// its region stepped from that one, for a target whose word is
/// `word_bits` wide, or `None` where there is none.
#[must_use]
pub(super) fn stepped(source: &Program, word_bits: u16) -> Option<Program> {
    let steps = Found::of(source, word_bits).steps;
    if steps.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(source, &mut Stepped { steps }))
}

/// A remainder to step to: from another, this many times.
#[derive(Clone, Copy)]
struct Step {
    from: ValueId,
    by: i64,
}

struct Found<'a> {
    source: &'a Program,
    word_bits: u16,
    /// What wrote each value, where one instruction answering only it did.
    wrote: Vec<Option<Op>>,
    steps: HashMap<ValueId, Step>,
}

impl<'a> Found<'a> {
    fn of(source: &'a Program, word_bits: u16) -> Self {
        let mut wrote = vec![None; source.values_count()];
        for (op, results) in source.ops.iter().zip(&source.results) {
            if let &[result] = source.values(*results) {
                wrote[result.index()] = Some(*op);
            }
        }
        let mut found = Self {
            source,
            word_bits,
            wrote,
            steps: HashMap::default(),
        };
        for (region, _) in source.regions.iter_enumerated() {
            found.region(region);
        }
        found
    }

    fn region(&mut self, region: super::RegionId) {
        // The remainders so far by what they divide, less a constant, and
        // by what, each with the constant.
        let mut divided: HashMap<(ValueId, ValueId), Vec<(i64, ValueId)>> = HashMap::default();
        for (op, results) in self.source.walk(region) {
            let Op::Binary {
                op: Binary::Mod,
                left,
                right,
            } = *op
            else {
                continue;
            };
            let numbers = [left, right, results[0]];
            if !numbers.into_iter().all(|value| self.is_number(value))
                || matches!(self.wrote[right.index()], Some(Op::Constant { .. }))
            {
                continue;
            }
            let (base, past) = self.past(left);
            let before = divided.entry((base, right)).or_default();
            let nearest = before
                .iter()
                .filter(|&&(at, _)| at < past && past - at <= MOST_STEPS)
                .max_by_key(|&&(at, _)| at);
            if let Some(&(at, from)) = nearest {
                let step = Step {
                    from,
                    by: past - at,
                };
                self.steps.insert(results[0], step);
            }
            before.push((past, results[0]));
        }
    }

    fn is_number(&self, value: ValueId) -> bool {
        match self.source.class(value) {
            Class::Word => true,
            class @ Class::Bounded(_) => class.width().is_some_and(|bits| bits <= self.word_bits),
            _ => false,
        }
    }

    /// What `value` is a constant past, and the constant: through each sum
    /// and difference with a constant that is held where it cannot wrap.
    fn past(&self, mut value: ValueId) -> (ValueId, i64) {
        let mut past = 0i64;
        loop {
            let class = self.source.class(value);
            let Some(Op::Binary { op, left, right }) = self.wrote[value.index()] else {
                return (value, past);
            };
            if !matches!(class, Class::Bounded(_)) || class.wraps() || !self.is_number(value) {
                return (value, past);
            }
            let constant = |value: ValueId| match self.wrote[value.index()] {
                Some(Op::Constant { value }) => i64::try_from(value).ok(),
                _ => None,
            };
            let (rest, by) = match (op, constant(left), constant(right)) {
                (Binary::Add, _, Some(by)) => (left, Some(by)),
                (Binary::Add, Some(by), _) => (right, Some(by)),
                (Binary::Sub, _, Some(by)) => (left, by.checked_neg()),
                _ => return (value, past),
            };
            let Some(next) = by.and_then(|by| past.checked_add(by)) else {
                return (value, past);
            };
            if !self.is_number(rest) {
                return (value, past);
            }
            (value, past) = (rest, next);
        }
    }
}

struct Stepped {
    steps: HashMap<ValueId, Step>,
}

impl Pass for Stepped {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Binary {
            op: Binary::Mod,
            right,
            ..
        } = op
        else {
            return false;
        };
        let Some(&Step { from, by }) = self.steps.get(&results[0]) else {
            return false;
        };
        let divisor = rebuild.value(right);
        let divisor = b.convert(Class::Word, divisor);
        let remainder = rebuild.value(from);
        let mut remainder = b.convert(Class::Word, remainder);
        for _ in 0..by {
            remainder = one_past(b, remainder, divisor);
        }
        let class = rebuild.source().class(results[0]);
        let remainder = b.fit_word(class, remainder);
        rebuild.stands_for(results[0], remainder);
        true
    }
}

/// The word one past the word `remainder` as a remainder by `divisor`.
pub(super) fn step(b: &mut Builder, remainder: ValueId, divisor: ValueId) -> ValueId {
    let divisor = b.convert(Class::Word, divisor);
    one_past(b, remainder, divisor)
}

/// One more than the word `remainder`, or zero where that is `divisor`.
fn one_past(b: &mut Builder, remainder: ValueId, divisor: ValueId) -> ValueId {
    let one = b.constant(Class::Word, 1);
    let next = b.binary_at(Class::Word, Binary::Add, remainder, one);
    let around = b.compare(Relation::Equal, next, divisor);
    b.if_(
        around,
        &[Class::Word],
        |b| {
            let zero = b.constant(Class::Word, 0);
            b.yield_(&[zero]);
        },
        |b| b.yield_(&[next]),
    )[0]
}
