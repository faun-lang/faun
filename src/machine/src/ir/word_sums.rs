//! A sum of two numbers that is only compared, compared without adding.
//!
//! A deadline is a clock's reading and a duration, held at the largest word
//! where the sum is larger. The sum is of naturals, so adding makes an
//! object of one that no word holds, and the largest word is an object
//! too. What the limit has left after one addend orders the other alike:
//!
//! ```text
//! if most < a + b then most    =>    if most - a < b then most
//! if a + b < most then a + b         if b < most - a then a + b
//! ```
//!
//! The difference stops at zero, where the second still holds: a sum is
//! never below a limit that `a` alone reaches. The first and an equality
//! need `a` to be at most the limit.
//!
//! Only a sum that nothing but such comparisons reads is taken apart:
//! anything else needs the sum itself.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, Relation, ValueId};

/// `source` with each such comparison made without its sum, for a target
/// whose word is `word_bits` wide, if it has any.
#[must_use]
pub(super) fn word_sums(source: &Program, word_bits: u16) -> Option<Program> {
    let mut comparisons = found(source, word_bits);
    let uses = source.use_counts();
    let mut compared: HashMap<ValueId, usize> = HashMap::default();
    for comparison in comparisons.values() {
        *compared.entry(comparison.sum).or_default() += 1;
    }
    let apart: HashSet<_> = compared
        .into_iter()
        .filter_map(|(sum, count)| (uses[sum.index()] == count).then_some(sum))
        .collect();
    comparisons.retain(|_, comparison| apart.contains(&comparison.sum));
    (!comparisons.is_empty()).then(|| {
        rewrite::rebuild(
            source,
            &mut WordSums {
                comparisons,
                word_bits,
            },
        )
    })
}

/// A number at most 64 bits wide that a natural was converted from.
#[derive(Clone, Copy)]
struct Number {
    value: ValueId,
    low: u64,
    high: u64,
}

impl Number {
    fn of(
        source: &Program,
        definitions: &Definitions<'_>,
        natural: ValueId,
        word_bits: u16,
    ) -> Option<Self> {
        if source.class(natural) != Class::Natural {
            return None;
        }
        if let Some(number) = definitions.number(natural) {
            return Some(Self {
                value: natural,
                low: number,
                high: number,
            });
        }
        let Some(Op::Convert { value }) = definitions.op(natural) else {
            return None;
        };
        let (low, high) = match source.class(value) {
            Class::Word => (0, u64::MAX >> (64 - word_bits)),
            class => {
                let bounds = class.facts()?;
                (bounds.low, bounds.high?)
            }
        };
        Some(Self { value, low, high })
    }
}

/// How a sum is compared with its limit.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    Below,
    Equal,
    Above,
}

struct Comparison {
    sum: ValueId,
    order: Order,
    limit: Number,
    /// At most the limit, unless the sum is asked to be below it.
    taken: Number,
    other: Number,
}

impl Comparison {
    fn of(sum: ValueId, order: Order, limit: Number, addends: [Number; 2]) -> Option<Self> {
        let [left, right] = addends;
        let (taken, other) = [(left, right), (right, left)]
            .into_iter()
            .find(|(taken, _)| order == Order::Below || taken.high <= limit.low)?;
        Some(Self {
            sum,
            order,
            limit,
            taken,
            other,
        })
    }
}

/// The comparisons of sums with numbers, by the value each writes.
fn found(source: &Program, word_bits: u16) -> HashMap<ValueId, Comparison> {
    let definitions = source.definitions();
    let compared = |sum, limit, order| {
        let number = |natural| Number::of(source, &definitions, natural, word_bits);
        let (left, right) = added(&definitions, sum)?;
        Comparison::of(sum, order, number(limit)?, [number(left)?, number(right)?])
    };
    let results = source.results.iter().map(|&run| source.values(run));
    source
        .ops
        .iter()
        .zip(results)
        .filter_map(|(op, results)| {
            let Op::Compare {
                relation,
                left,
                right,
            } = *op
            else {
                return None;
            };
            let [first, second] = match relation {
                Relation::Less => [Order::Below, Order::Above],
                Relation::Equal => [Order::Equal; 2],
                Relation::FloatNotAbove(_) => return None,
            };
            let comparison =
                compared(left, right, first).or_else(|| compared(right, left, second))?;
            Some((results[0], comparison))
        })
        .collect()
}

fn added(definitions: &Definitions<'_>, sum: ValueId) -> Option<(ValueId, ValueId)> {
    match definitions.op(sum)? {
        Op::Binary {
            op: Binary::Add,
            left,
            right,
        } => Some((left, right)),
        _ => None,
    }
}

struct WordSums {
    comparisons: HashMap<ValueId, Comparison>,
    word_bits: u16,
}

impl Pass for WordSums {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, _: Op, results: &[ValueId]) -> bool {
        let Some(comparison) = results.first().and_then(|it| self.comparisons.get(it)) else {
            return false;
        };
        let &Comparison {
            order,
            limit,
            taken,
            other,
            ..
        } = comparison;
        let highest = limit.high.max(taken.high).max(other.high);
        let class = if highest <= u64::MAX >> (64 - self.word_bits) {
            Class::Word
        } else {
            Class::fixed(64)
        };
        let [limit, taken, other] = [limit, taken, other].map(|number| {
            if number.low == number.high {
                b.constant(class, number.low)
            } else {
                b.convert(class, rebuild.value(number.value))
            }
        });
        let left = b.binary_at(class, Binary::Monus, limit, taken);
        let answer = match order {
            Order::Below => b.compare(Relation::Less, other, left),
            Order::Equal => b.compare(Relation::Equal, other, left),
            Order::Above => b.compare(Relation::Less, left, other),
        };
        rebuild.stands_for(results[0], answer);
        true
    }
}

#[cfg(test)]
#[path = "word_sums_tests.rs"]
mod tests;
