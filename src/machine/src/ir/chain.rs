//! Replaces a chain of equality tests on one value with a single test.
//!
//! A list pattern with four elements tests whether the count is zero, then one,
//! two and three. Each of these tests fails the pattern, and an element is
//! loaded after each one. The pattern matches only if the count is four, so one
//! test for four decides everything. The loads move into the arm where it is
//! four.
//!
//! ```text
//! if n == 0 then c else (                      if n == 4 then (
//!   a = load 0                                   a = load 0
//!   if n == 1 then c else (                      b = load 1
//!     b = load 1                                 ...
//!     ...                                      ) else c
//!       if n == 4 then ... else c))
//! ```
//!
//! All tests but the last must result in the same constants. The operations
//! between them then run only if the last test passes. So they must not write
//! anything or fail. With no writes among them, their loads give the same
//! values as before.

use barb::Bounds;
use rustc_hash::FxHashMap as HashMap;

use super::definitions::Definitions;
use super::model::Exit;
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Op, Program, RegionId, Relation, ValueId};

/// Returns `source` with each chain replaced by one test, or `None` if there
/// are none.
#[must_use]
pub(super) fn chains(source: &Program) -> Option<Program> {
    let definitions = source.definitions();
    let chains: HashMap<RegionId, Chain> = source
        .regions
        .ids()
        .flat_map(|region| source.walk(region))
        .filter_map(|(op, _)| {
            let &Op::If { then_region, .. } = op else {
                return None;
            };
            Some((then_region, Chain::of(source, &definitions, op)?))
        })
        .collect();
    (!chains.is_empty()).then(|| rewrite::rebuild(source, &mut Chains(chains)))
}

#[derive(Clone)]
struct Chain {
    value: ValueId,
    /// The number that the last test compares with, and its class.
    number: (u64, Class),
    /// The arms that lead to the next test. Their other operations move to
    /// `passed`.
    between: Vec<RegionId>,
    /// The arm that runs if the last test passes.
    passed: RegionId,
    /// The constants that every other arm results in.
    failed: Vec<u64>,
}

impl Chain {
    /// Returns the chain of at least two tests that starts at the branch `op`.
    fn of(source: &Program, definitions: &Definitions<'_>, op: &Op) -> Option<Self> {
        let mut branch = *op;
        let (mut between, mut asked, mut value, mut failed) = (Vec::new(), Vec::new(), None, None);
        loop {
            let Op::If {
                condition,
                then_region,
                else_region,
            } = branch
            else {
                return None;
            };
            let (tested, number) = equal_to_number(source, definitions, condition)?;
            let answered = [then_region, else_region].map(|arm| source.yielded_numbers(arm));
            let (fails, numbers) = match answered {
                [Some(numbers), None] => (true, numbers),
                [None, Some(numbers)] => (false, numbers),
                _ => return None,
            };
            if *value.get_or_insert(tested) != tested
                || *failed.get_or_insert_with(|| numbers.clone()) != numbers
            {
                return None;
            }
            if fails {
                asked.push(number.0);
                branch = *goes_on(source, else_region)?;
                between.push(else_region);
                continue;
            }
            // The last test can pass only if no earlier test compares with the
            // same number.
            let chain = Self {
                value: tested,
                number,
                between,
                passed: then_region,
                failed: numbers,
            };
            let worth = asked.len() > 1 || !covers(source.class(tested), &asked, number.0);
            return (worth && !asked.is_empty() && !asked.contains(&number.0)).then_some(chain);
        }
    }
}

/// Returns whether every value of `class` is `last` or in `asked`. With one
/// number asked, its own test is then enough and the chain gains nothing.
fn covers(class: Class, asked: &[u64], last: u64) -> bool {
    let Class::Bounded(Bounds {
        low,
        high: Some(high),
        ..
    }) = class
    else {
        return false;
    };
    (low..=high).all(|number| number == last || asked.contains(&number))
}

/// Returns the value that `condition` compares with a constant for equality,
/// and the constant with its class.
pub(super) fn equal_to_number(
    source: &Program,
    definitions: &Definitions<'_>,
    condition: ValueId,
) -> Option<(ValueId, (u64, Class))> {
    let Some(Op::Compare {
        relation: Relation::Equal,
        left,
        right,
    }) = definitions.op(condition)
    else {
        return None;
    };
    let number = |value| Some((source.constant_value(value)?, source.class(value)));
    match (number(left), number(right)) {
        (None, Some(number)) => Some((left, number)),
        (Some(number), None) => Some((right, number)),
        _ => None,
    }
}

/// Returns the branch at the end of `region`, if `region` yields its results
/// and the operations before it can move into one of its arms.
pub(super) fn goes_on(source: &Program, region: RegionId) -> Option<&Op> {
    let terminator = source.region(region).terminator?;
    let mut ops = source.walk(region);
    let (last, results) = ops.next_back()?;
    let answers = terminator.exit == Exit::Yield && source.values(terminator.values) == results;
    (answers && matches!(last, Op::If { .. }) && ops.all(|(op, _)| deferrable(op))).then_some(last)
}

/// Returns whether `op` can move into an arm where it runs less often. It can
/// if it writes nothing and can't fail. With no writes in between, a load gives
/// the same value in either place.
const fn deferrable(op: &Op) -> bool {
    matches!(
        op,
        Op::Constant { .. }
            | Op::AddressOf(_)
            | Op::BufferField { .. }
            | Op::Load { .. }
            | Op::Binary { .. }
            | Op::Compare { .. }
            | Op::Shift { .. }
            | Op::Convert { .. }
    )
}

struct Chains(HashMap<RegionId, Chain>);

impl Pass for Chains {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::If { then_region, .. } = op else {
            return false;
        };
        let Some(chain) = self.0.get(&then_region).cloned() else {
            return false;
        };
        let source = rebuild.source();
        let value = rebuild.value(chain.value);
        let (number, class) = chain.number;
        let number = b.constant(class, number);
        let passes = b.compare(Relation::Equal, value, number);
        let classes = rebuild.classes(results);
        let pass = std::cell::RefCell::new(&mut *self);
        let fresh = b.if_(
            passes,
            &classes,
            |b| {
                let mut pass = pass.borrow_mut();
                for &region in &chain.between {
                    let mut ops = source.walk(region);
                    ops.next_back();
                    for (op, results) in ops {
                        rebuild.copy(b, *op, results, &mut **pass);
                    }
                }
                rebuild.region(b, chain.passed, &[], &mut **pass);
            },
            |b| {
                let answers: Vec<_> = classes
                    .iter()
                    .zip(&chain.failed)
                    .map(|(&class, &number)| b.constant(class, number))
                    .collect();
                b.yield_(&answers);
            },
        );
        rebuild.stand(results, &fresh);
        true
    }
}
