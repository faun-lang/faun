//! A chain of tests of one value against numbers, every one but the last
//! answering the same constants where the value is its number, asked as
//! one test of the last.
//!
//! A list pattern of four elements asks of the count whether it is zero,
//! then one, two and three, each answering that the pattern failed, and
//! loads an element between each; only where the count is four does it go
//! on. The count is four just where every test passes it by, so one test
//! of four decides it, and the loads are written where it is four.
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
//! What lies between the tests is written only where the last is reached,
//! which is less often than before, so only work that reads nothing a
//! store could change between and that cannot fail is taken that way.

use barb::Bounds;
use rustc_hash::FxHashMap as HashMap;

use super::definitions::Definitions;
use super::model::Exit;
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Op, Program, RegionId, Relation, ValueId};

/// `source` with each chain of tests asked as one test, if there is one.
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

/// A chain of tests, by what it decides.
#[derive(Clone)]
struct Chain {
    /// The value tested.
    value: ValueId,
    /// The number the last test passes it with, and its class.
    number: (u64, Class),
    /// The arms that go on to the next test, whose work before it is
    /// written where the last test passes.
    between: Vec<RegionId>,
    /// The arm the last test passes into.
    passed: RegionId,
    /// What every other arm answers.
    failed: Vec<u64>,
}

impl Chain {
    /// The chain that `op`, a branch, starts, if there is one of two tests
    /// or more.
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
            let answers = |region| constants(source, definitions, region);
            let (fails, numbers) = match (answers(then_region), answers(else_region)) {
                (Some(numbers), None) => (true, numbers),
                (None, Some(numbers)) => (false, numbers),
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
            // The last number passes only if no test before failed it.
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

/// Whether `class` holds no number but `asked` and `last`: then one test
/// of the one number asked already decides it.
fn covers(class: Class, asked: &[u64], last: u64) -> bool {
    let Class::Bounded(Bounds {
        low,
        high: Some(high),
    }) = class
    else {
        return false;
    };
    (low..=high).all(|number| number == last || asked.contains(&number))
}

/// The value `condition` asks is equal to a number, and that number with
/// its class.
fn equal_to_number(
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
    let number = |value| match definitions.op(value) {
        Some(Op::Constant { value: number }) => Some((number, source.class(value))),
        _ => None,
    };
    match (number(left), number(right)) {
        (None, Some(number)) => Some((left, number)),
        (Some(number), None) => Some((right, number)),
        _ => None,
    }
}

/// The numbers `region` answers, if it writes nothing but constants.
fn constants(
    source: &Program,
    definitions: &Definitions<'_>,
    region: RegionId,
) -> Option<Vec<u64>> {
    let terminator = source.region(region).terminator?;
    if terminator.exit != Exit::Yield
        || !source
            .ops(region)
            .iter()
            .all(|op| matches!(op, Op::Constant { .. }))
    {
        return None;
    }
    source
        .values(terminator.values)
        .iter()
        .map(|&value| match definitions.op(value) {
            Some(Op::Constant { value: number }) => Some(number),
            _ => None,
        })
        .collect()
}

/// The branch that ends `region` and whose answers it answers, if all
/// before it may be written later and less often.
fn goes_on(source: &Program, region: RegionId) -> Option<&Op> {
    let terminator = source.region(region).terminator?;
    let mut ops = source.walk(region);
    let (last, results) = ops.next_back()?;
    let answers = terminator.exit == Exit::Yield && source.values(terminator.values) == results;
    (answers && matches!(last, Op::If { .. }) && ops.all(|(op, _)| deferrable(op))).then_some(last)
}

/// Whether `op` writes nothing, reads nothing a store between could change,
/// and cannot fail, so it may be written later, where fewer paths reach it.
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
