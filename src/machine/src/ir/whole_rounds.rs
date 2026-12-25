//! A count tested once per element taken, asked first whether it is enough
//! for all of them.
//!
//! A list pattern of eight elements and a rest tests the count, reads an
//! element and takes one from the count, eight times. A loop that takes
//! eight a round passes every test in all of its rounds but the last:
//!
//! ```text
//! if n == 0 then f0 else (          if n < 3 then (
//!   a = load 0                        if n == 0 then f0 else (
//!   m = n - 1                           a = load 0
//!   if m == 0 then f1 else (            m = n - 1
//!     b = load 1                        if m == 0 then f1 else (b = load 1; f2)))
//!     k = m - 1                     else (
//!     if k == 0 then f2 else (        a = load 0; b = load 1; c = load 2
//!       c = load 2                    continue ...)
//!       continue ...)))
//! ```
//!
//! Only the work between the tests is written twice. Below the total, the
//! last test is known to fail.

use rustc_hash::FxHashMap as HashMap;

use super::chain::{equal_to_number, goes_on};
use super::definitions::Definitions;
use super::model::Exit;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, RegionId, Relation, ValueId};

/// The fewest tests that one more is worth asking before.
const TESTS: usize = 3;

/// `source` with each such count asked first whether it is enough, if there
/// is one.
#[must_use]
pub(super) fn ask_totals(source: &Program) -> Option<Program> {
    let definitions = source.definitions();
    let countdowns: HashMap<RegionId, Countdown> = source
        .regions
        .ids()
        .flat_map(|region| source.walk(region))
        .filter_map(|(op, _)| {
            let &Op::If { then_region, .. } = op else {
                return None;
            };
            Some((then_region, Countdown::of(source, &definitions, op)?))
        })
        .collect();
    (!countdowns.is_empty()).then(|| rewrite::rebuild(source, &mut Totals(countdowns)))
}

/// One test of a count, against zero.
#[derive(Clone, Copy)]
struct Test {
    condition: ValueId,
    /// The arm taken at zero.
    failed: RegionId,
    /// The arm that goes on to the next test, or to the next round.
    passed: RegionId,
}

#[derive(Clone)]
struct Countdown {
    count: ValueId,
    /// How much of it a round takes: one for each test.
    total: u64,
    tests: Vec<Test>,
}

impl Countdown {
    /// The countdown that `op`, a branch, starts, if every test passed leads
    /// to another round of a loop.
    fn of(source: &Program, definitions: &Definitions<'_>, op: &Op) -> Option<Self> {
        let (mut branch, mut tests, mut counts) = (*op, Vec::new(), Vec::new());
        loop {
            let Op::If {
                condition,
                then_region: failed,
                else_region: passed,
            } = branch
            else {
                return None;
            };
            let (count, (0, _)) = equal_to_number(source, definitions, condition)? else {
                return None;
            };
            if let Some(&last) = counts.last()
                && !one_less(source, definitions, count, last)
            {
                return None;
            }
            counts.push(count);
            tests.push(Test {
                condition,
                failed,
                passed,
            });
            if source.region(passed).terminator?.exit == Exit::Continue {
                break;
            }
            branch = *goes_on(source, passed)?;
        }
        let count = counts[0];
        let total = u64::try_from(tests.len()).ok()?;
        (tests.len() >= TESTS && represents(source.class(count), total)).then_some(Self {
            count,
            total,
            tests,
        })
    }
}

/// Whether a count of `class` can be compared with `total`.
fn represents(class: Class, total: u64) -> bool {
    match class {
        Class::Word => true,
        Class::Bounded(bounds) => bounds.high.is_none_or(|high| total <= high),
        _ => false,
    }
}

/// Whether `count` is `last` less one.
fn one_less(
    source: &Program,
    definitions: &Definitions<'_>,
    count: ValueId,
    last: ValueId,
) -> bool {
    matches!(
        definitions.op(count),
        Some(Op::Binary { op: Binary::Sub, left, right })
            if left == last && source.constant_value(right) == Some(1)
    )
}

struct Totals(HashMap<RegionId, Countdown>);

impl Totals {
    /// The work of `region` before the test that ends it.
    fn before_test(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, region: RegionId) {
        let mut ops = rebuild.source().walk(region);
        ops.next_back();
        for (op, results) in ops {
            rebuild.copy(b, *op, results, self);
        }
    }

    /// The tests as they were, but for the last, which fails.
    fn one_by_one(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        tests: &[Test],
        classes: &[Class],
    ) {
        let [test, rest @ ..] = tests else {
            return;
        };
        if rest.is_empty() {
            rebuild.region(b, test.failed, &[], self);
            return;
        }
        let condition = rebuild.value(test.condition);
        let pass = std::cell::RefCell::new(self);
        let results = b.if_(
            condition,
            classes,
            |b| rebuild.region(b, test.failed, &[], &mut **pass.borrow_mut()),
            |b| {
                let mut pass = pass.borrow_mut();
                pass.before_test(rebuild, b, test.passed);
                pass.one_by_one(rebuild, b, rest, classes);
            },
        );
        b.yield_(&results);
    }
}

impl Pass for Totals {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::If { then_region, .. } = op else {
            return false;
        };
        let Some(Countdown {
            count,
            total,
            tests,
        }) = self.0.get(&then_region).cloned()
        else {
            return false;
        };
        let total = b.constant(rebuild.source().class(count), total);
        let too_few = b.compare(Relation::Less, rebuild.value(count), total);
        let classes = rebuild.classes(results);
        let pass = std::cell::RefCell::new(self);
        let fresh = b.if_(
            too_few,
            &classes,
            |b| pass.borrow_mut().one_by_one(rebuild, b, &tests, &classes),
            |b| {
                let mut pass = pass.borrow_mut();
                let (last, before) = tests.split_last().expect("a countdown has tests");
                for test in before {
                    pass.before_test(rebuild, b, test.passed);
                }
                rebuild.region(b, last.passed, &[], &mut **pass);
            },
        );
        rebuild.stand(results, &fresh);
        true
    }
}
