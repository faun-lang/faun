//! Simplifies a test of a branch's result when one arm gives a different number
//! and the other arm gives the value that the branch tested.
//!
//! For example, the count of a read is limited to the number requested, and a
//! list pattern of four elements then tests whether the limited count is four:
//!
//! ```text
//! c = if 4 < n then 0 else n      n == 4
//! c == 4
//! ```
//!
//! If `4 < n`, then `c` is 0 and `n` isn't 4 either, so both tests are false.
//! Otherwise `c` is `n`. The test can therefore read `n`, and since nothing
//! else reads `c`, the branch is removed.

use rustc_hash::FxHashMap as HashMap;

use super::definitions::Definitions;
use super::model::Exit;
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Op, Program, RegionId, Relation, ValueId};

/// Rewrites each such test in `source`. Returns `None` if there are none.
#[must_use]
pub(super) fn select_compares(source: &Program) -> Option<Program> {
    let definitions = source.definitions();
    let uses = source.use_counts();
    let folds: HashMap<ValueId, (ValueId, ValueId)> = source
        .regions
        .ids()
        .flat_map(|region| source.walk(region))
        .filter_map(|(op, results)| {
            let &[result] = results else { return None };
            Some((result, folded(source, &definitions, &uses, *op)?))
        })
        .collect();
    (!folds.is_empty()).then(|| rewrite::rebuild(source, &mut Folds(folds)))
}

/// Returns the value and the number that `op` can compare instead.
///
/// The test must be the only reader of the branch's result. The branch is then
/// removed, so its test isn't made twice.
fn folded(
    source: &Program,
    definitions: &Definitions<'_>,
    uses: &[usize],
    op: Op,
) -> Option<(ValueId, ValueId)> {
    let Op::Compare {
        relation: Relation::Equal,
        left,
        right,
    } = op
    else {
        return None;
    };
    let (answer, number_value, number) =
        match (source.constant_value(left), source.constant_value(right)) {
            (None, Some(number)) => (left, right, number),
            (Some(number), None) => (right, left, number),
            _ => return None,
        };
    if uses[answer.index()] != 1 {
        return None;
    }
    let (
        Op::If {
            condition,
            then_region,
            else_region,
        },
        0,
    ) = definitions.result(answer)?
    else {
        return None;
    };
    let (answered, value_arm, holds) = arms(source, then_region, else_region)?;
    if answered == number {
        return None;
    }
    let (value, most) = tested(source, definitions, condition, holds, number)?;
    answers_value(source, definitions, value_arm, value, most).then_some((value, number_value))
}

/// Returns the number that one arm yields, the other arm, and whether that
/// other arm is the one taken when the test is true.
fn arms(
    source: &Program,
    then_region: RegionId,
    else_region: RegionId,
) -> Option<(u64, RegionId, bool)> {
    let number = |region| match source.yielded_numbers(region)?[..] {
        [number] => Some(number),
        _ => None,
    };
    match (number(then_region), number(else_region)) {
        (Some(answered), None) => Some((answered, else_region, false)),
        (None, Some(answered)) => Some((answered, then_region, true)),
        _ => None,
    }
}

/// Returns the tested value, and its greatest value in the value arm if that is
/// known. `holds` is whether the value arm is taken when `condition` is true.
///
/// The result is `None` unless the test shows that the value can't be `number`
/// in the arm that yields a number.
fn tested(
    source: &Program,
    definitions: &Definitions<'_>,
    condition: ValueId,
    holds: bool,
    number: u64,
) -> Option<(ValueId, Option<u64>)> {
    let Some(Op::Compare {
        relation: Relation::Less,
        left,
        right,
    }) = definitions.op(condition)
    else {
        return None;
    };
    match (source.constant_value(left), source.constant_value(right)) {
        // The test is `k < v`. In the number arm, `v <= k` if `holds`, and `v >
        // k` otherwise.
        (Some(k), None) => {
            let ruled_out = if holds { number > k } else { number <= k };
            ruled_out.then_some((right, (!holds).then_some(k)))
        }
        // The test is `v < k`. In the number arm, `v >= k` if `holds`, and `v <
        // k` otherwise.
        (None, Some(k)) => {
            let ruled_out = if holds { number < k } else { number >= k };
            let most = if holds { k.checked_sub(1) } else { None };
            ruled_out.then_some((left, most))
        }
        _ => None,
    }
}

/// Returns whether `region` yields `value` unchanged. A conversion to a bounded
/// class is fine if the class starts at zero and holds `most`, the greatest
/// that `value` can be in this arm.
fn answers_value(
    source: &Program,
    definitions: &Definitions<'_>,
    region: RegionId,
    value: ValueId,
    most: Option<u64>,
) -> bool {
    let Some(terminator) = source.region(region).terminator else {
        return false;
    };
    let &[answer] = source.values(terminator.values) else {
        return false;
    };
    let simple = source
        .ops(region)
        .iter()
        .all(|op| matches!(op, Op::Constant { .. } | Op::Convert { .. }));
    if terminator.exit != Exit::Yield || !simple {
        return false;
    }
    if answer == value {
        return true;
    }
    let Some(Op::Convert { value: converted }) = definitions.op(answer) else {
        return false;
    };
    let whole = match source.class(answer) {
        Class::Bounded(bounds) => {
            bounds.low == 0 && most.is_some_and(|most| bounds.high.is_none_or(|high| most <= high))
        }
        _ => false,
    };
    converted == value && whole
}

struct Folds(HashMap<ValueId, (ValueId, ValueId)>);

impl Pass for Folds {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let (Op::Compare { .. }, &[result]) = (op, results) else {
            return false;
        };
        let Some(&(value, number)) = self.0.get(&result) else {
            return false;
        };
        let asked = b.compare(Relation::Equal, rebuild.value(value), rebuild.value(number));
        rebuild.stands_for(result, asked);
        true
    }
}
