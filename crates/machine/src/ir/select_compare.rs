//! A test of a branch's answer against a number, where one arm answers
//! another number and the other arm the value the branch's own test
//! compares, asked of that value.
//!
//! A read's count is clamped to what was asked for, and a list pattern of
//! four asks whether the clamped count is four:
//!
//! ```text
//! c = if 4 < n then 0 else n      n == 4
//! c == 4
//! ```
//!
//! Where `4 < n`, the clamp answers 0, not 4, and `n` is not 4 either;
//! elsewhere the clamp is `n`. So the test is of `n`, and the clamp, read
//! by nothing else, goes.

use rustc_hash::FxHashMap as HashMap;

use super::definitions::Definitions;
use super::model::Exit;
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Op, Program, RegionId, Relation, ValueId};

/// `source` with each such test asked of the value, if there is one.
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

/// The value and number that `op`, an equality test of a branch's answer
/// against a number, may ask instead. Only a test that is the answer's one
/// reader is asked again, so the branch goes and nothing is asked twice.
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
        match (constant(definitions, left), constant(definitions, right)) {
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
    let (answered, value_arm, holds) = arms(source, definitions, then_region, else_region)?;
    if answered == number {
        return None;
    }
    let (value, most) = tested(definitions, condition, holds, number)?;
    answers_value(source, definitions, value_arm, value, most).then_some((value, number_value))
}

/// The number one arm answers, the other arm, and what the branch's test
/// is where that other arm is taken.
fn arms(
    source: &Program,
    definitions: &Definitions<'_>,
    then_region: RegionId,
    else_region: RegionId,
) -> Option<(u64, RegionId, bool)> {
    match (
        answered_number(source, definitions, then_region),
        answered_number(source, definitions, else_region),
    ) {
        (Some(answered), None) => Some((answered, else_region, false)),
        (None, Some(answered)) => Some((answered, then_region, true)),
        _ => None,
    }
}

fn constant(definitions: &Definitions<'_>, value: ValueId) -> Option<u64> {
    match definitions.op(value) {
        Some(Op::Constant { value: number }) => Some(number),
        _ => None,
    }
}

/// The value `condition` compares with a number, if where the condition is
/// not `holds`, where the number arm is taken, the value cannot be
/// `number`; and the most the value can be where the condition is `holds`,
/// if that is bounded.
fn tested(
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
    match (constant(definitions, left), constant(definitions, right)) {
        // `k < v`: the number arm has `v <= k` where the value arm holds the
        // test, and `v > k` where it fails it.
        (Some(k), None) => {
            let ruled_out = if holds { number > k } else { number <= k };
            ruled_out.then_some((right, (!holds).then_some(k)))
        }
        // `v < k`: the number arm has `v >= k` where the value arm holds the
        // test, and `v < k` where it fails it.
        (None, Some(k)) => {
            let ruled_out = if holds { number < k } else { number >= k };
            let most = if holds { k.checked_sub(1) } else { None };
            ruled_out.then_some((left, most))
        }
        _ => None,
    }
}

/// The number `region` answers, if it writes nothing but constants and
/// answers one.
fn answered_number(
    source: &Program,
    definitions: &Definitions<'_>,
    region: RegionId,
) -> Option<u64> {
    let terminator = source.region(region).terminator?;
    let &[answer] = source.values(terminator.values) else {
        return None;
    };
    let constants = source
        .ops(region)
        .iter()
        .all(|op| matches!(op, Op::Constant { .. }));
    (terminator.exit == Exit::Yield && constants)
        .then(|| constant(definitions, answer))
        .flatten()
}

/// Whether `region` answers `value` itself, or `value` converted to a range
/// from zero that holds `most`, the most it can be there, so the conversion
/// keeps it whole.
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
