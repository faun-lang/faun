//! Equality asked through an order.
//!
//! A type with an order takes its equality from it, so `a == b` asks whether
//! `a` is below `b` and then, where it is not, whether they are the same. Where
//! being below answers what being different does, the first question adds
//! nothing, and a processor can seldom guess its answer.

use super::{Exit, Op, Program, RegionId, Relation, Simplify, ValueId};

impl Simplify {
    /// The second of `arms`, where a branch on `condition` can always take it:
    /// `condition` is whether one number is below another, and that arm only
    /// asks whether the two are equal and, where they are not, yields what the
    /// first arm does.
    pub(super) fn equality_alone(
        &self,
        source: &Program,
        condition: ValueId,
        [below, not_below]: [RegionId; 2],
    ) -> Option<RegionId> {
        let (
            Op::Compare {
                relation: Relation::Less,
                left,
                right,
            },
            ..,
        ) = self.wrote.0[condition.index()]?
        else {
            return None;
        };
        let asked = |value: ValueId| {
            matches!(
                self.wrote.0[value.index()],
                Some((Op::Compare { relation: Relation::Equal, left: x, right: y }, ..))
                    if (x, y) == (left, right) || (y, x) == (left, right)
            )
        };
        let mut different = None;
        for (op, results) in source.walk(not_below) {
            match *op {
                Op::Constant { .. } => {}
                Op::Compare { .. } if asked(results[0]) => {}
                Op::If {
                    condition,
                    else_region,
                    ..
                } if asked(condition)
                    && different.is_none()
                    && yielded(source, not_below) == Some(results) =>
                {
                    different = Some(else_region);
                }
                _ => return None,
            }
        }
        let numbers = self.numbers_yielded(source, below)?;
        (self.numbers_yielded(source, different?)? == numbers).then_some(not_below)
    }

    /// What `region` yields, where all it does is yield known numbers.
    fn numbers_yielded(&self, source: &Program, region: RegionId) -> Option<Vec<u64>> {
        let only_constants = source
            .walk(region)
            .all(|(op, _)| matches!(op, Op::Constant { .. }));
        let values = yielded(source, region).filter(|_| only_constants)?;
        values.iter().map(|&value| self.number(value)).collect()
    }
}

fn yielded(source: &Program, region: RegionId) -> Option<&[ValueId]> {
    let terminator = source.region(region).terminator?;
    (terminator.exit == Exit::Yield).then(|| source.values(terminator.values))
}
