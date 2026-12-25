//! Replaces the two comparisons of `low <= x and x <= high` with one.
//!
//! In unsigned word arithmetic, `x - low` wraps if `x` is below `low`. The
//! result is then larger than for any `x` in the range, so comparing it with
//! `high - low + 1` tests both ends.

use super::{
    Binary, Builder, Class, Definitions, Op, RegionId, Relation, Simplify, ValueId, rewrite,
};

impl Simplify<'_> {
    pub(super) fn interval(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder<'_>,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        let &[result] = results else { return false };
        let class = rebuild.source().class(result);
        let Some((input, low, high)) = self.wrote.definitions.interval(condition, arms) else {
            return false;
        };
        let input_class = rebuild.source().class(input);
        let max = u64::MAX >> (64 - self.word.bits());
        if low == 0
            || low > high
            || high > max
            || !matches!(input_class, Class::Bounded(_) | Class::Word)
            || !input_class.fits(Class::Word, self.word)
            || !matches!(class, Class::Bounded(_) | Class::Word)
        {
            return false;
        }
        let x = b.convert(Class::Word, rebuild.value(input));
        let low_value = b.constant(Class::Word, low);
        let delta = b.binary(Binary::Sub, x, low_value);
        let count = b.constant(Class::Word, high - low + 1);
        let inside = b.compare(Relation::Less, delta, count);
        let tag = b.convert(class, inside);
        self.comparisons.insert(tag, inside);
        rebuild.stands_for(result, tag);
        true
    }
}

impl Definitions<'_> {
    /// Returns the value, lower bound and upper bound of a branch that tests
    /// whether the value is in an inclusive range.
    pub(in crate::ir) fn interval(
        &self,
        condition: ValueId,
        [first, rest]: [RegionId; 2],
    ) -> Option<(ValueId, u64, u64)> {
        let Op::Compare {
            relation: Relation::Less,
            left,
            right,
        } = self.op(condition)?
        else {
            return None;
        };
        let nested = self.just_yields(rest, true)?;
        let Op::If {
            condition,
            then_region,
            else_region,
        } = self.op(nested)?
        else {
            return None;
        };
        let Op::Compare {
            relation: Relation::Less,
            left: a,
            right: b,
        } = self.op(condition)?
        else {
            return None;
        };
        if self.number(self.just_yields(first, false)?) != Some(0)
            || self.number(self.just_yields(then_region, false)?) != Some(0)
            || self.number(self.just_yields(else_region, false)?) != Some(1)
        {
            return None;
        }
        if left == b {
            Some((left, self.number(right)?, self.number(a)?))
        } else if right == a {
            Some((right, self.number(b)?, self.number(left)?))
        } else {
            None
        }
    }

    pub(super) fn just_yields(&self, region: RegionId, nested: bool) -> Option<ValueId> {
        let &[value] = self.source.yielded(region)? else {
            return None;
        };
        for (op, results) in self.source.walk(region) {
            match op {
                Op::Constant { .. }
                | Op::Compare {
                    relation: Relation::Less | Relation::Equal,
                    ..
                } => {}
                Op::If { .. } if nested && results == [value] => {}
                _ => return None,
            }
        }
        Some(value)
    }
}
