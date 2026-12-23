//! Two bits compared by a branch on one of them, one arm answering the
//! other bit and the other arm its opposite, compared as numbers.
//!
//! ```text
//! if x then (if y then 0 else 1) else y    =>    x xor y
//! ```
//!
//! Whether two truths are equal is written so. Asked one after the other,
//! each bit is a branch that can go either way; the answer is then only one.

use super::{Binary, Builder, Class, Op, RegionId, Relation, Simplify, ValueId, Wrote, rewrite};

/// A bit, or its opposite.
#[derive(Clone, Copy)]
struct Bit {
    value: ValueId,
    opposite: bool,
}

impl Simplify<'_> {
    pub(super) fn bits(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder<'_>,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        let &[result] = results else { return false };
        let Some((tested, answered)) = self.wrote.two_bits(condition, arms) else {
            return false;
        };
        let [x, y] = [tested, answered].map(|bit| {
            let bit = rebuild.value(bit.value);
            b.convert(Class::Word, bit)
        });
        let answer = if tested.opposite == answered.opposite {
            b.binary(Binary::Xor, x, y)
        } else {
            b.compare(Relation::Equal, x, y)
        };
        let answer = b.convert(rebuild.source().class(result), answer);
        rebuild.stands_for(result, answer);
        true
    }
}

impl Wrote<'_> {
    /// The bit a branch tests and the one it answers where that is clear,
    /// where it answers the opposite of that where it is set.
    fn two_bits(&self, condition: ValueId, arms: [RegionId; 2]) -> Option<(Bit, Bit)> {
        let [set, clear] = arms.map(|arm| self.answered(arm));
        let (set, clear) = (set?, clear?);
        if set.value != clear.value || set.opposite == clear.opposite {
            return None;
        }
        // What an arm works out is not there to be read before the branch.
        if super::within(self.source, arms).contains(&clear.value) {
            return None;
        }
        Some((self.bit(condition)?, clear))
    }

    /// The bit `region` answers, where it does nothing else.
    fn answered(&self, region: RegionId) -> Option<Bit> {
        let &[value] = self.source.yielded(region)? else {
            return None;
        };
        let only_tests = self.source.every(region).all(|op| {
            matches!(
                op,
                Op::Constant { .. } | Op::Convert { .. } | Op::Compare { .. } | Op::If { .. }
            )
        });
        only_tests.then(|| self.bit(value)).flatten()
    }

    /// `value` as the bit it was read from, or the opposite of it.
    fn bit(&self, mut value: ValueId) -> Option<Bit> {
        let mut opposite = false;
        while let Some((from, turned)) = self.same_bit(value) {
            value = from;
            opposite ^= turned;
        }
        self.is_bit(value).then_some(Bit { value, opposite })
    }

    /// The bit that `value` is, and whether it is the opposite of it.
    fn same_bit(&self, value: ValueId) -> Option<(ValueId, bool)> {
        let (from, turned) = match self.op(value)? {
            Op::Convert { value } => (value, false),
            Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            } => match self.number(right)? {
                0 => (left, true),
                1 => (left, false),
                _ => return None,
            },
            Op::If { .. } => {
                let choice = self.scalar_choice(self.source, value)?;
                match (self.number(choice.yes)?, self.number(choice.no)?) {
                    (1, 0) => (choice.test, false),
                    (0, 1) => (choice.test, true),
                    _ => return None,
                }
            }
            _ => return None,
        };
        self.is_bit(from).then_some((from, turned))
    }

    /// Whether `value` is zero or one.
    fn is_bit(&self, value: ValueId) -> bool {
        let bounds = self.source.class(value).facts();
        bounds.is_some_and(|bounds| bounds.high.is_some_and(|high| high <= 1))
            || matches!(self.op(value), Some(Op::Compare { .. }))
    }
}
