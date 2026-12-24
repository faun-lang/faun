//! Two bits compared by a branch on one of them, one arm answering the
//! other bit and the other arm its opposite, compared as numbers.
//!
//! ```text
//! if x then (if y then 0 else 1) else y    =>    x xor y
//! ```
//!
//! Whether two truths are equal is written so. Asked one after the other,
//! each bit is a branch that can go either way; the answer is then only one.
//!
//! A branch on a bit that counts it is a sum:
//!
//! ```text
//! if x then total + 1 else total    =>    total + x
//! ```

use super::super::{Exit, choices::wider};
use super::{
    Binary, Builder, Class, Op, Program, RegionId, Relation, Simplify, ValueId, Wrote, rewrite,
};

/// A bit, or its opposite.
#[derive(Clone, Copy)]
struct Bit {
    value: ValueId,
    opposite: bool,
}

/// What a branch that counts a bit leaves with.
struct Counted {
    exit: Exit,
    bit: ValueId,
    /// Each value where the bit is clear, and the class to add the bit at
    /// where it is a total.
    totals: Vec<(ValueId, Option<Class>)>,
}

impl Simplify<'_> {
    pub(super) fn bits(
        &self,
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

    /// A branch on a bit that leaves with one more of a total where it is
    /// set, and with the total as it is where it is clear.
    pub(super) fn counts(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder<'_>,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        let source = rebuild.source();
        let Some(Counted { exit, bit, totals }) = self.counted(source, condition, arms, results)
        else {
            return false;
        };
        let totals: Vec<_> = (totals.into_iter())
            .map(|(total, counts)| {
                let total = rebuild.value(total);
                counts.map_or(total, |class| {
                    b.binary_at(class, Binary::Add, total, rebuild.value(bit))
                })
            })
            .collect();
        if exit == Exit::Yield {
            for (&result, total) in results.iter().zip(totals) {
                rebuild.stands_for(result, total);
            }
        } else {
            b.leave(exit, &totals);
        }
        true
    }

    /// `arms` as such a branch.
    fn counted(
        &self,
        source: &Program,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> Option<Counted> {
        let bit = self.wrote.bit(condition)?;
        // Making a bit of a comparison costs what the branch on it does.
        if matches!(self.wrote.op(bit.value), Some(Op::Compare { .. })) {
            return None;
        }
        let [clear, set] = if bit.opposite {
            arms
        } else {
            [arms[1], arms[0]]
        };
        if source.every(clear).next().is_some() || !source.every(set).all(only_adds) {
            return None;
        }
        let clear = source.region(clear).terminator?;
        let set = source.region(set).terminator?;
        let yields = clear.exit == Exit::Yield;
        if clear.exit != set.exit || !yields && !results.is_empty() {
            return None;
        }
        let values = source
            .values(clear.values)
            .iter()
            .zip(source.values(set.values));
        let totals = values.enumerate().map(|(at, (&total, &more))| {
            if more == total {
                return Some((total, None));
            }
            let class = match results.get(at) {
                Some(&result) => source.class(result),
                None => wider(source, more, total)?,
            };
            let counts =
                class.fits(Class::Word, self.word) && self.one_more(source, more, total, class);
            counts.then_some((total, Some(class)))
        });
        Some(Counted {
            exit: clear.exit,
            bit: bit.value,
            totals: totals.collect::<Option<_>>()?,
        })
    }

    /// Whether `more` is one more than `total`, and so it is at `class`.
    fn one_more(&self, source: &Program, more: ValueId, total: ValueId, class: Class) -> bool {
        let Some(Op::Binary {
            op: Binary::Add,
            left,
            right,
        }) = self.wrote.op(more)
        else {
            return false;
        };
        // A sum that wraps does so only at its own class.
        let sum = source.class(more);
        (sum == class || matches!(sum, Class::Bounded(_)) && !sum.wraps())
            && self.number(right) == Some(1)
            && self.wrote.kept_from(source, left) == self.wrote.kept_from(source, total)
    }
}

const fn only_adds(op: &Op) -> bool {
    matches!(
        op,
        Op::Constant { .. }
            | Op::Convert { .. }
            | Op::Binary {
                op: Binary::Add,
                ..
            }
    )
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
