//! Replaces branches that compare two bits, or that count one, with arithmetic.
//!
//! A test of whether two booleans are equal is compiled to a branch on one of
//! them. One arm yields the other bit and the other arm yields its opposite:
//!
//! ```text
//! if x then (if y then 0 else 1) else y    =>    x xor y
//! ```
//!
//! Tested one after the other, each bit is a branch that can go either way.
//! After the rewrite, only the result needs a branch.
//!
//! A branch that adds one if a bit is set becomes a sum:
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

/// A branch that adds a bit to some of the values it leaves with.
struct Counted {
    exit: Exit,
    bit: ValueId,
    /// The values that it leaves with if the bit is clear. Those that the bit
    /// is added to also have the class to do it at.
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

    /// Rewrites a branch on a bit that leaves with totals, each of which is one
    /// more if the bit is set.
    ///
    /// Other values that it leaves with must be the same in both arms.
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

    /// Matches a branch that [`Self::counts`] can rewrite.
    fn counted(
        &self,
        source: &Program,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> Option<Counted> {
        let bit = self.wrote.bit(condition)?;
        // Turning a comparison into a bit costs as much as branching on it.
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

    /// Returns whether `more` is `total` plus one, also when calculated at
    /// `class`.
    fn one_more(&self, source: &Program, more: ValueId, total: ValueId, class: Class) -> bool {
        let Some(Op::Binary {
            op: Binary::Add,
            left,
            right,
        }) = self.wrote.op(more)
        else {
            return false;
        };
        // A sum that wraps only gives the same result at its own class.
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
    /// Returns the bit that a branch tests, and the bit that it yields if that
    /// one is clear. If the tested bit is set, the branch has to yield the
    /// opposite.
    fn two_bits(&self, condition: ValueId, arms: [RegionId; 2]) -> Option<(Bit, Bit)> {
        let [set, clear] = arms.map(|arm| self.answered(arm));
        let (set, clear) = (set?, clear?);
        if set.value != clear.value || set.opposite == clear.opposite {
            return None;
        }
        // A value calculated in an arm can't be read before the branch.
        if super::within(self.source, arms).contains(&clear.value) {
            return None;
        }
        Some((self.bit(condition)?, clear))
    }

    /// Returns the bit that `region` yields, if the region does nothing else.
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

    /// Traces `value` back to the bit it was made from, or to the opposite of
    /// one.
    fn bit(&self, mut value: ValueId) -> Option<Bit> {
        let mut opposite = false;
        while let Some((from, turned)) = self.same_bit(value) {
            value = from;
            opposite ^= turned;
        }
        self.is_bit(value).then_some(Bit { value, opposite })
    }

    /// Returns the bit that `value` was made from in one step, and whether
    /// `value` is its opposite.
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

    /// Returns whether `value` is always zero or one.
    fn is_bit(&self, value: ValueId) -> bool {
        let bounds = self.source.class(value).facts();
        bounds.is_some_and(|bounds| bounds.high.is_some_and(|high| high <= 1))
            || matches!(self.op(value), Some(Op::Compare { .. }))
    }
}
