//! Division by a constant as a multiplication.
//!
//! With `m` the next whole number at or above `2^s / d`, and `e` how far
//! `m * d` is past `2^s`, `x / d` is `x * m / 2^s` for every `x` up to `most`
//! where `e * most < 2^s`.

use super::{Binary, Bounds, Builder, Class, Direction, Relation, Simplify, ValueId, rewrite};

/// A target with words this wide multiplies and shifts them faster than it
/// divides.
const WORD_BITS: u16 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reciprocal {
    /// The quotient is the product shifted down, and the product fits a word.
    Shifted { multiplier: u64, by: u16 },
    /// The quotient is the product's high word.
    High { multiplier: u64 },
}

#[derive(Clone, Copy)]
pub(super) enum Divided {
    Quotient,
    Remainder,
}

/// How to divide numbers up to `most` by `divisor`, which is more than one
/// and not a power of two.
fn reciprocal(divisor: u64, most: u64) -> Option<Reciprocal> {
    let (divisor, most) = (u128::from(divisor), u128::from(most));
    let exact = |by: u16| {
        let power = 1u128 << by;
        let multiplier = power.div_ceil(divisor);
        let excess = multiplier * divisor - power;
        (excess * most < power).then_some(multiplier)
    };
    for by in 1..WORD_BITS {
        if let Some(multiplier) = exact(by) {
            let fits = u64::try_from(multiplier * most).is_ok();
            if fits {
                let multiplier = u64::try_from(multiplier).ok()?;
                return Some(Reciprocal::Shifted { multiplier, by });
            }
            break;
        }
    }
    let multiplier = u64::try_from(exact(WORD_BITS)?).ok()?;
    Some(Reciprocal::High { multiplier })
}

impl Reciprocal {
    fn quotient(self, b: &mut Builder, value: ValueId, divisor: u64, most: u64) -> ValueId {
        let quotient = match self {
            Self::Shifted { multiplier, by } => {
                let class = upto(most * multiplier);
                let multiplier = number(b, multiplier);
                let product = b.binary_at(class, Binary::Mul, value, multiplier);
                b.shift(class, Direction::Down, product, by)
            }
            Self::High { multiplier } => {
                let value = b.convert(Class::Word, value);
                let multiplier = b.constant(Class::Word, multiplier);
                b.binary_at(Class::Word, Binary::MulHigh, value, multiplier)
            }
        };
        b.convert(upto(most / divisor), quotient)
    }
}

const fn upto(high: u64) -> Class {
    Class::Bounded(Bounds {
        low: 0,
        high: Some(high),
    })
}

fn number(b: &mut Builder, number: u64) -> ValueId {
    b.constant(Class::Bounded(Bounds::at(number)), number)
}

impl Simplify {
    pub(super) fn divided(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
        wanted: Divided,
    ) -> bool {
        let source = rebuild.source();
        let class = source.class(result);
        let (Some(WORD_BITS), Some(divisor)) = (self.word_bits, self.number(right)) else {
            return false;
        };
        let Some(most) = source.class(left).facts().and_then(|facts| facts.high) else {
            return false;
        };
        let is_scalar = matches!(class, Class::Bounded(_) | Class::Word);
        if divisor < 2 || divisor.is_power_of_two() || !is_scalar {
            return false;
        }
        let value = rebuild.value(left);
        let answer = if most < divisor {
            match wanted {
                Divided::Quotient => number(b, 0),
                Divided::Remainder => value,
            }
        } else {
            let Some(reciprocal) = reciprocal(divisor, most) else {
                return false;
            };
            let quotient = reciprocal.quotient(b, value, divisor, most);
            match wanted {
                Divided::Quotient => quotient,
                Divided::Remainder => {
                    let divisor = number(b, divisor);
                    let whole = b.binary_at(upto(most), Binary::Mul, quotient, divisor);
                    b.binary_at(upto(most), Binary::Sub, value, whole)
                }
            }
        };
        let answer = if b.class(answer).fits(class, self.word) {
            answer
        } else {
            b.convert(class, answer)
        };
        rebuild.stands_for(result, answer);
        true
    }
}

impl Simplify {
    /// The power of two above every number of `class`, where a natural
    /// below it is an immediate on this target. Elsewhere testing against
    /// it costs more than dividing naturals: on wasm32 the `cell-split`
    /// probe burned 18% more fuel.
    fn immediate_limit(&self, class: Class) -> Option<u64> {
        let limit = class
            .facts()?
            .high?
            .checked_add(1)?
            .checked_next_power_of_two()?;
        (limit <= crate::ir::natural::half(self.immediate_bits?)).then_some(limit)
    }

    /// A bounded number divided by a natural no bound is known of, without
    /// dividing naturals: a divisor past the dividend's bound leaves a
    /// quotient of zero and the dividend as remainder, and any other is a
    /// machine number.
    ///
    /// The divisor is tested against a power of two, which legalization
    /// reads off an immediate natural.
    pub(super) fn divided_by_natural(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
        wanted: Divided,
    ) -> bool {
        let source = rebuild.source();
        let Some(dividend) = self.widened_word(source, left) else {
            return false;
        };
        let Some(limit) = self.immediate_limit(source.class(dividend)) else {
            return false;
        };
        if source.class(right) != Class::Natural || source.class(result) != Class::Natural {
            return false;
        }
        let narrow = upto(limit - 1);
        let (dividend, divisor) = (rebuild.value(dividend), rebuild.value(right));
        let limit = b.constant(Class::Natural, limit);
        let is_machine_number = b.compare(Relation::Less, divisor, limit);
        let computed = b.if_(
            is_machine_number,
            &[narrow],
            |b| {
                let divisor = b.convert(narrow, divisor);
                let op = match wanted {
                    Divided::Quotient => Binary::Div,
                    Divided::Remainder => Binary::Mod,
                };
                let computed = b.binary_at(narrow, op, dividend, divisor);
                b.yield_(&[computed]);
            },
            |b| {
                let computed = match wanted {
                    Divided::Quotient => b.constant(narrow, 0),
                    Divided::Remainder => dividend,
                };
                b.yield_(&[computed]);
            },
        )[0];
        let computed = b.convert(Class::Natural, computed);
        rebuild.stands_for(result, computed);
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn divide(reciprocal: Reciprocal, value: u64) -> u64 {
        match reciprocal {
            Reciprocal::Shifted { multiplier, by } => {
                value
                    .checked_mul(multiplier)
                    .expect("the product fits a word")
                    >> by
            }
            Reciprocal::High { multiplier } => {
                let product = u128::from(value) * u128::from(multiplier);
                u64::try_from(product >> 64).expect("a high word")
            }
        }
    }

    #[test]
    fn divides_every_small_number() {
        for divisor in (3..300u64).filter(|divisor| !divisor.is_power_of_two()) {
            for most in [1, 8, 80, 255, 1000, 65535] {
                let found = reciprocal(divisor, most).expect("small numbers have one");
                assert!(matches!(found, Reciprocal::Shifted { .. }));
                for value in 0..=most {
                    assert_eq!(divide(found, value), value / divisor, "{value} / {divisor}");
                }
            }
        }
    }

    #[test]
    fn divides_around_multiples_of_large_numbers() {
        for divisor in [3, 7, 9, 10, 27, 641, 1_000_003, (1 << 40) + 1] {
            for bits in [20, 32, 33, 47, 60, 64] {
                let most = u64::MAX >> (64 - bits);
                let Some(found) = reciprocal(divisor, most) else {
                    continue;
                };
                let last = most / divisor * divisor;
                for multiple in [0, divisor, last / 2 / divisor * divisor, last] {
                    for value in multiple.saturating_sub(2)..=multiple.saturating_add(2).min(most) {
                        assert_eq!(divide(found, value), value / divisor, "{value} / {divisor}");
                    }
                }
                assert_eq!(divide(found, most), most / divisor);
            }
        }
    }
}
