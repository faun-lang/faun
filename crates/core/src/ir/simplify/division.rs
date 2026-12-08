//! Division by a constant as a multiplication.
//!
//! With `m` the next whole number at or above `2^s / d`, and `e` how far
//! `m * d` is past `2^s`, `x / d` is `x * m / 2^s` for every `x` up to `most`
//! where `e * most < 2^s`. At full width a multiplier may need one
//! extra bit. Its high product is then added to the dividend before
//! shifting, using an average to avoid overflow.

use super::{Binary, Bounds, Builder, Class, Direction, Relation, Simplify, ValueId, rewrite};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reciprocal {
    /// The quotient is the product shifted down, and the product fits a word.
    Shifted {
        multiplier: u64,
        by: u16,
    },
    High {
        multiplier: u64,
        bits: u16,
        by: u16,
    },
    /// The multiplier has an implicit bit at `bits`.
    Averaged {
        multiplier: u64,
        bits: u16,
        by: u16,
    },
}

#[derive(Clone, Copy)]
pub(super) enum Divided {
    Quotient,
    Remainder,
}

fn reciprocal(divisor: u64, most: u64) -> Reciprocal {
    if let Some(shifted) = shifted_reciprocal(divisor, most) {
        return shifted;
    }
    let bits = if u32::try_from(most).is_ok() { 32 } else { 64 };
    if let Some(multiplier) = exact_multiplier(divisor, most, bits) {
        return Reciprocal::High {
            multiplier,
            bits,
            by: 0,
        };
    }
    let by = u16::try_from(divisor.ilog2()).expect("a bit index fits u16");
    if let Some(multiplier) = exact_multiplier(divisor, most, bits + by) {
        return Reciprocal::High {
            multiplier,
            bits,
            by,
        };
    }
    // At this scale the excess is below d < 2^(by + 1), sufficient
    // for every dividend below 2^bits.
    let wide = (1u128 << (bits + by + 1)).div_ceil(u128::from(divisor));
    let multiplier = u64::try_from(wide - (1u128 << bits)).expect("low part of the reciprocal");
    Reciprocal::Averaged {
        multiplier,
        bits,
        by,
    }
}

fn exact_multiplier(divisor: u64, most: u64, by: u16) -> Option<u64> {
    let (divisor, most) = (u128::from(divisor), u128::from(most));
    let power = 1u128 << by;
    let multiplier = power.div_ceil(divisor);
    let excess = multiplier * divisor - power;
    if excess * most >= power {
        return None;
    }
    u64::try_from(multiplier).ok()
}

fn shifted_reciprocal(divisor: u64, most: u64) -> Option<Reciprocal> {
    // A non-power-of-two divisor leaves at least one unit of excess.
    let first = u16::try_from((64 - most.leading_zeros()).max(1)).expect("a bit index fits u16");
    for by in first..64 {
        if let Some(multiplier) = exact_multiplier(divisor, most, by) {
            multiplier.checked_mul(most)?;
            return Some(Reciprocal::Shifted { multiplier, by });
        }
    }
    None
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
            Self::High {
                multiplier,
                bits,
                by,
            } => {
                let high = high_product(b, value, multiplier, bits);
                shift_down(b, high, by)
            }
            Self::Averaged {
                multiplier,
                bits,
                by,
            } => {
                let high = high_product(b, value, multiplier, bits);
                // high <= value, so this average never overflows.
                let class = b.class(high);
                let difference = b.binary_at(class, Binary::Sub, value, high);
                let half = shift_down(b, difference, 1);
                let average = b.binary_at(class, Binary::Add, high, half);
                shift_down(b, average, by)
            }
        };
        b.convert(upto(most / divisor), quotient)
    }
}

fn shift_down(b: &mut Builder, value: ValueId, by: u16) -> ValueId {
    if by == 0 {
        return value;
    }
    b.shift(b.class(value), Direction::Down, value, by)
}

fn high_product(b: &mut Builder, value: ValueId, multiplier: u64, bits: u16) -> ValueId {
    match (bits, b.word().bits()) {
        (32, _) => {
            let multiplier = number(b, multiplier);
            let product = b.binary_at(upto(u64::MAX), Binary::Mul, value, multiplier);
            let high = shift_down(b, product, 32);
            b.convert(upto(u64::from(u32::MAX)), high)
        }
        (64, 64) => {
            let value = b.convert(Class::Word, value);
            let multiplier = b.constant(Class::Word, multiplier);
            let high = b.binary_at(Class::Word, Binary::MulHigh, value, multiplier);
            b.convert(upto(u64::MAX), high)
        }
        _ => high_product_of_halves(b, value, multiplier),
    }
}

fn high_product_of_halves(b: &mut Builder, value: ValueId, multiplier: u64) -> ValueId {
    let wide = upto(u64::MAX);
    let half = upto(u64::from(u32::MAX));
    let low = b.convert(half, value);
    let high = shift_down(b, value, 32);
    let right_low = number(b, multiplier & u64::from(u32::MAX));
    let right_high = number(b, multiplier >> 32);
    // A product of two halves plus one half still fits in 64 bits.
    let bottom = b.binary_at(wide, Binary::Mul, low, right_low);
    let bottom_carry = shift_down(b, bottom, 32);
    let back = b.binary_at(wide, Binary::Mul, high, right_low);
    let back = b.binary_at(wide, Binary::Add, back, bottom_carry);
    let back_low = b.convert(half, back);
    let back_high = shift_down(b, back, 32);
    let across = b.binary_at(wide, Binary::Mul, low, right_high);
    let across = b.binary_at(wide, Binary::Add, across, back_low);
    let carry = shift_down(b, across, 32);
    let top = b.binary_at(wide, Binary::Mul, high, right_high);
    let top = b.binary_at(wide, Binary::Add, top, back_high);
    b.binary_at(wide, Binary::Add, top, carry)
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
        if !self.constant_division {
            return false;
        }
        let source = rebuild.source();
        let class = source.class(result);
        let Some(divisor) = self.number(right) else {
            return false;
        };
        let left_class = source.class(left);
        let most = match left_class {
            Class::Word => self.word_bits.map(|bits| u64::MAX >> (64 - bits)),
            _ => left_class.facts().and_then(|facts| facts.high),
        };
        let Some(most) = most else {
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
            divided_constant(b, value, divisor, most, wanted)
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

fn divided_constant(
    b: &mut Builder,
    value: ValueId,
    divisor: u64,
    most: u64,
    wanted: Divided,
) -> ValueId {
    let class = upto(most);
    let value = if b.class(value).fits(class, b.word()) {
        value
    } else {
        b.convert(class, value)
    };
    // Above half a full word the quotient is a bit, and the rounded
    // reciprocal could need a scale of 2^128.
    let quotient = if divisor > u64::MAX / 2 {
        let divisor = number(b, divisor);
        let less = b.compare(Relation::Less, value, divisor);
        let bit = upto(1);
        let less = b.convert(bit, less);
        let one = b.constant(bit, 1);
        b.binary_at(bit, Binary::Xor, less, one)
    } else {
        reciprocal(divisor, most).quotient(b, value, divisor, most)
    };
    match wanted {
        Divided::Quotient => quotient,
        Divided::Remainder => {
            let divisor = number(b, divisor);
            let whole = b.binary_at(class, Binary::Mul, quotient, divisor);
            b.binary_at(class, Binary::Sub, value, whole)
        }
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
            Reciprocal::High {
                multiplier,
                bits,
                by,
            } => {
                let product = u128::from(value) * u128::from(multiplier);
                u64::try_from(product >> (bits + by)).expect("a high word")
            }
            Reciprocal::Averaged {
                multiplier,
                bits,
                by,
            } => {
                let product = u128::from(value) * u128::from(multiplier);
                let high = u64::try_from(product >> bits).expect("a high word");
                (high + ((value - high) >> 1)) >> by
            }
        }
    }

    #[test]
    fn divides_every_small_number() {
        for divisor in (3..=300u64).filter(|divisor| !divisor.is_power_of_two()) {
            for most in [1, 8, 80, 255, 1000, 65535] {
                let found = reciprocal(divisor, most);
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
                if divisor > most / 2 {
                    continue;
                }
                let found = reciprocal(divisor, most);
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
