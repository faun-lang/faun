//! Replaces division by a constant with a multiplication.
//!
//! To divide by `d`, let `m` be `2^s / d` rounded up, and let `e` be
//! `m * d - 2^s`. Then `x / d == x * m >> s` for every `x` up to `most`, as
//! long as `e * most < 2^s`. For a dividend that uses all 32 or 64 bits, `m`
//! may need one bit more than that. The high product is then averaged with the
//! dividend before the shift, which can't overflow.
//!
//! A test of whether `x` is a multiple of an odd constant multiplies `x` by
//! the inverse of the constant, without computing a remainder.
//!
//! Some targets divide in a routine and have no cheap product. There, a
//! dividend known to be less than twice the divisor is divided by one
//! comparison.
//!
//! The quotient and the remainder are always exact, so each gets the narrowest
//! class that holds it. The target then doesn't have to mask them.

use super::{
    Binary, Bounds, Builder, Class, Direction, Op, Program, Relation, Simplify, ValueId, digits,
    rewrite,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reciprocal {
    /// The quotient is the product shifted right, and the product fits in a
    /// word.
    Shifted {
        multiplier: u64,
        by: u16,
    },
    High {
        multiplier: u64,
        bits: u16,
        by: u16,
    },
    /// The multiplier is `2^bits + multiplier`.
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

#[derive(Clone, Copy)]
struct DividendBound {
    most: u64,
    high_product_bits: u16,
}

fn reciprocal(divisor: u64, most: u64, high_product_bits: u16) -> Reciprocal {
    if let Some(shifted) = shifted_reciprocal(divisor, most) {
        return shifted;
    }
    let bits = if u32::try_from(most).is_ok() { 32 } else { 64 };
    let high_bits = if high_product_bits >= 64 { 64 } else { bits };
    if let Some(multiplier) = exact_multiplier(divisor, most, high_bits) {
        return Reciprocal::High {
            multiplier,
            bits: high_bits,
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
    // At this scale, the excess is below d < 2^(by + 1), which is small enough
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
    // If the divisor isn't a power of two, the excess is at least one, so
    // `2^by` must be greater than `most`.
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
                let class = b.class(high);
                // `high` is at most `value`, so neither the difference nor
                // the average overflows.
                let difference = b.binary_at(class, Binary::Sub, value, high);
                let half = shift_down(b, difference, 1);
                let average = b.binary_at(class, Binary::Add, high, half);
                shift_down(b, average, by)
            }
        };
        // The quotient is exact for every dividend up to `most`, so the
        // conversion drops no bits.
        b.fit_word(upto(most / divisor), quotient)
    }
}

fn shift_down(b: &mut Builder, value: ValueId, by: u16) -> ValueId {
    if by == 0 {
        return value;
    }
    let class = match b.class(value) {
        Class::Bounded(Bounds { low, high }) => Class::Bounded(Bounds {
            low: low >> by,
            high,
        }),
        class => class,
    };
    b.shift(class, Direction::Down, value, by)
}

fn high_product(b: &mut Builder, value: ValueId, multiplier: u64, bits: u16) -> ValueId {
    match (bits, b.word().bits()) {
        (32, _) => {
            let multiplier = number(b, multiplier);
            // Both factors are below 2^32, so the product never wraps.
            let product = b.binary_at(upto(u64::MAX), Binary::Mul, value, multiplier);
            let high = shift_down(b, product, 32);
            b.fit_word(upto(u64::from(u32::MAX)), high)
        }
        (64, 64) => {
            let value = b.convert(Class::Word, value);
            let multiplier = b.constant(Class::Word, multiplier);
            let high = b.binary_at(Class::Word, Binary::MulHigh, value, multiplier);
            b.convert(upto(u64::MAX), high)
        }
        _ => unreachable!("the target must have a cheap high product at this width"),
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

impl Simplify<'_> {
    pub(super) fn divided(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
        wanted: Divided,
    ) -> bool {
        if self.constant_division_bits == 0 {
            return self.software_division
                && self.subtracted_once(rebuild, b, left, right, result, wanted);
        }
        let source = rebuild.source();
        let class = source.class(result);
        let Some(divisor) = self.number(right) else {
            return false;
        };
        let Some(bound) = self.reciprocal_bound(source.class(left)) else {
            return false;
        };
        let is_scalar = matches!(class, Class::Bounded(_) | Class::Word);
        if divisor < 2 || divisor.is_power_of_two() || !is_scalar {
            return false;
        }
        let value = rebuild.value(left);
        let answer = if bound.most < divisor {
            match wanted {
                Divided::Quotient => number(b, 0),
                Divided::Remainder => value,
            }
        } else {
            divided_constant(b, value, divisor, bound, wanted)
        };
        let answer = if b.class(answer).fits(class, self.word) {
            answer
        } else {
            b.fit_word(class, answer)
        };
        rebuild.stands_for(result, answer);
        true
    }

    /// Divides a dividend that is less than twice the divisor with one
    /// comparison, for targets that divide in a routine.
    ///
    /// The quotient is zero or one, and the remainder is the dividend with the
    /// divisor subtracted at most once.
    fn subtracted_once(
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
        let Some((divisor, most)) = self.below_twice(source, left, right, class) else {
            return false;
        };
        let value = rebuild.value(left);
        let below = |b: &mut Builder| match wanted {
            Divided::Quotient => b.constant(class, 0),
            Divided::Remainder if b.class(value).fits(class, self.word) => value,
            Divided::Remainder => b.fit_word(class, value),
        };
        let answer = if most < divisor {
            below(b)
        } else {
            let divisor = number(b, divisor);
            let less = b.compare(Relation::Less, value, divisor);
            let past = |b: &mut Builder| match wanted {
                Divided::Quotient => b.constant(class, 1),
                Divided::Remainder => b.binary_at(class, Binary::Sub, value, divisor),
            };
            b.if_(
                less,
                &[class],
                |b| {
                    let answer = below(b);
                    b.yield_(&[answer]);
                },
                |b| {
                    let answer = past(b);
                    b.yield_(&[answer]);
                },
            )[0]
        };
        rebuild.stands_for(result, answer);
        true
    }

    /// Returns the divisor and the largest possible dividend, if the dividend
    /// is less than twice the divisor and the result is a machine number.
    fn below_twice(
        &self,
        source: &Program,
        left: ValueId,
        right: ValueId,
        class: Class,
    ) -> Option<(u64, u64)> {
        let divisor = self.number(right)?;
        let most = source.class(left).facts()?.high?;
        let is_scalar = matches!(class, Class::Bounded(_) | Class::Word);
        (divisor > 0 && most / 2 < divisor && is_scalar).then_some((divisor, most))
    }

    fn reciprocal_bound(&self, class: Class) -> Option<DividendBound> {
        let most = match class {
            Class::Word => u64::MAX >> (64 - self.word_bits?),
            _ => class.facts()?.high?,
        };
        let bits = most.bit_width();
        (bits <= u32::from(self.constant_division_bits)).then_some(DividendBound {
            most,
            high_product_bits: self.constant_division_bits,
        })
    }
}

fn divided_constant(
    b: &mut Builder,
    value: ValueId,
    divisor: u64,
    bound: DividendBound,
    wanted: Divided,
) -> ValueId {
    let most = bound.most;
    let class = upto(most);
    let value = if b.class(value).fits(class, b.word()) {
        value
    } else {
        b.convert(class, value)
    };
    // For such a large divisor, the quotient is zero or one. The reciprocal
    // could need a scale of 2^128.
    let quotient = if divisor > u64::MAX / 2 {
        let divisor = number(b, divisor);
        let less = b.compare(Relation::Less, value, divisor);
        let bit = upto(1);
        let less = b.convert(bit, less);
        let one = b.constant(bit, 1);
        b.binary_at(bit, Binary::Xor, less, one)
    } else {
        halved_quotient(b, value, divisor, bound)
    };
    match wanted {
        Divided::Quotient => quotient,
        Divided::Remainder => {
            let divided = number(b, divisor);
            let whole = b.binary_at(class, Binary::Mul, quotient, divided);
            let remainder = b.binary_at(class, Binary::Sub, value, whole);
            // The quotient is exact, so the remainder is below the divisor.
            b.fit_word(upto(divisor - 1), remainder)
        }
    }
}

/// Divides `value` by `divisor`.
///
/// A multiplier that needs an extra bit costs a difference, a sum and a shift
/// more. For an even divisor, that can often be avoided by dividing by its
/// factors of two first. For example, `x / 1000` becomes `(x >> 3) / 125`,
/// where the dividend is three bits shorter.
fn halved_quotient(b: &mut Builder, value: ValueId, divisor: u64, bound: DividendBound) -> ValueId {
    let DividendBound {
        most,
        high_product_bits,
    } = bound;
    let whole = reciprocal(divisor, most, high_product_bits);
    let zeros = u16::try_from(divisor.trailing_zeros()).expect("a bit index fits u16");
    let (odd, least) = (divisor >> zeros, most >> zeros);
    let halved = reciprocal(odd, least, high_product_bits);
    let averaged = |reciprocal| matches!(reciprocal, Reciprocal::Averaged { .. });
    if zeros == 0 || !averaged(whole) || averaged(halved) {
        return whole.quotient(b, value, divisor, most);
    }
    let shifted = shift_down(b, value, zeros);
    let shifted = b.fit_word(upto(least), shifted);
    halved.quotient(b, shifted, odd, least)
}

/// Returns the inverse of an odd `number` modulo `2^64`, which is also its
/// inverse modulo every smaller power of two.
///
/// It uses Newton's method, where each step doubles the number of correct
/// bits. An odd number is its own inverse modulo `2^3`, so five steps are
/// enough.
fn odd_inverse(number: u64) -> u64 {
    (0..5).fold(number, |inverse, _| {
        inverse.wrapping_mul(2u64.wrapping_sub(number.wrapping_mul(inverse)))
    })
}

impl Simplify<'_> {
    /// Replaces the test `x % c == 0`, for an odd constant `c`, with a
    /// multiplication and a comparison.
    ///
    /// Let `w` be the width of a word. Multiplying by the inverse of `c`
    /// modulo `2^w` maps each multiple `c * q` to `q`. It also maps different
    /// numbers to different results. So for `x` up to `most`, the product is
    /// at most `most / c` exactly if `x` is a multiple of `c`, because the
    /// multiples already take up all of those results.
    ///
    /// Nothing else may read the remainder, and `x` must fit in a word. An
    /// even divisor would need the product rotated. A power of two is tested
    /// with a mask instead.
    pub(super) fn divisible(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
    ) -> bool {
        if self.constant_division_bits == 0 {
            return false;
        }
        let source = rebuild.source();
        let tested = match (self.number(left), self.number(right)) {
            (_, Some(0)) => left,
            (Some(0), _) => right,
            _ => return false,
        };
        let Some((value, divisor)) = self.remainder_read(source, tested) else {
            return false;
        };
        let class = source.class(value);
        let bits = self.word.bits();
        let most = match class {
            Class::Word => u64::MAX >> (64 - bits),
            Class::Bounded(_) if class.fits(Class::Word, self.word) => {
                let Some(high) = class.facts().and_then(|facts| facts.high) else {
                    return false;
                };
                high
            }
            _ => return false,
        };
        if divisor % 2 == 0 || divisor == 1 || divisor > most {
            return false;
        }
        let inverse = odd_inverse(divisor) & (u64::MAX >> (64 - bits));
        let value = b.convert(Class::Word, rebuild.value(value));
        let inverse = b.constant(Class::Word, inverse);
        let product = b.binary_at(Class::Word, Binary::Mul, value, inverse);
        let limit = b.constant(Class::Word, most / divisor + 1);
        let divisible = b.compare(Relation::Less, product, limit);
        rebuild.stands_for(result, divisible);
        true
    }

    /// Matches a remainder by a constant, and returns the dividend and the
    /// divisor.
    ///
    /// `tested` may also be a conversion of the remainder to a class that
    /// holds it. Nothing else may read either value.
    fn remainder_read(&self, source: &Program, tested: ValueId) -> Option<(ValueId, u64)> {
        let mut remainder = tested;
        let mut holds = Class::Word;
        if let Some(Op::Convert { value }) = self.wrote.op(tested) {
            (self.uses[tested.index()] == 1).then_some(())?;
            holds = source.class(tested);
            remainder = value;
        }
        let Op::Binary {
            op: Binary::Mod,
            left,
            right,
        } = self.wrote.op(remainder)?
        else {
            return None;
        };
        let divisor = self.number(right)?;
        let scalar = matches!(source.class(remainder), Class::Word | Class::Bounded(_));
        let kept = upto(divisor.checked_sub(1)?).fits(holds, self.word);
        (self.uses[remainder.index()] == 1 && scalar && kept).then_some((left, divisor))
    }

    /// Returns the first power of two above every number in `class`, if
    /// naturals below it are immediate on this target.
    ///
    /// If they aren't, the test against the limit costs more than dividing
    /// naturals. On wasm32 it made the `cell-split` probe use 18% more fuel.
    fn immediate_limit(&self, class: Class) -> Option<u64> {
        let limit = class
            .facts()?
            .high?
            .checked_add(1)?
            .checked_next_power_of_two()?;
        (limit <= crate::ir::natural::half(self.word.bits())).then_some(limit)
    }

    /// Divides a bounded number by a natural of unknown size without dividing
    /// naturals.
    ///
    /// If the divisor is larger than any possible dividend, the quotient is
    /// zero and the remainder is the dividend. Any other divisor is a machine
    /// number. The divisor is compared with a power of two, which legalization
    /// can test directly on an immediate natural.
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

    /// Computes `x * y / 2^64`, for numbers of up to 64 bits, as the high half
    /// of their product.
    pub(super) fn high_half(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        product: ValueId,
        divisor: ValueId,
        result: ValueId,
    ) -> bool {
        let word_bits = self.word.bits();
        let Some(Op::Binary {
            op: Binary::Mul,
            left,
            right,
        }) = self.wrote.op(product)
        else {
            return false;
        };
        let source = rebuild.source();
        if source.class(result) != Class::Natural || self.kept(source, divisor) != Some(64) {
            return false;
        }
        let Some((x, y)) = self
            .small_word(rebuild, left)
            .zip(self.small_word(rebuild, right))
        else {
            return false;
        };
        let high = if word_bits == 64 {
            let [x, y] = [x, y].map(|value| b.convert(Class::Word, value));
            let high = b.binary_at(Class::Word, Binary::MulHigh, x, y);
            b.convert(Class::fixed(64), high)
        } else {
            digits::high_of_halves(b, x, y)
        };
        self.small[result.index()] = Some(high);
        rebuild.stands_for(result, b.convert(Class::Natural, high));
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::evaluate::{Config, Outcome, RejectHost, evaluate};
    use crate::ir::{FunctionId, Layout, Optimization, split_tests, validate};
    use num_bigint::BigUint;

    /// Builds a 64-bit program whose entry is `build` with one parameter of
    /// `class`. It is simplified as after legalization, for a target with a
    /// cheap high product.
    fn legalized(class: Class, build: impl FnOnce(&mut Builder, ValueId)) -> Program {
        let (mut p, main) = Program::new_with_params("main", &[("x", class)]);
        p.bind_layout(Layout { word_bits: 64 }).unwrap();
        p.define(main, |b, args| build(b, args[0]));
        let simplified = super::super::simplify(
            &p,
            Optimization::Legalized {
                constant_division_bits: 64,
                software_division: false,
            },
        );
        validate(&simplified).expect("a sound program");
        simplified
    }

    fn answer(p: &Program, x: u64) -> u64 {
        let config = Config {
            word_bits: 64,
            ..Config::default()
        };
        let evaluation = evaluate(p, p.entry(), &[BigUint::from(x)], config, &mut RejectHost);
        let Outcome::Returned(values) = evaluation.expect("it runs").outcome else {
            panic!("it returns");
        };
        u64::try_from(&values[0]).expect("a word")
    }

    /// Returns the classes of the conversions in `p` that are narrower than a
    /// word and can drop bits.
    fn masks(p: &Program) -> Vec<Class> {
        let facts = crate::ir::ValueFacts::of(p);
        let body = p.function(p.entry()).body().expect("a body");
        p.walk_within(body)
            .filter(|&(op, results)| {
                matches!(op, Op::Convert { .. }) && !facts.is_lossless(results[0])
            })
            .map(|(_, results)| p.class(results[0]))
            .filter(|class| class.width().is_some_and(|bits| bits < 64))
            .collect()
    }

    /// Converting an exact quotient or remainder to its range drops no bits. A
    /// conversion to a narrower class still does.
    #[test]
    fn division_by_a_constant_leaves_no_mask_it_proved() {
        let prime = 1_000_000_007;
        let most = (prime - 1) * (prime - 1);
        let p = legalized(upto(most), |b, x| {
            let divisor = number(b, prime);
            let remainder = b.binary_at(upto(most), Binary::Mod, x, divisor);
            let remainder = b.convert(upto(prime - 1), remainder);
            let quotient = b.binary_at(upto(most), Binary::Div, x, divisor);
            let low = b.convert(Class::fixed(8), quotient);
            let [remainder, low] = [remainder, low].map(|v| b.convert(Class::Word, v));
            let sum = b.binary_at(Class::Word, Binary::Add, remainder, low);
            b.ret(&[sum]);
        });
        assert!(
            !p.walk_within(p.function(p.entry()).body().unwrap())
                .any(|(op, _)| matches!(
                    op,
                    Op::Binary {
                        op: Binary::Mod | Binary::Div,
                        ..
                    }
                ))
        );
        assert_eq!(masks(&p), [Class::fixed(8)]);
        for x in [
            0,
            1,
            prime - 1,
            prime,
            prime + 1,
            255 * prime,
            256 * prime,
            most,
        ] {
            assert_eq!(answer(&p, x), x % prime + (x / prime) % 256, "{x}");
        }
    }

    /// Halving the dividend also halves its lower bound. Here the bound of one
    /// becomes zero.
    #[test]
    fn halving_a_dividend_lowers_its_least() {
        let class = Class::Bounded(Bounds {
            low: 1,
            high: Some(u64::MAX),
        });
        let p = legalized(class, |b, x| {
            let divisor = number(b, 14);
            let quotient = b.binary_at(upto(u64::MAX), Binary::Div, x, divisor);
            let quotient = b.convert(Class::Word, quotient);
            b.ret(&[quotient]);
        });
        for x in [1, 13, 14, 27, 28, u64::MAX] {
            assert_eq!(answer(&p, x), x / 14, "{x}");
        }
        let halved = p
            .walk_within(p.function(p.entry()).body().expect("a body"))
            .find(|(op, _)| matches!(op, Op::Shift { .. }))
            .map(|(_, results)| p.class(results[0]))
            .expect("the dividend is halved");
        assert_eq!(halved.facts().expect("a number").low, 0);
    }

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

    fn count(p: &Program, expected: impl Fn(&Op) -> bool) -> usize {
        let body = p.function(p.entry()).body().expect("a body");
        p.walk_within(body).filter(|(op, _)| expected(op)).count()
    }

    /// Builds `x / divisor + x % divisor`.
    fn divided_word(divisor: u64) -> Program {
        legalized(Class::Word, |b, x| {
            let divisor = b.constant(Class::Word, divisor);
            let quotient = b.binary_at(Class::Word, Binary::Div, x, divisor);
            let remainder = b.binary_at(Class::Word, Binary::Mod, x, divisor);
            let sum = b.binary_at(Class::Word, Binary::Add, quotient, remainder);
            b.ret(&[sum]);
        })
    }

    fn averages(p: &Program) -> bool {
        count(p, |op| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Add,
                    ..
                }
            )
        }) > 1
    }

    /// Dividing a word by 1000 needs a multiplier of 65 bits, and so an
    /// average. Dividing by 8 first leaves a dividend of 61 bits, for which
    /// 125 only needs 64 bits.
    #[test]
    fn an_even_divisor_halves_the_dividend_where_that_saves_an_average() {
        let p = divided_word(1000);
        assert!(!averages(&p), "{p:?}");
        for x in [0, 7, 999, 1000, 1001, 7999, 8000, u64::MAX - 1000, u64::MAX] {
            assert_eq!(answer(&p, x), x / 1000 + x % 1000, "{x}");
        }
    }

    #[test]
    fn an_odd_divisor_keeps_its_average() {
        let p = divided_word(7);
        assert!(averages(&p), "{p:?}");
        for x in [0, 6, 7, 8, u64::MAX - 7, u64::MAX] {
            assert_eq!(answer(&p, x), x / 7 + x % 7, "{x}");
        }
    }

    /// Builds `x % divisor == 0`, with the remainder converted to `held`
    /// first.
    fn multiple(class: Class, divisor: u64, held: Class) -> Program {
        legalized(class, |b, x| {
            let divisor = b.constant(class, divisor);
            let remainder = b.binary_at(class, Binary::Mod, x, divisor);
            let remainder = b.convert(held, remainder);
            let zero = b.constant(held, 0);
            let multiple = b.compare(Relation::Equal, remainder, zero);
            b.ret(&[multiple]);
        })
    }

    /// Returns whether `p` still compares a remainder with zero.
    fn divides(p: &Program) -> bool {
        count(p, |op| {
            matches!(
                op,
                Op::Compare {
                    relation: Relation::Equal,
                    ..
                }
            )
        }) > 0
    }

    #[test]
    fn a_multiple_of_an_odd_number_is_tested_by_its_inverse() {
        let thousand = upto(999);
        for (class, divisor, held, most) in [
            (thousand, 3, upto(2), 999),
            (thousand, 3, Class::fixed(8), 999),
            (thousand, 999, Class::Word, 999),
            (Class::Word, 3, Class::Word, u64::MAX),
            (Class::Word, 1_000_000_007, Class::Word, u64::MAX),
            (Class::Word, u64::MAX, Class::Word, u64::MAX),
        ] {
            let p = multiple(class, divisor, held);
            assert!(!divides(&p), "{divisor}: {p:?}");
            let near = |x: u64| [x.saturating_sub(1), x, x.saturating_add(1)];
            let last = most / divisor * divisor;
            for x in [0, 1, divisor, divisor.saturating_mul(2), last, most]
                .into_iter()
                .flat_map(near)
                .filter(|&x| x <= most)
            {
                assert_eq!(
                    answer(&p, x),
                    u64::from(x % divisor == 0),
                    "{x} % {divisor}"
                );
            }
        }
    }

    /// The remainder stays for an even divisor, for a power of two, which is a
    /// mask already, and for a conversion that drops the remainder's top bit.
    #[test]
    fn other_multiples_keep_their_remainders() {
        for (divisor, held) in [
            (6, Class::Word),
            (1000, Class::Word),
            (8, Class::Word),
            (7, Class::fixed(2)),
        ] {
            let p = multiple(upto(999), divisor, held);
            assert!(divides(&p), "{divisor}: {p:?}");
            for x in [0, 1, 6, 7, 8, 14, 16, 999] {
                let kept = held
                    .facts()
                    .and_then(|facts| facts.high)
                    .unwrap_or(u64::MAX);
                let remainder = (x % divisor) & kept;
                assert_eq!(answer(&p, x), u64::from(remainder == 0), "{x} % {divisor}");
            }
        }
    }

    /// Builds the low 64 bits of `x * y / divisor`, lowered for a word of
    /// `word_bits`.
    fn divided_product(
        params: [Class; 2],
        divisor: &BigUint,
        word_bits: u16,
    ) -> (Program, FunctionId) {
        let (mut p, test) = split_tests::program(&params, &[Class::fixed(64)], |b, args| {
            let [x, y] = [args[0], args[1]].map(|value| b.convert(Class::Natural, value));
            let product = b.binary(Binary::Mul, x, y);
            let divisor = b.natural(divisor);
            let quotient = b.binary(Binary::Div, product, divisor);
            vec![b.convert(Class::fixed(64), quotient)]
        });
        p.bind_word(crate::ir::WordWidth::new(word_bits)).unwrap();
        let simplified = super::super::simplify(&p, Optimization::Lowered);
        validate(&simplified).expect("a sound program");
        (simplified, test)
    }

    fn divides_naturals(p: &Program, test: FunctionId) -> bool {
        let body = p.function(test).body().expect("a body");
        p.walk_within(body).any(|(op, results)| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Div,
                    ..
                }
            ) && p.class(results[0]) == Class::Natural
        })
    }

    #[test]
    fn a_product_divided_by_two_to_the_64_is_its_high_half() {
        let whole = Class::fixed(64);
        let divisor = BigUint::from(1u8) << 64usize;
        for (params, bits) in [
            ([whole, whole], [64, 64]),
            ([whole, Class::fixed(40)], [64, 40]),
        ] {
            let cases: Vec<_> = split_tests::pairs(bits[0], bits[1])
                .into_iter()
                .map(|(x, y)| vec![x, y])
                .collect();
            for word_bits in [16, 32, 64] {
                let (p, test) = divided_product(params, &divisor, word_bits);
                assert!(!divides_naturals(&p, test), "{word_bits}: {p:?}");
                for case in &cases {
                    let expected = (&case[0] * &case[1]) >> 64usize;
                    let answered = split_tests::run(&p, test, case, word_bits);
                    assert_eq!(answered, [expected], "{word_bits}: {case:?}");
                }
                if word_bits < 64 {
                    let signature = split_tests::Signature {
                        params: &params,
                        results: &[whole],
                    };
                    split_tests::same_at(word_bits, &p, test, signature, &cases);
                }
            }
        }
    }

    /// A natural operand can be longer than 64 bits, and a divisor other than
    /// 2^64 needs other bits of the product.
    #[test]
    fn other_quotients_of_products_stay_natural() {
        let whole = Class::fixed(64);
        let one = BigUint::from(1u8);
        for (params, divisor) in [
            ([whole, Class::Natural], &one << 64usize),
            ([Class::Natural, whole], &one << 64usize),
            ([whole, whole], &one << 63usize),
            ([whole, whole], &one << 65usize),
            ([whole, whole], (&one << 64usize) + 1u8),
        ] {
            for word_bits in [16, 32, 64] {
                let (p, test) = divided_product(params, &divisor, word_bits);
                assert!(divides_naturals(&p, test), "{word_bits}: {p:?}");
            }
        }
    }

    #[test]
    fn divides_every_small_number() {
        for divisor in (3..=300u64).filter(|divisor| !divisor.is_power_of_two()) {
            for most in [1, 8, 80, 255, 1000, 65535] {
                let found = reciprocal(divisor, most, 64);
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
                let found = reciprocal(divisor, most, 64);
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

    #[test]
    fn native_high_product_can_avoid_a_narrow_correction() {
        let most = u64::from(u32::MAX);
        assert!(matches!(
            reciprocal(7, most, 64),
            Reciprocal::High {
                bits: 64,
                by: 0,
                ..
            }
        ));
        assert!(matches!(
            reciprocal(7, most, 32),
            Reciprocal::Averaged { bits: 32, .. }
        ));
    }
}
