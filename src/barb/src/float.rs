//! IEEE 754 arithmetic on bit patterns, shared by every tier.
//!
//! A float is represented by its pattern, a number of 32 or 64 bits. Barb keeps
//! the pattern in the type that the frontend wrapped it in, and machine IR has
//! it as a number of that many bits. A target may keep it in a float register.
//!
//! The operations round to nearest, ties to even, with the default exception
//! handling of IEEE 754-2019. Rust's `f32` and `f64` do the same, and so does
//! SSE2 with the control word that a process starts with. The sign and payload
//! of a NaN aren't specified. A program can't tell two NaNs apart, so no pass
//! may depend on the pattern of one.

/// A binary interchange format of IEEE 754.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Format {
    Binary32,
    Binary64,
}

impl Format {
    #[must_use]
    pub const fn bits(self) -> u16 {
        match self {
            Self::Binary32 => 32,
            Self::Binary64 => 64,
        }
    }

    /// The largest number that is a pattern of the format.
    #[must_use]
    pub const fn greatest(self) -> u64 {
        match self {
            Self::Binary32 => 0xFFFF_FFFF,
            Self::Binary64 => u64::MAX,
        }
    }

    /// The sign bit of a pattern.
    #[must_use]
    pub const fn sign(self) -> u64 {
        1 << (self.bits() - 1)
    }

    /// The pattern of positive infinity, which is above the pattern of every
    /// positive finite value.
    #[must_use]
    pub const fn infinity(self) -> u64 {
        match self {
            Self::Binary32 => 0x7F80_0000,
            Self::Binary64 => 0x7FF0_0000_0000_0000,
        }
    }

    /// The pattern of `2^bits`. A pattern below it with a clear sign bit has an
    /// integer part below `2^bits`.
    #[must_use]
    pub fn power_of_two(self, bits: u16) -> u64 {
        match self {
            Self::Binary32 => (127 + u64::from(bits)) << 23,
            Self::Binary64 => (1023 + u64::from(bits)) << 52,
        }
    }

    /// Returns the pattern of the reciprocal of `pattern`, if both are normal
    /// powers of two.
    ///
    /// The reciprocal is then exact. Dividing by a value and multiplying by its
    /// reciprocal round the same real number, so they give the same result for
    /// every dividend, including zeros, infinities and NaNs. The largest power
    /// of two has an exact reciprocal too, but it is subnormal, and subnormal
    /// operands are slow on some processors.
    #[must_use]
    pub const fn reciprocal(self, pattern: u64) -> Option<u64> {
        let (fraction_bits, bias) = match self {
            Self::Binary32 => (23, 127),
            Self::Binary64 => (52, 1023),
        };
        let magnitude = pattern & !self.sign();
        let exponent = magnitude >> fraction_bits;
        if pattern > self.greatest()
            || magnitude & ((1 << fraction_bits) - 1) != 0
            || exponent == 0
            || exponent >= 2 * bias
        {
            return None;
        }
        Some(pattern & self.sign() | (2 * bias - exponent) << fraction_bits)
    }

    /// Rounds the value of `pattern` toward zero and returns its magnitude, if
    /// it is finite and fits in 64 bits.
    #[must_use]
    pub fn truncated(self, pattern: u64) -> Option<u64> {
        let magnitude = pattern & !self.sign() & self.greatest();
        if magnitude >= self.power_of_two(64) {
            return None;
        }
        let whole = match self {
            Self::Binary32 => f64::from(f32::from_bits(u32::try_from(magnitude).ok()?)).trunc(),
            Self::Binary64 => f64::from_bits(magnitude).trunc(),
        };
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            clippy::cast_sign_loss,
            reason = "a whole number below 2^64 converts exactly"
        )]
        Some(whole as u64)
    }

    /// Returns bounds on [`Self::truncated`] for the patterns in `patterns`, if
    /// they are all finite and have the same sign. For a fixed sign, a larger
    /// pattern has a larger magnitude.
    #[must_use]
    pub fn truncated_bounds(self, patterns: crate::Bounds) -> Option<crate::Bounds> {
        let high = patterns.high?;
        let side = |pattern: u64| pattern & self.sign() != 0;
        if patterns.is_nothing()
            || high > self.greatest()
            || side(patterns.low) != side(high)
            || high & !self.sign() >= self.infinity()
        {
            return None;
        }
        Some(crate::Bounds {
            low: self.truncated(patterns.low).unwrap_or(u64::MAX),
            high: self.truncated(high),
        })
    }
}

/// A correctly rounded operation that every format has.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Operation {
    Add,
    Sub,
    Mul,
    Div,
    Sqrt,
    /// `a * b + c`, rounded once.
    Fma,
    /// The rounding error of `a * b`. This is the exact product minus the
    /// rounded product, rounded once.
    ProductError,
    /// `a * b - c`, rounded once. Only machine lowering creates it, for a
    /// [`Self::ProductError`].
    MulSub,
    /// The value rounded to an integer. These are the roundToIntegral
    /// operations of the standard, which keep the sign of a zero.
    Integral(Rounding),
}

/// The direction in which to round to an integer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rounding {
    /// To the nearest integer, and to the even one for a tie.
    Even,
    /// Down, to the greatest integer that isn't above the value.
    Down,
    /// Up, to the least integer that isn't below the value.
    Up,
    /// Toward zero.
    Toward,
}

impl Rounding {
    const fn wide(self, value: f64) -> f64 {
        match self {
            Self::Even => value.round_ties_even(),
            Self::Down => value.floor(),
            Self::Up => value.ceil(),
            Self::Toward => value.trunc(),
        }
    }

    const fn narrow(self, value: f32) -> f32 {
        match self {
            Self::Even => value.round_ties_even(),
            Self::Down => value.floor(),
            Self::Up => value.ceil(),
            Self::Toward => value.trunc(),
        }
    }
}

impl Operation {
    /// The number of operands.
    #[must_use]
    pub const fn arity(self) -> usize {
        match self {
            Self::Sqrt | Self::Integral(_) => 1,
            Self::Add | Self::Sub | Self::Mul | Self::Div | Self::ProductError => 2,
            Self::Fma | Self::MulSub => 3,
        }
    }

    /// Returns whether the operation takes only a few instructions with a fused
    /// multiply-add, and many without one.
    #[must_use]
    pub const fn is_fused(self) -> bool {
        matches!(self, Self::Fma | Self::ProductError | Self::MulSub)
    }

    /// Returns whether the operation rounds to an integer. Some processors with
    /// floats have no instruction for it.
    #[must_use]
    pub const fn is_integral(self) -> bool {
        matches!(self, Self::Integral(_))
    }
}

/// An operation in one format.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Float {
    pub operation: Operation,
    pub format: Format,
}

impl Float {
    /// Returns bounds on the pattern of the result, if every operand and the
    /// result are nonnegative and finite.
    ///
    /// Such patterns have the same order as their values, and rounding keeps
    /// that order. For a subtraction or division, the lowest result comes from
    /// the highest second operand.
    pub(crate) fn nonnegative(self, args: &[crate::Bounds]) -> Option<crate::Bounds> {
        use Operation::{Add, Div, Integral, Mul, Sqrt, Sub};
        let infinity = match self.format {
            Format::Binary32 => u64::from(f32::INFINITY.to_bits()),
            Format::Binary64 => f64::INFINITY.to_bits(),
        };
        if args
            .iter()
            .any(|a| a.is_nothing() || a.high.is_none_or(|h| h >= infinity))
        {
            return None;
        }
        let (low, high) = match (self.operation, args) {
            (Add | Mul, [a, b]) => (
                self.calculate(&[a.low, b.low]),
                self.calculate(&[a.high?, b.high?]),
            ),
            (Sub, [a, b]) if a.low >= b.high? => (
                self.calculate(&[a.low, b.high?]),
                self.calculate(&[a.high?, b.low]),
            ),
            (Div, [a, b]) if b.low > 0 => (
                self.calculate(&[a.low, b.high?]),
                self.calculate(&[a.high?, b.low]),
            ),
            (Sqrt | Integral(_), [a]) => (self.calculate(&[a.low]), self.calculate(&[a.high?])),
            _ => return None,
        };
        (high < infinity).then_some(crate::Bounds {
            low,
            high: Some(high),
        })
    }

    /// Applies the operation to `patterns`. Bits above the format's width are
    /// ignored.
    ///
    /// # Panics
    ///
    /// If the number of patterns isn't [`Operation::arity`].
    #[must_use]
    pub fn calculate(self, patterns: &[u64]) -> u64 {
        assert_eq!(patterns.len(), self.operation.arity(), "a float's operands");
        match self.format {
            Format::Binary64 => self.operation.wide(patterns),
            Format::Binary32 => self.operation.narrow(patterns),
        }
    }
}

impl Operation {
    fn wide(self, patterns: &[u64]) -> u64 {
        let a = f64::from_bits(patterns[0]);
        let b = patterns.get(1).copied().map_or(0.0, f64::from_bits);
        let c = patterns.get(2).copied().map_or(0.0, f64::from_bits);
        match self {
            Self::Add => a + b,
            Self::Sub => a - b,
            Self::Mul => a * b,
            Self::Div => a / b,
            Self::Sqrt => a.sqrt(),
            Self::Fma => a.mul_add(b, c),
            Self::ProductError => a.mul_add(b, -(a * b)),
            Self::MulSub => a.mul_add(b, -c),
            Self::Integral(rounding) => rounding.wide(a),
        }
        .to_bits()
    }

    fn narrow(self, patterns: &[u64]) -> u64 {
        let narrow =
            |pattern: u64| f32::from_bits(u32::try_from(pattern & 0xFFFF_FFFF).expect("32 bits"));
        let a = narrow(patterns[0]);
        let b = patterns.get(1).copied().map_or(0.0, narrow);
        let c = patterns.get(2).copied().map_or(0.0, narrow);
        u64::from(
            match self {
                Self::Add => a + b,
                Self::Sub => a - b,
                Self::Mul => a * b,
                Self::Div => a / b,
                Self::Sqrt => a.sqrt(),
                Self::Fma => a.mul_add(b, c),
                Self::ProductError => a.mul_add(b, -(a * b)),
                Self::MulSub => a.mul_add(b, -c),
                Self::Integral(rounding) => rounding.narrow(a),
            }
            .to_bits(),
        )
    }
}

impl std::fmt::Display for Format {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Binary32 => "binary32",
            Self::Binary64 => "binary64",
        })
    }
}

impl std::fmt::Display for Float {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let format = self.format;
        let operation = match self.operation {
            Operation::Add => "add",
            Operation::Sub => "sub",
            Operation::Mul => "mul",
            Operation::Div => "div",
            Operation::Sqrt => "sqrt",
            Operation::Fma => "fma",
            Operation::ProductError => "product_error",
            Operation::MulSub => "mul_sub",
            Operation::Integral(Rounding::Even) => "round_even",
            Operation::Integral(Rounding::Down) => "floor",
            Operation::Integral(Rounding::Up) => "ceil",
            Operation::Integral(Rounding::Toward) => "truncate",
        };
        write!(f, "{format} {operation}")
    }
}

#[cfg(test)]
mod tests {
    use super::{Float, Format, Operation};

    #[test]
    fn pattern_intervals_exclude_negative_zero_and_nonfinite_values() {
        use crate::Bounds;
        for format in [Format::Binary32, Format::Binary64] {
            let sign = 1u64 << (format.bits() - 1);
            let infinity = match format {
                Format::Binary32 => u64::from(f32::INFINITY.to_bits()),
                Format::Binary64 => f64::INFINITY.to_bits(),
            };
            let sum = Float {
                operation: Operation::Add,
                format,
            };
            let zero = Bounds::at(0);
            let tiny = Bounds::at(1);
            for bits in [sign, sign + 1, infinity, infinity + 1, sign | infinity] {
                assert_eq!(sum.nonnegative(&[zero, Bounds::at(bits)]), None);
            }
            let largest = Bounds::at(infinity - 1);
            assert_eq!(sum.nonnegative(&[largest, largest]), None);
            assert_eq!(sum.nonnegative(&[tiny, tiny]), Some(Bounds::at(2)));
            let sub = Float {
                operation: Operation::Sub,
                format,
            };
            assert_eq!(sub.nonnegative(&[tiny, tiny]), Some(zero));
            assert_eq!(sub.nonnegative(&[zero, tiny]), None);
            let div = Float {
                operation: Operation::Div,
                format,
            };
            assert_eq!(div.nonnegative(&[tiny, zero.or(tiny)]), None);
        }
    }

    /// Patterns of every kind in a format: zeros, subnormals, the least and
    /// greatest normal values, values that round, infinities and NaNs.
    fn kinds(format: Format, fraction_bits: u16) -> Vec<u64> {
        let least = 1 << fraction_bits;
        let one = format.power_of_two(0);
        let infinity = format.infinity();
        [0, 1, 3, least - 1, least, least + 1, least + least / 2]
            .into_iter()
            .chain([one, one + 1, one + least / 2, one - 1])
            .chain([infinity - 1, infinity, infinity + 1])
            .flat_map(|magnitude| [magnitude, format.sign() | magnitude])
            .collect()
    }

    /// Dividing by a power of two gives the same result as multiplying by its
    /// reciprocal, for every power of two that has one. All NaNs count as
    /// equal.
    #[test]
    fn divides_by_a_power_of_two_as_its_reciprocal_multiplies() {
        for (format, fraction_bits, exponents) in [
            (Format::Binary32, 23, 1u64..254),
            (Format::Binary64, 52, 1u64..2046),
        ] {
            let [div, mul] =
                [Operation::Div, Operation::Mul].map(|operation| Float { operation, format });
            let nan = |pattern: u64| pattern & !format.sign() > format.infinity();
            let dividends = kinds(format, fraction_bits);
            for exponent in exponents {
                for sign in [0, format.sign()] {
                    let divisor = sign | exponent << fraction_bits;
                    let reciprocal = format.reciprocal(divisor).expect("a normal reciprocal");
                    assert_eq!(format.reciprocal(reciprocal), Some(divisor));
                    for &dividend in &dividends {
                        let quotient = div.calculate(&[dividend, divisor]);
                        let product = mul.calculate(&[dividend, reciprocal]);
                        assert!(
                            quotient == product || nan(quotient) && nan(product),
                            "{dividend:#x} over {divisor:#x} as {format}"
                        );
                    }
                }
            }
        }
    }

    /// A divisor has no reciprocal if it isn't a power of two, or if it is the
    /// largest power of two or a subnormal one.
    #[test]
    fn gives_no_reciprocal_that_is_inexact_or_not_normal() {
        let wide = Format::Binary64;
        let subnormal = f64::from_bits(1 << 51);
        for divisor in [0.0, -0.0, 3.0, 10.0, 0.1, 1.5, f64::MAX, f64::INFINITY]
            .into_iter()
            .chain([2f64.powi(1023), f64::from_bits(1), subnormal, f64::NAN])
        {
            assert_eq!(wide.reciprocal(divisor.to_bits()), None, "{divisor}");
        }
        let narrow = |value: f32| u64::from(value.to_bits());
        for divisor in [0.0, -0.0, 3.0, 0.1, f32::MAX, f32::INFINITY]
            .into_iter()
            .chain([2f32.powi(127), f32::from_bits(1), f32::NAN])
        {
            assert_eq!(
                Format::Binary32.reciprocal(narrow(divisor)),
                None,
                "{divisor}"
            );
        }
        assert_eq!(Format::Binary32.reciprocal(8.0f64.to_bits()), None);
        assert_eq!(wide.reciprocal(8.0f64.to_bits()), Some(0.125f64.to_bits()));
        assert_eq!(
            Format::Binary32.reciprocal(narrow(-0.25)),
            Some(narrow(-4.0))
        );
    }

    #[test]
    fn matches_host_float_rounding() {
        let add = Float {
            operation: Operation::Add,
            format: Format::Binary64,
        };
        assert_eq!(
            add.calculate(&[0.1f64.to_bits(), 0.2f64.to_bits()]),
            0.300_000_000_000_000_04f64.to_bits()
        );
        let sqrt = Float {
            operation: Operation::Sqrt,
            format: Format::Binary32,
        };
        assert_eq!(sqrt.calculate(&[2.0f32.to_bits().into()]), 0x3fb5_04f3);
        // `mul_add` rounds once, so `(1 + 2^-52)^2 - (1 + 2^-51)` is `2^-104`.
        let fma = Float {
            operation: Operation::Fma,
            format: Format::Binary64,
        };
        assert_eq!(
            fma.calculate(&[
                0x3ff0_0000_0000_0001,
                0x3ff0_0000_0000_0001,
                0xbff0_0000_0000_0002
            ]),
            0x3970_0000_0000_0000
        );
        // Bits above a binary32 pattern are not part of it.
        assert_eq!(
            sqrt.calculate(&[(1 << 40) | u64::from(4.0f32.to_bits())]),
            u64::from(2.0f32.to_bits())
        );
    }

    /// `(1 + 2^-52)^2` rounds to `1 + 2^-51`, so its error is `2^-104`.
    #[test]
    fn calculates_a_products_error() {
        let error = Float {
            operation: Operation::ProductError,
            format: Format::Binary64,
        };
        assert_eq!(
            error.calculate(&[0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001]),
            0x3970_0000_0000_0000
        );
    }

    #[test]
    fn truncates_within_a_word() {
        let narrow = Format::Binary32;
        assert_eq!(narrow.truncated(u64::from(2.75f32.to_bits())), Some(2));
        assert_eq!(narrow.truncated(u64::from((-2.75f32).to_bits())), Some(2));
        assert_eq!(narrow.truncated(u64::from((-0.0f32).to_bits())), Some(0));
        assert_eq!(narrow.truncated(u64::from(1.0e-40f32.to_bits())), Some(0));
        assert_eq!(narrow.truncated(narrow.power_of_two(63)), Some(1 << 63));
        assert_eq!(narrow.truncated(narrow.power_of_two(64)), None);
        assert_eq!(narrow.truncated(narrow.infinity()), None);
        let wide = Format::Binary64;
        assert_eq!(
            wide.truncated(wide.power_of_two(64) - 1),
            Some(u64::MAX - 2047)
        );
        assert_eq!(wide.truncated(0x7FF8_0000_0000_0000), None);
    }

    /// Bounds are known for a range of patterns with one sign. They aren't for
    /// a range that has both signs or an infinity.
    #[test]
    fn bounds_truncations_of_one_sign() {
        let narrow = Format::Binary32;
        let within = |low: f32, high: f32| crate::Bounds {
            low: u64::from(low.to_bits()),
            high: Some(u64::from(high.to_bits())),
        };
        assert_eq!(
            narrow.truncated_bounds(within(0.0, 255.0)),
            Some(crate::Bounds {
                low: 0,
                high: Some(255)
            })
        );
        assert_eq!(
            narrow.truncated_bounds(within(-1.5, -300.25)),
            Some(crate::Bounds {
                low: 1,
                high: Some(300)
            })
        );
        assert_eq!(narrow.truncated_bounds(within(0.0, -1.0)), None);
        assert_eq!(narrow.truncated_bounds(within(1.0, f32::INFINITY)), None);
        assert_eq!(
            narrow.truncated_bounds(within(1.0, 1.0e30)),
            Some(crate::Bounds { low: 1, high: None })
        );
    }
}
