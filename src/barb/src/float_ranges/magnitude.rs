//! The magnitudes that a float can have, and how each operation changes them.
//!
//! IEEE 754 operations round the exact result, and rounding never reverses the
//! order of two numbers. So each rule bounds the exact result between powers of
//! two and then rounds those bounds.

#[cfg(test)]
mod tests;

use crate::float::{Format, Operation};

/// A set of floats, described by magnitude. It says whether zero is in the set,
/// which exponent fields its nonzero finite values can have, and whether it has
/// infinities and NaN. Signs are ignored.
///
/// Exponent field 0 stands for the subnormals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Magnitude {
    zero: bool,
    fields: Option<Fields>,
    nonfinite: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fields {
    least: u16,
    most: u16,
}

/// Bounds on nonzero finite magnitudes, from `2^least` to `2^most`.
#[derive(Clone, Copy, Debug)]
struct Span {
    least: i32,
    most: i32,
}

#[derive(Clone, Copy, Debug)]
struct Layout {
    /// The exponent field of infinities and NaN.
    top: u16,
    bias: i32,
    mantissa: i32,
}

impl Layout {
    const fn of(format: Format) -> Self {
        match format {
            Format::Binary32 => Self {
                top: 0xff,
                bias: 127,
                mantissa: 23,
            },
            Format::Binary64 => Self {
                top: 0x7ff,
                bias: 1023,
                mantissa: 52,
            },
        }
    }

    /// The exponent of the smallest subnormal.
    const fn tiny(self) -> i32 {
        1 - self.bias - self.mantissa
    }

    /// Returns the exponent field of `2^exponent` after rounding. It is 0 for a
    /// subnormal, and `top` if the value overflows to infinity.
    fn field(self, exponent: i32) -> u16 {
        let field = (exponent + self.bias).clamp(0, i32::from(self.top));
        u16::try_from(field).expect("a field is clamped to the format's")
    }

    /// Returns the exponent of a power of two that divides every value of
    /// `span`.
    fn granule(self, span: Span) -> i32 {
        (span.least - self.mantissa).max(self.tiny())
    }
}

/// A magnitude split up for the rules below.
#[derive(Clone, Copy, Debug)]
struct Parts {
    zero: bool,
    span: Option<Span>,
    nonfinite: bool,
}

impl Magnitude {
    pub(crate) const NOTHING: Self = Self {
        zero: false,
        fields: None,
        nonfinite: false,
    };

    const ZERO: Self = Self {
        zero: true,
        ..Self::NOTHING
    };

    const NONFINITE: Self = Self {
        nonfinite: true,
        ..Self::NOTHING
    };

    /// The exponent field of infinities and NaN.
    pub(crate) const fn top(format: Format) -> u16 {
        Layout::of(format).top
    }

    pub(crate) fn field_of(format: Format, pattern: u64) -> u16 {
        let layout = Layout::of(format);
        let field = (pattern >> layout.mantissa) & u64::from(layout.top);
        u16::try_from(field).expect("a field is masked to the format's")
    }

    /// Returns the magnitude that includes every value of `format`.
    pub(crate) const fn any(format: Format) -> Self {
        Self {
            zero: true,
            fields: Some(Fields {
                least: 0,
                most: Layout::of(format).top - 1,
            }),
            nonfinite: true,
        }
    }

    pub(crate) fn of_pattern(format: Format, pattern: u64) -> Self {
        let layout = Layout::of(format);
        let pattern = pattern & format.greatest();
        let field = Self::field_of(format, pattern);
        let fraction = pattern & ((1 << layout.mantissa) - 1);
        if field == 0 && fraction == 0 {
            return Self::ZERO;
        }
        if field == layout.top {
            return Self::NONFINITE;
        }
        Self {
            fields: Some(Fields {
                least: field,
                most: field,
            }),
            ..Self::NOTHING
        }
    }

    /// Returns the magnitudes of the patterns from `least` to `most`. Patterns
    /// with the same sign are ordered by magnitude.
    pub(crate) fn of_patterns(format: Format, least: u64, most: u64) -> Self {
        let greatest = format.greatest();
        if least > most || most > greatest {
            return if least > most {
                Self::NOTHING
            } else {
                Self::any(format)
            };
        }
        let sign = (greatest >> 1) + 1;
        let top = Layout::of(format).top;
        let half = |least: u64, most: u64| {
            let fields = Fields {
                least: Self::field_of(format, least),
                most: Self::field_of(format, most).min(top - 1),
            };
            Self {
                zero: least == 0,
                fields: (most > 0 && fields.least < top).then_some(fields),
                nonfinite: Self::field_of(format, most) == top,
            }
        };
        let positive = (least < sign).then(|| half(least, most.min(sign - 1)));
        let negative = (most >= sign).then(|| half(least.max(sign) - sign, most - sign));
        [positive, negative]
            .into_iter()
            .flatten()
            .fold(Self::NOTHING, Self::join)
    }

    #[must_use]
    pub(crate) fn meet(self, other: Self) -> Self {
        let fields = self.fields.zip(other.fields).and_then(|(a, b)| {
            let fields = Fields {
                least: a.least.max(b.least),
                most: a.most.min(b.most),
            };
            (fields.least <= fields.most).then_some(fields)
        });
        Self {
            zero: self.zero && other.zero,
            fields,
            nonfinite: self.nonfinite && other.nonfinite,
        }
    }

    #[must_use]
    pub(crate) fn join(self, other: Self) -> Self {
        let fields = match (self.fields, other.fields) {
            (Some(a), Some(b)) => Some(Fields {
                least: a.least.min(b.least),
                most: a.most.max(b.most),
            }),
            (fields, None) | (None, fields) => fields,
        };
        Self {
            zero: self.zero || other.zero,
            fields,
            nonfinite: self.nonfinite || other.nonfinite,
        }
    }

    /// Keeps only the values whose exponent field is from `least` to `most`.
    /// The field of a zero is 0, and that of an infinity or NaN is the
    /// greatest.
    #[must_use]
    pub(crate) fn within(self, format: Format, least: u16, most: u16) -> Self {
        let top = Layout::of(format).top;
        let fields = self.fields.and_then(|fields| {
            let fields = Fields {
                least: fields.least.max(least),
                most: fields.most.min(most),
            };
            (fields.least <= fields.most).then_some(fields)
        });
        Self {
            zero: self.zero && least == 0,
            fields,
            nonfinite: self.nonfinite && least <= top && top <= most,
        }
    }

    /// Describes the magnitude in words, such as `zero or [2^-1, 2^57)`.
    pub(crate) fn describe(self, format: Format) -> String {
        let layout = Layout::of(format);
        let mut parts = Vec::new();
        if self.zero {
            parts.push("zero".to_owned());
        }
        if let Some(fields) = self.fields {
            if fields.least == 0 {
                parts.push("subnormal".to_owned());
            }
            if fields.most > 0 {
                let least = i32::from(fields.least.max(1)) - layout.bias;
                let most = i32::from(fields.most) - layout.bias + 1;
                parts.push(format!("[2^{least}, 2^{most})"));
            }
        }
        if self.nonfinite {
            parts.push("infinite or NaN".to_owned());
        }
        if parts.is_empty() {
            return "nothing".to_owned();
        }
        parts.join(" or ")
    }

    /// Returns whether Dekker's product gives the exact error of multiplying
    /// two binary64 numbers of these magnitudes.
    ///
    /// This is the test that `splits` makes for `F64.product_error`. Both
    /// numbers must be finite, normal and below `2^996`, with exponents that
    /// add up to between -970 and 1021. A zero factor is also fine, because the
    /// product and its error are both zero.
    #[must_use]
    pub(crate) fn splits_exactly(self, other: Self) -> bool {
        let normal = |fields: Option<Fields>| {
            fields.is_none_or(|fields| fields.least >= 1 && fields.most <= 2018)
        };
        let summed = match (self.fields, other.fields) {
            (Some(a), Some(b)) => a.least + b.least >= 1076 && a.most + b.most <= 3067,
            _ => true,
        };
        !self.nonfinite && !other.nonfinite && normal(self.fields) && normal(other.fields) && summed
    }

    fn parts(self, layout: Layout) -> Parts {
        let span = self.fields.map(|fields| Span {
            least: if fields.least == 0 {
                layout.tiny()
            } else {
                i32::from(fields.least) - layout.bias
            },
            most: i32::from(fields.most.max(1)) - layout.bias + 1,
        });
        Parts {
            zero: self.zero,
            span,
            nonfinite: self.nonfinite,
        }
    }

    const fn finite(self) -> Self {
        Self {
            nonfinite: false,
            ..self
        }
    }
}

/// Returns the magnitudes of exact results from `2^least` to `2^most` after
/// rounding.
fn rounded(layout: Layout, least: i32, most: i32) -> Magnitude {
    let tiny = layout.tiny();
    let fields = Fields {
        least: layout.field(least.max(tiny)),
        most: layout.field(most.max(tiny)),
    };
    Magnitude {
        zero: least < tiny,
        fields: (fields.least < layout.top).then(|| Fields {
            most: fields.most.min(layout.top - 1),
            ..fields
        }),
        nonfinite: fields.most == layout.top,
    }
}

/// Returns the possible results of `operation` on operands of these magnitudes.
pub(crate) fn after(operation: Operation, format: Format, operands: &[Magnitude]) -> Magnitude {
    match (operation, operands) {
        (Operation::Add | Operation::Sub, &[x, y]) => sum(format, x, y),
        (Operation::Mul, &[x, y]) => product(format, x, y),
        (Operation::Div, &[x, y]) => quotient(format, x, y),
        (Operation::Sqrt, &[x]) => root(format, x),
        (Operation::Integral(_), &[x]) => integral(format, x),
        (Operation::Fma | Operation::MulSub, &[x, y, z]) => fused(format, x, y, z),
        (Operation::ProductError, &[x, y]) => fused(format, x, y, product(format, x, y)),
        _ => panic!("{operation:?} takes {} operands", operation.arity()),
    }
}

fn sum(format: Format, x: Magnitude, y: Magnitude) -> Magnitude {
    let layout = Layout::of(format);
    let (a, b) = (x.parts(layout), y.parts(layout));
    let mut result = Magnitude::NOTHING;
    if a.nonfinite || b.nonfinite {
        result = result.join(Magnitude::NONFINITE);
    }
    if a.zero {
        result = result.join(y.finite());
    }
    if b.zero {
        result = result.join(x.finite());
    }
    if let (Some(a), Some(b)) = (a.span, b.span) {
        result = result.join(exact_sum(
            layout,
            a,
            b,
            layout.granule(a).min(layout.granule(b)),
        ));
    }
    result
}

/// Returns the possible sums and differences of nonzero values of two spans,
/// after rounding. All the values are multiples of `2^granule`.
fn exact_sum(layout: Layout, a: Span, b: Span, granule: i32) -> Magnitude {
    let most = a.most.max(b.most) + 1;
    // If one value is at least twice the other, their difference is at least
    // half of the greater one.
    if b.most < a.least {
        rounded(layout, a.least - 1, most)
    } else if a.most < b.least {
        rounded(layout, b.least - 1, most)
    } else {
        rounded(layout, granule, most).join(Magnitude::ZERO)
    }
}

fn product(format: Format, x: Magnitude, y: Magnitude) -> Magnitude {
    let layout = Layout::of(format);
    let (a, b) = (x.parts(layout), y.parts(layout));
    let mut result = Magnitude::NOTHING;
    if a.nonfinite || b.nonfinite {
        result = result.join(Magnitude::NONFINITE);
    }
    if (a.zero && (b.zero || b.span.is_some())) || (b.zero && a.span.is_some()) {
        result = result.join(Magnitude::ZERO);
    }
    if let (Some(a), Some(b)) = (a.span, b.span) {
        result = result.join(rounded(layout, a.least + b.least, a.most + b.most));
    }
    result
}

fn quotient(format: Format, x: Magnitude, y: Magnitude) -> Magnitude {
    let layout = Layout::of(format);
    let (a, b) = (x.parts(layout), y.parts(layout));
    let mut result = Magnitude::NOTHING;
    if a.nonfinite || b.zero || b.nonfinite {
        result = result.join(Magnitude::NONFINITE);
    }
    if (a.zero && (b.span.is_some() || b.nonfinite)) || (a.span.is_some() && b.nonfinite) {
        result = result.join(Magnitude::ZERO);
    }
    if let (Some(a), Some(b)) = (a.span, b.span) {
        result = result.join(rounded(layout, a.least - b.most, a.most - b.least));
    }
    result
}

fn root(format: Format, x: Magnitude) -> Magnitude {
    let layout = Layout::of(format);
    let a = x.parts(layout);
    let mut result = Magnitude::NOTHING;
    // The square root of a negative number is NaN.
    if a.nonfinite || a.span.is_some() {
        result = result.join(Magnitude::NONFINITE);
    }
    if a.zero {
        result = result.join(Magnitude::ZERO);
    }
    if let Some(a) = a.span {
        let least = a.least.div_euclid(2);
        let most = (a.most + 1).div_euclid(2);
        result = result.join(rounded(layout, least, most));
    }
    result
}

/// Rounds to an integer in any rounding mode. A value below one becomes zero or
/// one. Any other stays between the powers of two around it.
fn integral(format: Format, x: Magnitude) -> Magnitude {
    let layout = Layout::of(format);
    let a = x.parts(layout);
    let mut result = Magnitude::NOTHING;
    if a.nonfinite {
        result = result.join(Magnitude::NONFINITE);
    }
    if a.zero {
        result = result.join(Magnitude::ZERO);
    }
    if let Some(a) = a.span {
        if a.least < 0 {
            result = result.join(Magnitude::ZERO);
        }
        result = result.join(rounded(layout, a.least.max(0), a.most.max(0)));
    }
    result
}

/// Bounds `x * y + z`, rounded once, for operands of any sign.
fn fused(format: Format, x: Magnitude, y: Magnitude, z: Magnitude) -> Magnitude {
    let layout = Layout::of(format);
    let (left, right, addend) = (x.parts(layout), y.parts(layout), z.parts(layout));
    let mut result = Magnitude::NOTHING;
    if left.nonfinite || right.nonfinite || addend.nonfinite {
        result = result.join(Magnitude::NONFINITE);
    }
    if (left.zero && (right.zero || right.span.is_some())) || (right.zero && left.span.is_some()) {
        result = result.join(z.finite());
    }
    let (Some(left), Some(right)) = (left.span, right.span) else {
        return result;
    };
    let exact = Span {
        least: left.least + right.least,
        most: left.most + right.most,
    };
    if addend.zero {
        result = result.join(rounded(layout, exact.least, exact.most));
    }
    if let Some(addend) = addend.span {
        let granule = (layout.granule(left) + layout.granule(right)).min(layout.granule(addend));
        result = result.join(exact_sum(layout, exact, addend, granule));
    }
    result
}
