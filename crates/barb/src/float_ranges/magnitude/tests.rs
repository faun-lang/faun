use super::{Fields, Layout, Magnitude, after};
use crate::float::{Float, Format, Operation};

/// A xorshift generator, so that a failure repeats.
struct Random(u64);

impl Random {
    const fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    /// A field near an edge of the format more often than not.
    fn field(&mut self, layout: Layout) -> u16 {
        let top = u64::from(layout.top);
        let bias = u64::try_from(layout.bias).expect("a positive bias");
        let field = match self.below(4) {
            0 => self.below(top + 1),
            1 => self.below(8),
            2 => top - self.below(8),
            _ => bias - 40 + self.below(80),
        };
        u16::try_from(field).expect("a field")
    }

    fn magnitude(&mut self, format: Format) -> Magnitude {
        let layout = Layout::of(format);
        let (a, b) = (self.field(layout), self.field(layout));
        let most = a.max(b);
        Magnitude {
            zero: self.below(3) == 0,
            fields: (self.below(8) != 0 && a.min(b) < layout.top).then(|| Fields {
                least: a.min(b),
                most: most.min(layout.top - 1),
            }),
            nonfinite: most == layout.top || self.below(8) == 0,
        }
    }

    /// A pattern of `magnitude`, of either sign.
    fn pattern(&mut self, format: Format, magnitude: Magnitude) -> Option<u64> {
        let layout = Layout::of(format);
        let sign = (self.below(2)) << (format.bits() - 1);
        let fraction = (1u64 << layout.mantissa) - 1;
        let infinity = u64::from(layout.top) << layout.mantissa;
        let mut kinds = Vec::new();
        if magnitude.zero {
            kinds.push(sign);
        }
        if magnitude.nonfinite {
            kinds.extend([sign | infinity, infinity | 1 << (layout.mantissa - 1)]);
        }
        let Some(fields) = magnitude
            .fields
            .filter(|_| kinds.is_empty() || self.below(2) == 0)
        else {
            let at = usize::try_from(self.below(u64::try_from(kinds.len().max(1)).expect("small")))
                .expect("small");
            return kinds.get(at).copied();
        };
        let field = u64::from(fields.least) + self.below(u64::from(fields.most - fields.least) + 1);
        let low = match self.below(3) {
            0 => 0,
            1 => fraction,
            _ => self.next() & fraction,
        };
        // A zero fraction with a zero field is a zero, not a subnormal.
        let low = if field == 0 { low.max(1) } else { low };
        Some(sign | field << layout.mantissa | low)
    }
}

fn includes(outer: Magnitude, inner: Magnitude) -> bool {
    let fields = match (outer.fields, inner.fields) {
        (_, None) => true,
        (None, Some(_)) => false,
        (Some(outer), Some(inner)) => outer.least <= inner.least && inner.most <= outer.most,
    };
    (outer.zero || !inner.zero) && (outer.nonfinite || !inner.nonfinite) && fields
}

/// Each operation, on operands of random magnitudes, returns a value of
/// the magnitude the rule says, as the host computes it.
#[test]
fn bounds_every_operation_by_the_hosts_arithmetic() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let operations = [
        Operation::Add,
        Operation::Sub,
        Operation::Mul,
        Operation::Div,
        Operation::Sqrt,
        Operation::Fma,
        Operation::MulSub,
        Operation::ProductError,
    ];
    for format in [Format::Binary32, Format::Binary64] {
        for operation in operations {
            let float = Float { operation, format };
            for _ in 0..40_000 {
                let operands: Vec<_> = (0..operation.arity())
                    .map(|_| random.magnitude(format))
                    .collect();
                let bound = after(operation, format, &operands);
                for _ in 0..8 {
                    let Some(patterns) = operands
                        .iter()
                        .map(|&magnitude| random.pattern(format, magnitude))
                        .collect::<Option<Vec<_>>>()
                    else {
                        break;
                    };
                    let result = Magnitude::of_pattern(format, float.calculate(&patterns));
                    assert!(
                        includes(bound, result),
                        "{float} of {patterns:x?} from {operands:?} is {result:?}, outside {bound:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn bounds_a_product_by_the_exponents_of_its_factors() {
    let format = Format::Binary64;
    let between = |least: f64, most: f64| {
        let a = Magnitude::of_pattern(format, least.to_bits());
        a.join(Magnitude::of_pattern(format, most.to_bits()))
    };
    let product = after(
        Operation::Mul,
        format,
        &[between(1.0, 3.0), between(4.0, 4.0)],
    );
    assert_eq!(product.describe(format), "[2^2, 2^6)");
    let zero = Magnitude::of_pattern(format, 0);
    let product = after(Operation::Mul, format, &[between(1.0, 3.0), zero]);
    assert_eq!(product.describe(format), "zero");
}

#[test]
fn bounds_a_difference_by_the_greater_where_it_dominates() {
    let format = Format::Binary64;
    let of = |value: f64| Magnitude::of_pattern(format, value.to_bits());
    let difference = after(Operation::Sub, format, &[of(1024.0), of(3.0)]);
    assert_eq!(difference.describe(format), "[2^9, 2^13)");
    let difference = after(Operation::Sub, format, &[of(3.0), of(2.0)]);
    assert_eq!(difference.describe(format), "zero or [2^-51, 2^4)");
}

#[test]
fn counts_an_infinity_or_the_nan_where_an_operation_can_make_one() {
    let format = Format::Binary64;
    let of = |value: f64| Magnitude::of_pattern(format, value.to_bits());
    let root = after(Operation::Sqrt, format, &[of(4.0)]);
    assert_eq!(root.describe(format), "[2^1, 2^3) or infinite or NaN");
    let quotient = after(Operation::Div, format, &[of(1.0), of(0.0)]);
    assert_eq!(quotient.describe(format), "infinite or NaN");
    let product = after(Operation::Mul, format, &[of(1.0e300), of(1.0e300)]);
    assert_eq!(product.describe(format), "infinite or NaN");
}

#[test]
fn narrows_to_fields_and_drops_zero_past_the_least() {
    let format = Format::Binary64;
    let any = Magnitude::any(format);
    let within = |least, most| any.within(format, least, most).describe(format);
    assert_eq!(within(0, 1053), "zero or subnormal or [2^-1022, 2^31)");
    assert_eq!(within(997, 1053), "[2^-26, 2^31)");
    assert_eq!(within(1, 2046), "[2^-1022, 2^1024)");
    assert_eq!(within(2047, 2047), "infinite or NaN");
}

#[test]
fn reads_patterns_of_both_signs() {
    let format = Format::Binary64;
    let one = 1.0f64.to_bits();
    let sign = 1 << 63;
    let magnitude = Magnitude::of_patterns(format, 0, one);
    assert_eq!(
        magnitude.describe(format),
        "zero or subnormal or [2^-1022, 2^1)"
    );
    let magnitude =
        Magnitude::of_patterns(format, sign | 2.0f64.to_bits(), sign | 4.0f64.to_bits());
    assert_eq!(magnitude.describe(format), "[2^1, 2^3)");
    assert_eq!(
        Magnitude::of_patterns(format, one, u64::MAX),
        Magnitude::any(format)
    );
}

#[test]
fn bounds_every_pattern_between_two() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    for format in [Format::Binary32, Format::Binary64] {
        let greatest = format.greatest();
        for _ in 0..20_000 {
            let mut ends = [random.next() & greatest, random.next() & greatest];
            if random.below(4) == 0 {
                ends[0] = random.below(4);
            }
            ends.sort_unstable();
            let [least, most] = ends;
            let bound = Magnitude::of_patterns(format, least, most);
            for pattern in [
                least,
                most,
                least + (most - least) / 2,
                least + random.below(most - least + 1),
            ] {
                let magnitude = Magnitude::of_pattern(format, pattern);
                assert!(
                    includes(bound, magnitude),
                    "{pattern:x} in {least:x}..{most:x}"
                );
            }
        }
    }
}

/// Dekker's product, as lowering computes it without a fused instruction:
/// each step rounded on its own, which is the point.
#[expect(clippy::suboptimal_flops, reason = "Dekker's product rounds each step")]
fn dekker(x: f64, y: f64) -> f64 {
    let split = |a: f64| {
        let c = 134_217_729.0 * a;
        let high = c - (c - a);
        (high, a - high)
    };
    let product = x * y;
    let ((xh, xl), (yh, yl)) = (split(x), split(y));
    (((xh * yh - product) + xh * yl) + xl * yh) + xl * yl
}

/// Wherever two magnitudes split exactly, Dekker's product of any floats
/// of them is the fused one, bit for bit.
#[test]
fn splits_exactly_only_where_dekkers_product_is_exact() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    let format = Format::Binary64;
    let mut proven = 0;
    for _ in 0..200_000 {
        let (x, y) = (random.magnitude(format), random.magnitude(format));
        if !x.splits_exactly(y) {
            continue;
        }
        proven += 1;
        for _ in 0..8 {
            let (Some(a), Some(b)) = (random.pattern(format, x), random.pattern(format, y)) else {
                break;
            };
            let (a, b) = (f64::from_bits(a), f64::from_bits(b));
            let fused = a.mul_add(b, -(a * b));
            assert_eq!(
                dekker(a, b).to_bits(),
                fused.to_bits(),
                "{a:e} * {b:e} from {x:?} and {y:?}"
            );
        }
    }
    assert!(proven > 1000, "only {proven} pairs split exactly");
}

#[test]
fn declines_a_split_past_the_range() {
    let format = Format::Binary64;
    let of = |value: f64| Magnitude::of_pattern(format, value.to_bits());
    assert!(of(3.0).splits_exactly(of(1e-3).join(Magnitude::ZERO)));
    assert!(Magnitude::ZERO.splits_exactly(of(1e200)));
    assert!(!Magnitude::ZERO.splits_exactly(of(1e300)));
    assert!(!of(1e300).splits_exactly(of(2.0)));
    assert!(!of(1e-300).splits_exactly(of(1e-20)));
    assert!(!of(3.0).splits_exactly(of(f64::MIN_POSITIVE / 4.0)));
    assert!(!of(3.0).splits_exactly(of(2.0).join(Magnitude::NONFINITE)));
}
