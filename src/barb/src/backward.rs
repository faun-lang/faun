//! Narrows the operands of an operation from a bound on its result.
//!
//! A guard narrows the values it compares. If `n >= 2.pow(high)` holds, the
//! power is at most `n`, so `high <= log2(n)`. If a quotient is below `k`, its
//! dividend is below `k` times the divisor. The solver only relates two values
//! by which is smaller. This module uses intervals to narrow the operands of an
//! operation whose result was narrowed ([ranges](../../../docs/ranges.md)).
//!
//! Each rule takes the result `r = a op b` with its interval, and the intervals
//! of `a` and `b`. It returns an interval for each operand. The interval must
//! contain every operand value that can give a result in `result_bounds`. If it
//! were too narrow, the compiler could choose a word that overflows. It may be
//! wider than necessary.

use super::facts::Operation;
use crate::Bounds;

/// Returns the bounds from `low` to `high`, or `NOTHING` if `high < low`. A
/// `high` that doesn't fit in a `u64` becomes no upper bound.
fn between(low: u128, high: Option<u128>) -> Bounds {
    let bounds = Bounds {
        low: u64::try_from(low).unwrap_or(u64::MAX),
        high: high.and_then(|high| u64::try_from(high).ok()),
    };
    if bounds.is_nothing() || high.is_some_and(|high| high < low) {
        Bounds::NOTHING
    } else {
        bounds
    }
}

fn high(bounds: Bounds) -> Option<u128> {
    bounds.high.map(u128::from)
}

fn low(bounds: Bounds) -> u128 {
    u128::from(bounds.low)
}

/// Returns the interval from the least to the greatest number in `least..=most`
/// whose remainder by `m` is in `rl..=rh`.
fn residues(least: u128, most: Option<u128>, m: u128, rl: u128, rh: Option<u128>) -> Bounds {
    let rh = rh.map_or(m - 1, |rh| rh.min(m - 1));
    if rl > rh {
        return Bounds::NOTHING;
    }
    let (q, r) = (least / m, least % m);
    let low = if r < rl {
        q * m + rl
    } else if r > rh {
        (q + 1) * m + rl
    } else {
        least
    };
    let high = most.and_then(|most| {
        let (q, r) = (most / m, most % m);
        if r > rh {
            Some(q * m + rh)
        } else if r < rl {
            q.checked_sub(1).map(|q| q * m + rh)
        } else {
            Some(most)
        }
    });
    if most.is_some() && high.is_none_or(|high| high < low) {
        return Bounds::NOTHING;
    }
    between(low, high)
}

/// The greatest `e` with `base^e <= n`, for `base >= 2`.
const fn log_floor(base: u128, n: u128) -> u128 {
    let (mut power, mut exponent) = (1u128, 0u128);
    while let Some(next) = power.checked_mul(base) {
        if next > n {
            break;
        }
        power = next;
        exponent += 1;
    }
    exponent
}

/// The least `e` with `base^e >= n`, for `base >= 2`.
const fn log_ceiling(base: u128, n: u128) -> u128 {
    let (mut power, mut exponent) = (1u128, 0u128);
    while power < n {
        match power.checked_mul(base) {
            Some(next) => power = next,
            None => return exponent + 1,
        }
        exponent += 1;
    }
    exponent
}

/// Returns the bounds of a number whose square is in `square`, rounded inward.
///
/// This holds only for a square. In `x * y`, equal intervals for `x` and `y`
/// don't make the two values equal.
pub(super) fn square_root(square: Bounds) -> Bounds {
    let floor = square.low.isqrt();
    Bounds {
        low: floor + u64::from(floor * floor < square.low),
        high: square.high.map(u64::isqrt),
    }
}

pub(super) struct OperandBounds {
    pub first: Bounds,
    pub second: Bounds,
}

impl OperandBounds {
    const fn new(first: Bounds, second: Bounds) -> Self {
        Self { first, second }
    }
}

/// Returns intervals for `a` and `b`, given that `a op b` is in
/// `result_bounds`. Returns nothing if there is no rule for `op`.
#[expect(
    clippy::too_many_lines,
    reason = "one rule for each operation, each short"
)]
pub(super) fn operands(
    op: Operation,
    result_bounds: Bounds,
    a: Bounds,
    b: Bounds,
) -> Option<OperandBounds> {
    if result_bounds.is_nothing() || a.is_nothing() || b.is_nothing() {
        return None;
    }
    let (rl, rh) = (low(result_bounds), high(result_bounds));
    match op {
        // `r = a + b`: `a = r - b`.
        Operation::Add => Some(OperandBounds::new(
            between(
                rl.saturating_sub(high(b).unwrap_or(u128::MAX)),
                rh.map(|rh| rh.saturating_sub(low(b))),
            ),
            between(
                rl.saturating_sub(high(a).unwrap_or(u128::MAX)),
                rh.map(|rh| rh.saturating_sub(low(a))),
            ),
        )),
        // `r = max(a - b, 0)`, so `a <= r + b` and `b >= a - r`. If `r >= 1`,
        // then `a = r + b` exactly.
        Operation::Monus => {
            let a_high = rh.zip(high(b)).map(|(rh, bh)| rh + bh);
            let b_low = low(a).saturating_sub(rh.unwrap_or(u128::MAX));
            if rl >= 1 {
                Some(OperandBounds::new(
                    between(rl + low(b), a_high),
                    between(b_low, high(a).map(|ah| ah.saturating_sub(rl))),
                ))
            } else {
                Some(OperandBounds::new(between(0, a_high), between(b_low, None)))
            }
        }
        // `r = a * b`. If `r >= 1`, neither factor is zero. If one factor is at
        // least `m`, the other is at most `r / m`. If one is at most `m`, the
        // other is at least `r / m`, rounded up.
        Operation::Mul => {
            let side = |other: Bounds| -> Bounds {
                let least = if rl >= 1 {
                    high(other).map_or(1, |most| {
                        if most == 0 {
                            u128::MAX
                        } else {
                            rl.div_ceil(most).max(1)
                        }
                    })
                } else {
                    0
                };
                let most = (other.low >= 1)
                    .then(|| rh.map(|rh| rh / low(other)))
                    .flatten();
                between(least, most)
            };
            Some(OperandBounds::new(side(b), side(a)))
        }
        // `r = a / b`, which is zero if `b` is zero. If `b >= 1`, then
        // `r * b <= a < (r + 1) * b`.
        Operation::Div => {
            let b_least = u128::from(rl >= 1);
            if b.low == 0 && rl == 0 {
                return Some(OperandBounds::new(Bounds::ANY, Bounds::ANY));
            }
            let a_least = rl.saturating_mul(low(b).max(b_least));
            let a_most = rh
                .zip(high(b))
                .and_then(|(rh, bh)| (rh + 1).checked_mul(bh))
                .map(|most| most - 1);
            // If `b` can be zero, a quotient of zero says nothing about `a`. A
            // quotient of at least one shows that `b` isn't zero.
            let a_most = if b.low == 0 && rl == 0 { None } else { a_most };
            let b_most = if rl >= 1 {
                high(a).map(|ah| ah / rl)
            } else {
                None
            };
            Some(OperandBounds::new(
                between(a_least, a_most),
                between(b_least, b_most),
            ))
        }
        // `r = a % b`, which is `a` if `b` is zero. So `r <= a`, and `r < b` if
        // `b >= 1`. If `b` is a known `m`, the bounds of `a` can move inward to
        // numbers whose remainder is in the bounds of `r`. For example,
        // `n % 8 < 7` and `n <= 63` give `n <= 62`.
        Operation::Mod => {
            let b_least = if b.low >= 1 { rl + 1 } else { 0 };
            let a_bounds = match high(b) {
                Some(m) if m == low(b) && m >= 1 => residues(low(a), high(a), m, rl, rh),
                _ => between(rl, None),
            };
            Some(OperandBounds::new(a_bounds, between(b_least, None)))
        }
        // `a & b` is at most each operand, and `a | b` is at least each
        // operand.
        Operation::And => Some(OperandBounds::new(between(rl, None), between(rl, None))),
        Operation::Or => Some(OperandBounds::new(between(0, rh), between(0, rh))),
        // `r = a ^ b`. If `a >= 2`, the power grows with `b`, so `b` is between
        // two logarithms of the bounds of `r`: the lower one uses the greatest
        // `a`, and the upper one uses the least. If `b >= 1`, then `a <= r`.
        Operation::Pow => {
            let exponent = if a.low >= 2 {
                let most = rh.map(|rh| log_floor(low(a), rh));
                let least = high(a).map_or(0, |ah| if rl <= 1 { 0 } else { log_ceiling(ah, rl) });
                between(least, most)
            } else {
                Bounds::ANY
            };
            let base = if b.low >= 1 {
                between(0, rh)
            } else {
                Bounds::ANY
            };
            Some(OperandBounds::new(base, exponent))
        }
        Operation::Xor | Operation::Equals { .. } | Operation::LessThan { .. } => None,
    }
}

#[cfg(test)]
mod tests {
    use num_bigint::BigUint;

    use super::*;
    use crate::CtorId;

    fn contains(bounds: Bounds, value: &BigUint) -> bool {
        BigUint::from(bounds.low) <= *value
            && bounds.high.is_none_or(|high| *value <= BigUint::from(high))
    }

    /// Returns small numbers, powers of two and their neighbours, and numbers
    /// around and above the largest `u64`.
    fn edges() -> Vec<BigUint> {
        let mut values: Vec<BigUint> = (0u64..=20).map(BigUint::from).collect();
        for shift in [7u32, 8, 15, 16, 31, 32, 52, 53, 62, 63] {
            let power = BigUint::from(1u8) << shift;
            values.extend([power.clone() - 1u8, power.clone(), power.clone() + 1u8]);
        }
        let most = BigUint::from(u64::MAX);
        values.extend([
            most.clone() - 1u8,
            most.clone(),
            most.clone() + 1u8,
            most * 3u8,
        ]);
        values
    }

    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self, below: usize) -> usize {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            usize::try_from(self.0 >> 33).unwrap() % below
        }
    }

    /// Returns an interval between two of `values`, sometimes without an upper
    /// bound.
    fn interval(random: &mut Lcg, values: &[BigUint]) -> Bounds {
        let as_u64 = |value: &BigUint| u64::try_from(value).unwrap_or(u64::MAX);
        let (first, second) = (
            &values[random.next(values.len())],
            &values[random.next(values.len())],
        );
        let (low, high) = if first <= second {
            (first, second)
        } else {
            (second, first)
        };
        let high = if random.next(5) == 0 || u64::try_from(high).is_err() {
            None
        } else {
            Some(as_u64(high))
        };
        Bounds {
            low: as_u64(low).min(high.unwrap_or(u64::MAX)),
            high,
        }
    }

    /// Checks random operands and intervals for each operation. If the result
    /// is in its interval, each operand must be in the interval that the rule
    /// returns.
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "drawing operands, intervals and answers, and checking each"
    )]
    fn preserves_feasible_operands() {
        let (yes, no) = (CtorId::at(1), CtorId::at(0));
        let operations = [
            Operation::Add,
            Operation::Monus,
            Operation::Mul,
            Operation::Div,
            Operation::Mod,
            Operation::And,
            Operation::Or,
            Operation::Pow,
            Operation::Xor,
            Operation::LessThan { yes, no },
        ];
        let values = edges();
        let mut random = Lcg(17);
        let mut checked = 0;
        // Many intervals contain the same operands, so compute each exact power
        // only once.
        let mut powers = std::collections::BTreeMap::new();
        for _ in 0..1200 {
            let op = operations[random.next(operations.len())];
            let (a, b, result_bounds) = (
                interval(&mut random, &values),
                interval(&mut random, &values),
                interval(&mut random, &values),
            );
            let Some(OperandBounds {
                first: narrow_a,
                second: narrow_b,
            }) = operands(op, result_bounds, a, b)
            else {
                continue;
            };
            for x in values.iter().filter(|x| contains(a, x)) {
                for y in values.iter().filter(|y| contains(b, y)) {
                    // `calculate` returns nothing for a power that is too large
                    // to evaluate. Such a power is above every finite bound.
                    let calculated;
                    let result = if op == Operation::Pow {
                        powers
                            .entry((x, y))
                            .or_insert_with(|| op.calculate(x, y))
                            .as_ref()
                    } else {
                        calculated = op.calculate(x, y);
                        calculated.as_ref()
                    };
                    let Some(result) = result else {
                        continue;
                    };
                    if !contains(result_bounds, result) {
                        continue;
                    }
                    checked += 1;
                    assert!(
                        contains(narrow_a, x) && contains(narrow_b, y),
                        "{op:?} {x} {y} = {result} in {result_bounds:?}: {a:?} {b:?} narrowed to {narrow_a:?} {narrow_b:?}"
                    );
                }
            }
        }
        assert!(checked > 3_000, "{checked}");
    }

    #[test]
    fn bounds_exponent_from_power() {
        let two = Bounds::at(2);
        let result_bounds = Bounds {
            low: 0,
            high: Some(1 << 20),
        };
        let OperandBounds {
            second: exponent, ..
        } = operands(Operation::Pow, result_bounds, two, Bounds::ANY).unwrap();
        assert_eq!(exponent.high, Some(20));
        // If the base may be zero or one, the power doesn't limit the exponent.
        let small = Bounds {
            low: 0,
            high: Some(1),
        };
        let OperandBounds {
            second: exponent, ..
        } = operands(Operation::Pow, result_bounds, small, Bounds::ANY).unwrap();
        assert_eq!(exponent, Bounds::ANY);
    }

    #[test]
    fn square_roots_round_inward_without_overflow() {
        assert_eq!(square_root(Bounds::at(0)), Bounds::at(0));
        assert_eq!(square_root(Bounds::at(81)), Bounds::at(9));
        assert!(square_root(Bounds::at(80)).is_nothing());
        let large = u64::from(u32::MAX);
        assert_eq!(square_root(Bounds::at(large * large)), Bounds::at(large));
        assert_eq!(
            square_root(Bounds {
                low: 2,
                high: Some(u64::MAX)
            }),
            Bounds {
                low: 2,
                high: Some(large)
            }
        );
        assert_eq!(square_root(Bounds::ANY), Bounds::ANY);
    }

    #[test]
    fn bounds_factors_from_product() {
        let result_bounds = Bounds {
            low: 0,
            high: Some(99),
        };
        let OperandBounds { first: x, .. } =
            operands(Operation::Mul, result_bounds, Bounds::ANY, Bounds::at(8)).unwrap();
        assert_eq!(x.high, Some(12));
        let OperandBounds { first: x, .. } = operands(
            Operation::Mul,
            result_bounds,
            Bounds::ANY,
            Bounds {
                low: 0,
                high: Some(8),
            },
        )
        .unwrap();
        assert_eq!(x.high, None);
    }

    #[test]
    fn bounds_dividend_from_quotient() {
        let result_bounds = Bounds {
            low: 0,
            high: Some(9),
        };
        let OperandBounds { first: x, .. } =
            operands(Operation::Div, result_bounds, Bounds::ANY, Bounds::at(8)).unwrap();
        assert_eq!(x.high, Some(79));
    }

    #[test]
    fn zero_monus_bounds_minuend() {
        let OperandBounds { first: a, .. } = operands(
            Operation::Monus,
            Bounds::at(0),
            Bounds::ANY,
            Bounds {
                low: 0,
                high: Some(40),
            },
        )
        .unwrap();
        assert_eq!(a.high, Some(40));
        let OperandBounds {
            first: a,
            second: b,
        } = operands(
            Operation::Monus,
            Bounds { low: 3, high: None },
            Bounds::ANY,
            Bounds {
                low: 5,
                high: Some(40),
            },
        )
        .unwrap();
        assert_eq!((a.low, b.low), (8, 0));
    }
}
