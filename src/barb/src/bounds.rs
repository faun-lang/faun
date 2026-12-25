//! The range of values that a number can have.
//!
//! Barb infers ranges, machine IR stores them with values, and targets use them
//! to choose sizes. All three use this type so that their facts can't disagree.
//!
//! A range answers comparisons. It can't express that some bits are always
//! zero, which would help with masks. Such a fact would have to be stored next
//! to the range.

/// The smallest and largest values of a number, both inclusive. `high` is
/// `None` if there is no known maximum, as for a `Nat` that nothing limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Bounds {
    pub low: u64,
    pub high: Option<u64>,
    /// Whether the number is [counted](Bounds::is_counted), if `high` alone
    /// doesn't show it.
    counted: bool,
}

/// The most that a number counted up from at most [`COUNTED_FROM`] is assumed to
/// reach. At a billion steps of [`COUNTED_STEP`] a second, that takes 18 years.
const COUNTED: u64 = (1 << 63) - 1;
const COUNTED_FROM: u64 = 1 << 62;
/// The most that one step of counting adds.
pub(crate) const COUNTED_STEP: u64 = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitwiseMerge {
    Or,
    Xor,
}

impl Bounds {
    /// Every number.
    pub const ANY: Self = Self::new(0, None);

    /// No number. An analysis starts here and adds the values it finds. If it
    /// started at [`Self::ANY`] it would learn nothing, because bounds only
    /// grow during the analysis.
    pub const NOTHING: Self = Self::new(1, Some(0));

    #[must_use]
    pub const fn new(low: u64, high: Option<u64>) -> Self {
        Self {
            low,
            high,
            counted: false,
        }
    }

    /// Whether every number in these bounds is at most [`COUNTED_FROM`], or was
    /// counted up from such a number in steps of at most [`COUNTED_STEP`].
    const fn is_counted(self) -> bool {
        self.counted || matches!(self.high, Some(high) if high <= COUNTED_FROM)
    }

    /// Whether a number from either is counted, though `high` of one of them
    /// doesn't show it.
    const fn counts_with(self, other: Self) -> bool {
        (self.counted || other.counted) && self.is_counted() && other.is_counted()
    }

    /// Returns `low` to `high` as the bounds of a number that starts in these
    /// bounds and grows. Each round must add no more than its steps do.
    pub(crate) fn widened(self, low: u64, high: Option<u64>) -> Self {
        Self::new(low, high).counting(self.is_counted())
    }

    /// Returns these bounds for a number that is also in `of`.
    pub(crate) fn among(self, of: Self) -> Self {
        self.counting(of.counted)
    }

    /// Returns these bounds for a number that is counted if `counted` holds.
    fn counting(self, counted: bool) -> Self {
        if !counted || self.is_nothing() {
            return Self::new(self.low, self.high);
        }
        let high = self.high.map_or(COUNTED, |high| high.min(COUNTED));
        Self {
            low: self.low.min(COUNTED),
            high: Some(high),
            counted: high > COUNTED_FROM,
        }
    }

    /// Returns only the least and greatest value, for use after the analysis.
    pub(crate) const fn interval(self) -> Self {
        Self::new(self.low, self.high)
    }

    #[must_use]
    pub const fn is_nothing(self) -> bool {
        matches!(self.high, Some(high) if high < self.low)
    }

    /// Exactly `value`.
    #[must_use]
    pub const fn at(value: u64) -> Self {
        Self::new(value, Some(value))
    }

    /// Returns bounds that contain both, such as the result of a match whose
    /// arms have different bounds.
    #[must_use]
    pub fn or(self, other: Self) -> Self {
        if self.is_nothing() {
            return other;
        }
        if other.is_nothing() {
            return self;
        }
        Self::new(
            self.low.min(other.low),
            self.high.zip(other.high).map(|(a, b)| a.max(b)),
        )
        .counting(self.counts_with(other))
    }

    /// Returns the bounds of the successor.
    #[must_use]
    pub fn up(self) -> Self {
        if self.is_nothing() {
            return self;
        }
        Self::new(
            self.low.saturating_add(1),
            self.high.and_then(|high| high.checked_add(1)),
        )
        .counting(self.is_counted())
    }

    /// Returns the bounds of the predecessor, where zero stays zero.
    #[must_use]
    pub fn down(self) -> Self {
        if self.is_nothing() {
            return self;
        }
        Self::new(
            self.low.saturating_sub(1),
            self.high.map(|high| high.saturating_sub(1)),
        )
        .counting(self.counted)
    }

    /// Returns the bounds of the sum.
    #[must_use]
    pub fn plus(self, other: Self) -> Self {
        if self.is_nothing() || other.is_nothing() {
            return Self::NOTHING;
        }
        let steps = |by: Self| by.high.is_some_and(|by| by <= COUNTED_STEP);
        Self::new(
            self.low.saturating_add(other.low),
            self.high
                .zip(other.high)
                .and_then(|(a, b)| a.checked_add(b)),
        )
        .counting(self.is_counted() && steps(other) || other.is_counted() && steps(self))
    }

    /// Returns the numbers in both. A branch uses this to add the fact it
    /// tested to what was known before.
    #[must_use]
    pub fn and(self, other: Self) -> Self {
        let both = Self::new(
            self.low.max(other.low),
            match (self.high, other.high) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
        )
        .counting(self.counted || other.counted);
        if both.is_nothing() {
            Self::NOTHING
        } else {
            both
        }
    }

    #[must_use]
    pub fn monus(self, other: Self) -> Self {
        if self.is_nothing() || other.is_nothing() {
            return Self::NOTHING;
        }
        Self::new(
            other.high.map_or(0, |b| self.low.saturating_sub(b)),
            self.high.map(|a| a.saturating_sub(other.low)),
        )
        .counting(self.counted)
    }

    #[must_use]
    pub fn times(self, other: Self) -> Self {
        if self.is_nothing() || other.is_nothing() {
            return Self::NOTHING;
        }
        if self.high == Some(0) || other.high == Some(0) {
            return Self::at(0);
        }
        Self::new(
            self.low.saturating_mul(other.low),
            self.high
                .zip(other.high)
                .and_then(|(a, b)| a.checked_mul(b)),
        )
    }

    #[must_use]
    pub fn quotient(self, other: Self) -> Self {
        if self.is_nothing() || other.is_nothing() {
            return Self::NOTHING;
        }
        if other.high == Some(0) {
            return Self::at(0);
        }
        Self::new(
            if other.low == 0 {
                0
            } else {
                other.high.map_or(0, |b| self.low / b)
            },
            self.high.map(|a| a / other.low.max(1)),
        )
        .counting(self.counted)
    }

    #[must_use]
    pub fn remainder(self, other: Self) -> Self {
        if self.is_nothing() || other.is_nothing() {
            return Self::NOTHING;
        }
        if other.high == Some(0) || self.high.is_some_and(|high| high < other.low) {
            return self;
        }
        let high = if other.low == 0 {
            self.high
        } else {
            match (self.high, other.high.map(|b| b.saturating_sub(1))) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            }
        };
        Self::new(0, high).counting(self.counted || other.counted)
    }

    /// Returns the bounds of the bitwise and. The result can't have a bit that
    /// either operand lacks, so it is at most the smaller one.
    #[must_use]
    pub fn masked(self, other: Self) -> Self {
        if self.is_nothing() || other.is_nothing() {
            return Self::NOTHING;
        }
        Self::new(
            0,
            match (self.high, other.high) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
        )
        .counting(self.counted || other.counted)
    }

    /// Returns the bounds of the bitwise or, or exclusive or. The result has no
    /// bit above the highest bit of the larger operand.
    #[must_use]
    pub fn merged(self, other: Self, operation: BitwiseMerge) -> Self {
        if self.is_nothing() || other.is_nothing() {
            return Self::NOTHING;
        }
        let high = self.high.zip(other.high).map(|(a, b)| {
            let widest = a.max(b);
            u64::MAX.checked_shr(widest.leading_zeros()).unwrap_or(0)
        });
        Self::new(
            match operation {
                BitwiseMerge::Or => self.low.max(other.low),
                BitwiseMerge::Xor => 0,
            },
            high,
        )
    }

    /// Returns the bounds of a power. For a base of at least one, it grows with
    /// both operands. If the base may be zero, the result can be zero for any
    /// exponent but zero, and `0^0` is one.
    #[must_use]
    pub fn power(self, exponent: Self) -> Self {
        if self.is_nothing() || exponent.is_nothing() {
            return Self::NOTHING;
        }
        let high = match self.high {
            // `0^0` is one, and every other power of zero is zero.
            Some(0 | 1) => Some(1),
            Some(base) => exponent
                .high
                .and_then(|exponent| u32::try_from(exponent).ok())
                .and_then(|exponent| base.checked_pow(exponent)),
            None => None,
        };
        Self::new(
            if self.low == 0 {
                0
            } else {
                self.low
                    .saturating_pow(u32::try_from(exponent.low).unwrap_or(u32::MAX))
            },
            high,
        )
    }

    /// Returns the number of bits that can store every possible value, or
    /// `None` if there is no maximum.
    #[must_use]
    pub fn width(self) -> Option<u16> {
        // A `u64` has at most 64 bits, so the conversion can't fail.
        let high = self.high?;
        u16::try_from(high.bit_width()).ok()
    }

    /// Returns whether `other` contains every value of `self`. An analysis is
    /// finished once new bounds are within the old ones.
    #[must_use]
    pub const fn within(self, other: Self) -> bool {
        if self.is_nothing() {
            return true;
        }
        if other.is_nothing() {
            return false;
        }
        self.low >= other.low
            && (!other.counted || self.is_counted())
            && match (self.high, other.high) {
                (_, None) => true,
                (None, Some(_)) => false,
                (Some(bounds), Some(other)) => bounds <= other,
            }
    }
}

#[cfg(test)]
mod tests {
    use super::{Bounds, COUNTED, COUNTED_FROM, COUNTED_STEP};

    #[test]
    fn spells_empty_intersection_one_way() {
        let above = Bounds::at(9);
        let below = Bounds::new(0, Some(3));
        assert_eq!(above.and(below), Bounds::NOTHING);
        assert_eq!(below.and(above), Bounds::NOTHING);
        assert_eq!(below.and(Bounds::at(3)), Bounds::at(3));
    }

    #[test]
    fn counts_only_by_small_steps_from_a_small_number() {
        let count = Bounds::at(0).widened(0, None);
        assert_eq!(count.high, Some(COUNTED));
        assert_eq!(count.plus(Bounds::new(0, Some(COUNTED_STEP))), count);
        assert!(count.plus(Bounds::at(COUNTED_STEP + 1)).high > Some(COUNTED));
        assert!(count.plus(count).high > Some(COUNTED));

        let far = Bounds::new(0, Some(COUNTED_FROM + 1));
        assert_eq!(far.widened(0, None), Bounds::ANY);
        assert_eq!(count.or(far).up(), Bounds::new(1, Some(COUNTED + 1)));
    }

    #[test]
    fn a_count_covers_only_counted_numbers() {
        let count = Bounds::at(0).widened(0, None);
        assert!(Bounds::at(COUNTED_FROM).within(count));
        assert!(!Bounds::at(COUNTED).within(count));
        assert!(count.within(count.interval()));
    }
}
