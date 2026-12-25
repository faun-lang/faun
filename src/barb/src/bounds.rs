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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitwiseMerge {
    Or,
    Xor,
}

impl Bounds {
    /// Every number.
    pub const ANY: Self = Self { low: 0, high: None };

    /// No number. An analysis starts here and adds the values it finds. If it
    /// started at [`Self::ANY`] it would learn nothing, because bounds only
    /// grow during the analysis.
    pub const NOTHING: Self = Self {
        low: 1,
        high: Some(0),
    };

    #[must_use]
    pub const fn is_nothing(self) -> bool {
        matches!(self.high, Some(high) if high < self.low)
    }

    /// Exactly `value`.
    #[must_use]
    pub const fn at(value: u64) -> Self {
        Self {
            low: value,
            high: Some(value),
        }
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
        Self {
            low: self.low.min(other.low),
            high: self.high.zip(other.high).map(|(a, b)| a.max(b)),
        }
    }

    /// Returns the bounds of the successor.
    #[must_use]
    pub fn up(self) -> Self {
        if self.is_nothing() {
            return self;
        }
        Self {
            low: self.low.saturating_add(1),
            high: self.high.and_then(|high| high.checked_add(1)),
        }
    }

    /// Returns the bounds of the predecessor, where zero stays zero.
    #[must_use]
    pub fn down(self) -> Self {
        if self.is_nothing() {
            return self;
        }
        Self {
            low: self.low.saturating_sub(1),
            high: self.high.map(|high| high.saturating_sub(1)),
        }
    }

    /// Returns the bounds of the sum.
    #[must_use]
    pub fn plus(self, other: Self) -> Self {
        if self.is_nothing() || other.is_nothing() {
            return Self::NOTHING;
        }
        Self {
            low: self.low.saturating_add(other.low),
            high: self
                .high
                .zip(other.high)
                .and_then(|(a, b)| a.checked_add(b)),
        }
    }

    /// Returns the numbers in both. A branch uses this to add the fact it
    /// tested to what was known before.
    #[must_use]
    pub fn and(self, other: Self) -> Self {
        let both = Self {
            low: self.low.max(other.low),
            high: match (self.high, other.high) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
        };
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
        Self {
            low: other.high.map_or(0, |b| self.low.saturating_sub(b)),
            high: self.high.map(|a| a.saturating_sub(other.low)),
        }
    }

    #[must_use]
    pub fn times(self, other: Self) -> Self {
        if self.is_nothing() || other.is_nothing() {
            return Self::NOTHING;
        }
        if self.high == Some(0) || other.high == Some(0) {
            return Self::at(0);
        }
        Self {
            low: self.low.saturating_mul(other.low),
            high: self
                .high
                .zip(other.high)
                .and_then(|(a, b)| a.checked_mul(b)),
        }
    }

    #[must_use]
    pub fn quotient(self, other: Self) -> Self {
        if self.is_nothing() || other.is_nothing() {
            return Self::NOTHING;
        }
        if other.high == Some(0) {
            return Self::at(0);
        }
        Self {
            low: if other.low == 0 {
                0
            } else {
                other.high.map_or(0, |b| self.low / b)
            },
            high: self.high.map(|a| a / other.low.max(1)),
        }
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
        Self { low: 0, high }
    }

    /// Returns the bounds of the bitwise and. The result can't have a bit that
    /// either operand lacks, so it is at most the smaller one.
    #[must_use]
    pub fn masked(self, other: Self) -> Self {
        if self.is_nothing() || other.is_nothing() {
            return Self::NOTHING;
        }
        Self {
            low: 0,
            high: match (self.high, other.high) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
        }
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
        Self {
            low: match operation {
                BitwiseMerge::Or => self.low.max(other.low),
                BitwiseMerge::Xor => 0,
            },
            high,
        }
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
        Self {
            low: if self.low == 0 {
                0
            } else {
                self.low
                    .saturating_pow(u32::try_from(exponent.low).unwrap_or(u32::MAX))
            },
            high,
        }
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
            && match (self.high, other.high) {
                (_, None) => true,
                (None, Some(_)) => false,
                (Some(bounds), Some(other)) => bounds <= other,
            }
    }
}

#[cfg(test)]
mod tests {
    use super::Bounds;

    #[test]
    fn spells_empty_intersection_one_way() {
        let above = Bounds::at(9);
        let below = Bounds {
            low: 0,
            high: Some(3),
        };
        assert_eq!(above.and(below), Bounds::NOTHING);
        assert_eq!(below.and(above), Bounds::NOTHING);
        assert_eq!(below.and(Bounds::at(3)), Bounds::at(3));
    }
}
