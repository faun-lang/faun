//! What is known about a value, said once for every tier that reads one.
//!
//! Barb works these out, machine IR carries them as the class a value is
//! held at, and a target reads them to decide how many bytes a value takes
//! and whether anything has to be taken off it. Said once, here where it is
//! evaluated, and read below in the same words, because a fact said twice
//! in two vocabularies is two facts that have to agree and nothing checking
//! that they do.
//!
//! Today this is an interval. What else is worth knowing -- which bits are
//! certainly zero, whether a value is certainly not zero -- belongs
//! beside it rather than instead of it: an interval answers what a
//! comparison decides, and a bit pattern answers what a mask does, and
//! neither answers the other.

/// The least and greatest a number can be. No greatest is a number counting
/// up without a last step, which is every `Nat` until something says less.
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
    /// Nothing is known, so anything is possible.
    pub const ANY: Self = Self { low: 0, high: None };

    /// And no number at all, which is where a walk starts: a name nothing
    /// has reached yet holds nothing, rather than holding anything. Starting
    /// at anything would be sound and would stay there, since what is known
    /// only ever grows.
    pub const NOTHING: Self = Self {
        low: 1,
        high: Some(0),
    };

    #[must_use]
    pub const fn is_nothing(self) -> bool {
        matches!(self.high, Some(high) if high < self.low)
    }

    /// Exactly this.
    #[must_use]
    pub const fn at(value: u64) -> Self {
        Self {
            low: value,
            high: Some(value),
        }
    }

    /// Either of two, which is what a match holds where its arms disagree.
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

    /// One more, which is what a constructor of a number answers.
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

    /// One less, stopping at zero, which is what taking one apart holds.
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

    /// Both together, which is what adding them answers.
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

    /// The intersection is what a branch establishes in addition to its input.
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

    /// What a bitwise and of the two can be: no bit either lacks, so no
    /// more than the smaller.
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

    /// What a bitwise or, or exclusive or, of the two can be: no bit above
    /// the wider's highest.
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

    /// Powers are monotone in both operands for positive bases. If the
    /// base may be zero, the least exponent can give 0^0 even though
    /// larger exponents give zero.
    #[must_use]
    pub fn power(self, exponent: Self) -> Self {
        if self.is_nothing() || exponent.is_nothing() {
            return Self::NOTHING;
        }
        let high = match self.high {
            // Zero to the zero is one, and to anything else zero.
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

    /// How many bits hold every number this could be, where anything does.
    #[must_use]
    pub fn width(self) -> Option<u16> {
        // A `u64` needs at most sixty-four bits, so the count is one a
        // `u16` holds however big the number is.
        let high = self.high?;
        u16::try_from(u64::BITS - high.leading_zeros()).ok()
    }

    /// Whether this says less than `other` does, which is what says a walk
    /// has settled.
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
