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
    /// Whether it is [counted](Bounds::is_counted), where `high` does not say
    /// so.
    counted: bool,
}

/// The most that a number counted up from at most [`COUNTED_FROM`] can be: at
/// a billion steps of [`COUNTED_STEP`] a second it takes 18 years to pass it.
const COUNTED: u64 = (1 << 63) - 1;
const COUNTED_FROM: u64 = 1 << 62;
/// The most that is added in one step of counting.
pub(crate) const COUNTED_STEP: u64 = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitwiseMerge {
    Or,
    Xor,
}

impl Bounds {
    #[must_use]
    pub const fn new(low: u64, high: Option<u64>) -> Self {
        Self {
            low,
            high,
            counted: false,
        }
    }

    /// Nothing is known, so anything is possible.
    pub const ANY: Self = Self::new(0, None);

    /// And no number at all, which is where a walk starts: a name nothing
    /// has reached yet holds nothing, rather than holding anything. Starting
    /// at anything would be sound and would stay there, since what is known
    /// only ever grows.
    pub const NOTHING: Self = Self::new(1, Some(0));

    /// Whether every such number is at most [`COUNTED_FROM`], or was reached
    /// from such a number by small steps, one instruction or more to each.
    const fn is_counted(self) -> bool {
        self.counted || matches!(self.high, Some(high) if high <= COUNTED_FROM)
    }

    /// Whether a number that is either is counted, and one of them past
    /// where its highest says so.
    const fn counts_with(self, other: Self) -> bool {
        (self.counted || other.counted) && self.is_counted() && other.is_counted()
    }

    /// These bounds once they grow without end, by no more in each round of
    /// what grows them than its steps add.
    pub(crate) fn widened(self, low: u64, high: Option<u64>) -> Self {
        Self::new(low, high).counting(self.is_counted())
    }

    /// These bounds, of some of the numbers `of` bounds.
    pub(crate) fn among(self, of: Self) -> Self {
        self.counting(of.counted)
    }

    /// These bounds, of a number that is counted where `counted` says.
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

    /// These bounds alone, without how the number is reached.
    pub(crate) const fn interval(self) -> Self {
        Self::new(self.low, self.high)
    }

    #[must_use]
    pub const fn is_nothing(self) -> bool {
        matches!(self.high, Some(high) if high < self.low)
    }

    /// Exactly this.
    #[must_use]
    pub const fn at(value: u64) -> Self {
        Self::new(value, Some(value))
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
        Self::new(
            self.low.min(other.low),
            self.high.zip(other.high).map(|(a, b)| a.max(b)),
        )
        .counting(self.counts_with(other))
    }

    /// One more, which is what a constructor of a number answers.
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

    /// One less, stopping at zero, which is what taking one apart holds.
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

    /// Both together, which is what adding them answers.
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

    /// The intersection is what a branch establishes in addition to its input.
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

    /// What a bitwise and of the two can be: no bit either lacks, so no
    /// more than the smaller.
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
        Self::new(
            match operation {
                BitwiseMerge::Or => self.low.max(other.low),
                BitwiseMerge::Xor => 0,
            },
            high,
        )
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

    /// How many bits hold every number this could be, where anything does.
    #[must_use]
    pub fn width(self) -> Option<u16> {
        // A `u64` needs at most sixty-four bits, so the count is one a
        // `u16` holds however big the number is.
        let high = self.high?;
        u16::try_from(high.bit_width()).ok()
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
