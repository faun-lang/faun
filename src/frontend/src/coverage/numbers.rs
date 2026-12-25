//! Ranges of numbers, and the constructors of `Nat` and `Int` that match them.
//!
//! `3` and `Succ(Succ(Succ(Zero)))` are the same number, and a program can use
//! both forms in one column.

use num_bigint::BigInt;

/// The numbers from `first` to `last`, including both. `None` is an open end.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Numbers {
    pub(super) first: Option<BigInt>,
    pub(super) last: Option<BigInt>,
}

impl Numbers {
    pub(super) fn only(number: BigInt) -> Self {
        Self {
            first: Some(number.clone()),
            last: Some(number),
        }
    }

    pub(super) fn include(&self, number: &BigInt) -> bool {
        self.first.as_ref().is_none_or(|first| first <= number)
            && self.last.as_ref().is_none_or(|last| number <= last)
    }

    /// Returns every natural `n` for which `Succ(n)` is one of these numbers.
    pub(super) fn predecessors(&self) -> Option<Self> {
        let [first, last] = [&self.first, &self.last].map(|end| Some(end.as_ref()? - 1));
        Self { first, last }.naturals()
    }

    /// Returns every natural `n` for which `NegSucc(n)`, the number `-n - 1`, is
    /// one of these numbers.
    pub(super) fn below_zero(&self) -> Option<Self> {
        let [last, first] = [&self.first, &self.last].map(|end| Some(-end.as_ref()? - 1));
        Self { first, last }.naturals()
    }

    /// Returns the numbers that are not negative.
    pub(super) fn naturals(&self) -> Option<Self> {
        if self.last.as_ref().is_some_and(|last| *last < BigInt::ZERO) {
            return None;
        }
        let first = self.first.clone().unwrap_or_default().max(BigInt::ZERO);
        Some(Self {
            first: Some(first),
            last: self.last.clone(),
        })
    }
}

/// All integers, cut into pieces wherever one of the given ranges begins or
/// ends. `0..9` and `5..20` give the pieces `_..-1`, `0..4`, `5..9`, `10..20`
/// and `21.._`. Each range contains whole pieces.
#[derive(Debug)]
pub(super) struct Pieces {
    /// The first number of each piece except the first piece, in order.
    starts: Vec<BigInt>,
}

impl Pieces {
    pub(super) fn cut_by<'a>(sets: impl Iterator<Item = &'a Numbers>) -> Self {
        let mut starts = Vec::new();
        for set in sets {
            starts.extend(set.first.clone());
            starts.extend(set.last.as_ref().map(|last| last + 1));
        }
        starts.sort_unstable();
        starts.dedup();
        Self { starts }
    }

    pub(super) const fn len(&self) -> usize {
        self.starts.len() + 1
    }

    /// Returns the pieces that `set` contains. It must be one of the ranges that
    /// the pieces were cut by.
    pub(super) fn within(&self, set: &Numbers) -> std::ops::Range<usize> {
        let piece = |number: &BigInt| self.starts.partition_point(|start| start <= number);
        let first = set.first.as_ref().map_or(0, piece);
        let last = set.last.as_ref().map_or(self.starts.len(), piece);
        first..last + 1
    }
}

/// A constructor of `Nat` or `Int`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Spelling {
    Zero,
    Succ,
    Pos,
    NegSucc,
}

impl Spelling {
    /// Returns the numbers that each field can be if the constructed number is
    /// one of `numbers`. Returns `None` if this constructor builds none of them.
    pub(super) fn fields(self, numbers: &Numbers) -> Option<Vec<Numbers>> {
        match self {
            Self::Zero => numbers.include(&BigInt::ZERO).then(Vec::new),
            Self::Succ => numbers.predecessors().map(|field| vec![field]),
            Self::Pos => numbers.naturals().map(|field| vec![field]),
            Self::NegSucc => numbers.below_zero().map(|field| vec![field]),
        }
    }

    /// Returns the number that this constructor builds from its field.
    pub(super) fn number(self, field: Option<BigInt>) -> Option<BigInt> {
        match self {
            Self::Zero => Some(BigInt::ZERO),
            Self::Succ => Some(field? + 1),
            Self::Pos => field,
            Self::NegSucc => Some(-field? - 1),
        }
    }
}
