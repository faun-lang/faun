//! The patterns of one clause or arm, in the form that the search compares.

use super::pattern::Pattern;
use crate::blessed::PreludeIds;
use crate::typed as t;

/// The patterns of a clause or an arm. `f(1 | 2, x)` has two rows, one for
/// each alternative.
#[derive(Clone, Debug)]
pub(super) struct Head {
    pub(super) rows: Vec<HeadRow>,
}

#[derive(Clone, Debug)]
pub(super) struct HeadRow {
    pub(super) patterns: Vec<Pattern>,
    pub(super) outcome: Outcome,
}

/// What happens to a value that a row matches.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Outcome {
    /// A later clause can still match the value, for example because a guard
    /// was false.
    MayContinue,
    /// The value never reaches a later clause, but it does not count as
    /// covered. This is the outcome of a range. A range compiles to
    /// comparisons, and the compiled match needs a branch for when they fail.
    Stops,
    /// The value never reaches a later clause, and it counts as covered.
    Covers,
}

impl Outcome {
    pub(super) const fn stops(self) -> bool {
        matches!(self, Self::Stops | Self::Covers)
    }
}

impl Head {
    pub(super) fn read(patterns: &[t::Pattern], is_guarded: bool, prelude: &PreludeIds) -> Self {
        let rows = t::Pattern::rows(patterns);
        let rows = rows.iter().map(|row| HeadRow {
            patterns: Pattern::read_all(row, prelude),
            outcome: if is_guarded {
                Outcome::MayContinue
            } else if row.iter().any(has_range) {
                Outcome::Stops
            } else {
                Outcome::Covers
            },
        });
        Self {
            rows: rows.collect(),
        }
    }

    /// Reads patterns that have no guard.
    pub(super) fn unguarded(patterns: &[t::Pattern], prelude: &PreludeIds) -> Self {
        Self::read(patterns, false, prelude)
    }
}

fn has_range(pattern: &t::Pattern) -> bool {
    matches!(pattern, t::Pattern::Range(..)) || pattern.parts().any(has_range)
}
