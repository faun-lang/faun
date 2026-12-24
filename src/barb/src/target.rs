//! A target supplies the limits and external values absent from Barb code.
//!
//! The machine tier decides which recognized operations have instructions.

use super::split::{Counted, CountedSequences};
use super::{Assumed, Bounds, ExternalValueBounds};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Target {
    /// This is the machine word width in bits.
    pub word: u16,
    /// Available memory bounds every list length and index.
    pub longest: u64,
    /// Results of routines absent from this table are unconstrained.
    pub routines: Vec<RoutineBounds>,
    /// Whether the target has float instructions. Where it has none,
    /// `product_error` is not recognized and its definition, Dekker's
    /// product on the other float operations, is compiled as any code is;
    /// elsewhere machine lowering writes the same product inline.
    pub floats: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoutineBounds {
    pub name: String,
    pub result: ExternalValueBounds,
}

impl Target {
    pub(crate) fn assumed(&self) -> Assumed {
        Assumed {
            routines: self.routines.clone(),
            length: Some(Bounds {
                low: 0,
                high: Some(self.longest),
            }),
            forwarded_length_bound: Some(Bounds {
                low: 0,
                high: Some(self.longest),
            }),
            word: Some(self.word),
        }
    }

    /// A 16-bit target releases a chain of cells with a call for each
    /// cell, and stores more in a buffer than in cells.
    pub(crate) const fn chain_release(&self) -> ChainRelease {
        if self.word >= 32 {
            ChainRelease::Constant
        } else {
            ChainRelease::Linear
        }
    }

    /// A 16-bit target cannot spare room for copies of a recursion.
    pub(crate) const fn recursions(&self) -> Recursions {
        if self.word >= 32 {
            Recursions::Unfolded
        } else {
            Recursions::Called
        }
    }

    /// A 16-bit target cannot spare room for rewriting counted list walks.
    pub(crate) fn counted(&self) -> Counted {
        let half = (1u64 << (self.word / 2)) - 1;
        Counted {
            most: self.longest.min(half),
            longest: Some(self.longest),
            sequences: if self.word >= 32 {
                CountedSequences::Rewrite
            } else {
                CountedSequences::Preserve
            },
        }
    }
}

/// What is written in place of a recursive call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Recursions {
    /// The definition, some levels deep, then its short arms.
    Unfolded,
    /// Its short arms alone, beside the call.
    Called,
}

/// The stack a target needs to release a chain of cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ChainRelease {
    /// The same for any chain, so a type may be stored as one.
    Constant,
    /// More for each cell, so a type shaped as a sequence stays one.
    Linear,
}
