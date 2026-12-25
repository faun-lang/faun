//! The facts about a target that Barb's passes need.
//!
//! Which recognized operations have an instruction is decided later, in machine
//! IR.

use super::split::{Counted, CountedSequences};
use super::{Assumed, Bounds, ExternalValueBounds};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Target {
    /// The width of a machine word in bits.
    pub word: u16,
    /// The maximum length of a list, which available memory limits. No index is
    /// larger.
    pub longest: u64,
    /// The known results of external routines. A routine that isn't listed can
    /// return anything.
    pub routines: Vec<RoutineBounds>,
    /// Whether the target has float instructions.
    ///
    /// If it does, machine lowering writes `product_error` inline. If it
    /// doesn't, `product_error` isn't recognized, and its definition is
    /// compiled like any other code. The definition is Dekker's product, which
    /// uses only the other float operations.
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

    /// A 16-bit target makes a call for each cell when it releases a chain. The
    /// same memory also holds more elements in a buffer than in cells.
    pub(crate) const fn chain_release(&self) -> ChainRelease {
        if self.word >= 32 {
            ChainRelease::Constant
        } else {
            ChainRelease::Linear
        }
    }

    /// A 16-bit target has too little memory for the code of unfolded
    /// recursions.
    pub(crate) const fn recursions(&self) -> Recursions {
        if self.word >= 32 {
            Recursions::Unfolded
        } else {
            Recursions::Called
        }
    }

    /// A 16-bit target has too little memory for the code of rewritten list
    /// loops.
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

/// The code that replaces a recursive call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Recursions {
    /// The definition inlined a few levels deep, with a test for a leaf at the
    /// end.
    Unfolded,
    /// A test for a leaf before the call.
    Called,
}

/// The stack that a target uses to release a chain of cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ChainRelease {
    /// The same amount for any chain, so types may be stored as chains.
    Constant,
    /// More for each cell, so types shaped as sequences stay buffers.
    Linear,
}
