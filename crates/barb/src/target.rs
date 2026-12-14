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
    /// Whether the target has a fused multiply-add. Where it has none, an
    /// operation only it makes fast is not recognized, and its definition
    /// is inlined like any other.
    pub fused: bool,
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
            forwarded_length_bound: self.forwarded_length_bound().map(|most| Bounds {
                low: 0,
                high: Some(most),
            }),
            word: Some(self.word),
        }
    }

    /// The bound leaves sixteen bits in a word for length arithmetic.
    pub(crate) fn forwarded_length_bound(&self) -> Option<u64> {
        let bits = u16::try_from(u64::BITS - self.longest.leading_zeros()).ok()?;
        (bits + 16 <= self.word).then_some(self.longest)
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
