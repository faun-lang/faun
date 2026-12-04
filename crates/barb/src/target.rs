//! What Barb is told of the target a program is optimized for.
//!
//! Barb works out what a program means from its code, and nothing about any
//! machine. Four things it cannot see in the code: what the routines a
//! declaration with no body reaches answer, what the entry is handed, how
//! long a list can be, and how wide a word is. The tier that knows the
//! target says those, and nothing else: whether a recognized operation is
//! an instruction there or a body walked is the machine tier's to choose.

use super::split::Counted;
use super::{Assumed, Bounds, Holds};

/// What a target says of a program's values from outside it, and of its
/// machine, as Barb reads them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Target {
    /// How many bits a machine word holds, where the target says. Where it
    /// says, a counted walk is split from a copy handed numbers half a word
    /// wide, and a list of numbers wider than a word is held as one of
    /// naturals is.
    pub word: Option<u16>,
    /// The most elements any list can hold: no list is longer than memory
    /// allows, so every length and every index into one is no more.
    pub longest: u64,
    /// What each routine a declaration with no body reaches answers, by the
    /// routine's name. A routine not named here could answer anything.
    pub routines: Vec<(String, Holds)>,
    /// What the target hands the entry, one for each of its parameters: a
    /// Faun program's entry takes one, the host.
    pub entry: Vec<Holds>,
}

impl Target {
    /// What range analysis is told of the values from outside the program.
    pub(crate) fn assumed(&self) -> Assumed {
        Assumed {
            routines: self.routines.clone(),
            entry: self.entry.clone(),
            length: Some(Bounds {
                low: 0,
                high: Some(self.longest),
            }),
            handed_length: self.handed_length().map(|most| Bounds {
                low: 0,
                high: Some(most),
            }),
            word: self.word,
        }
    }

    /// The most a number handed on as a list's length can be, where what is
    /// worked out of one still fits a word with room to spare: sixteen bits
    /// above the longest list's length.
    pub(crate) fn handed_length(&self) -> Option<u64> {
        let word = self.word?;
        let bits = u16::try_from(u64::BITS - self.longest.leading_zeros()).ok()?;
        (bits + 16 <= word).then_some(self.longest)
    }

    /// What the target trades work for time on: a counted walk handed
    /// numbers no wider than half a word, nor than the longest list, is
    /// split from a copy handed only those. A walk holding a list is split
    /// too, and a front a counted walk builds is written over what follows
    /// it, only where a word is at least 32 bits: a 16-bit target cannot
    /// spare the room.
    pub(crate) fn counted(&self) -> Option<Counted> {
        let word = self.word?;
        let half = (1u64 << (word / 2)) - 1;
        Some(Counted {
            most: self.longest.min(half),
            lists: word >= 32,
            longest: Some(self.longest),
            fronts: word >= 32,
        })
    }
}
