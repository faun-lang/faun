//! Parts of code generation that a target with a register file uses.
//!
//! This crate holds what a machine with a register file shares with other
//! machines like it. A new target of that kind therefore provides a
//! description of itself rather than an allocator.
//!
//! - [`registers`] does register allocation over a target's instructions.
//!   Each instruction specifies which registers its operands must or may be
//!   in.
//! - [`parallel_copy`] moves several values between places at once. The
//!   edges and operands that an allocation leaves need these moves.
//!
//! A target reached through something other than a register file, such as a
//! stack machine or a machine whose values live in memory, uses none of this.

pub mod parallel_copy;
pub mod registers;

use barb::index::index;

// A function in the code. It determines which blocks belong together and
// so share a frame. A target numbers its functions as it likes.
index!(pub FunctionId);

/// A register in a target's register file.
///
/// The target names its registers as it likes. It numbers them below 64 so
/// that they can be put in sets.
pub trait Register: Copy + Eq + core::fmt::Debug + 'static {
    fn number(self) -> u8;
}

/// A set of registers, identified by number.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RegSet(pub u64);

impl RegSet {
    pub const EMPTY: Self = Self(0);

    #[must_use]
    pub fn of<R: Register>(regs: &[R]) -> Self {
        Self(regs.iter().fold(0, |bits, reg| bits | (1 << reg.number())))
    }

    #[must_use]
    pub fn contains<R: Register>(self, reg: R) -> bool {
        self.0 & (1 << reg.number()) != 0
    }

    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
}

/// A slot in a function's frame, numbered from zero.
///
/// A target determines how far each slot lies from where the frame is kept.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameSlot(u32);

impl FrameSlot {
    #[must_use]
    pub const fn at(index: u32) -> Self {
        Self(index)
    }

    #[must_use]
    pub const fn number(self) -> u32 {
        self.0
    }
}
