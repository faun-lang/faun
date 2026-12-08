//! Parts of code generation that a target with a register file uses.
//!
//! A new target of that kind provides a description of itself rather than an
//! allocator. Enter at [`registers`]. An allocation leaves moves on edges and
//! operands: [`parallel_copy`] orders them, and [`lowering`] says where they
//! go and where each function's frame is open.

pub mod lowering;
pub mod parallel_copy;
pub mod registers;
pub mod selection;

use barb::index::index;

// Blocks of the same function share a frame.
index!(pub FunctionId);

/// A target numbers its registers below 64 so that they can be put in sets.
pub trait Register: Copy + Eq + core::fmt::Debug + 'static {
    fn number(self) -> u8;
}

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

/// A target determines each slot's offset from the frame's base.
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
