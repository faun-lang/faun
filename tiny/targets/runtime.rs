//! Helper numbers share the call instruction with user function numbers.
use crate::emit::{Mask, Unit};
use faun_tiny::ssa::{Bin, Host};
#[path = "runtime/steps.rs"]
mod steps;
pub(crate) use steps::{HEAP_SLOT, Op, Step};

pub(crate) struct Routine {
    pub(crate) cold: bool,
    pub(crate) calls: bool,
    pub(crate) heap: bool,
    pub(crate) slots: u8,
    pub(crate) stack: i32,
    pub(crate) constants: &'static [i64],
    pub(crate) code: &'static [Step],
}

#[expect(clippy::unreadable_literal, reason = "generated numeric table")]
pub(crate) const LINUX: &[Routine] = include!(concat!(env!("OUT_DIR"), "/linux.rs"));

/// The code of a helper, and where it calls other helpers.
#[derive(Clone, Copy, Debug)]
pub struct Helper {
    /// Whether the helper needs the heap.
    pub heap: bool,
    /// The registers that a caller has to save.
    pub changes: Mask,
    /// What an image needs, in the order of the emitter.
    pub code: &'static [Unit],
    /// The positions of the calls, which hold the numbers of helpers.
    pub calls: &'static [u32],
}

/// Fields of the heap: the number of arguments, up to 28 results of a function
/// that don't fit in registers, and the results of constants.
pub(crate) const ARGC: i32 = 0;
pub(crate) const MORE_RESULTS: i32 = 2432;
pub(crate) const GLOBALS: i32 = 1 << 14;

/// Slow paths and startup.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Own {
    Add,
    Sub,
    NatSub,
    Mul,
    /// A product past every index if it is large.
    MulIndex,
    Div,
    Rem,
    /// Both, with the remainder second.
    DivRem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    /// An order plus one: 0, 1 or 2.
    Compare,
    /// The low 64 bits.
    Word,
    /// A machine word as a natural.
    Nat,
    Double,
    Release,
    HoldNumber,
    DropNumber,
    PinNumber,
    /// Note that a field of a new record or an item of a list is large.
    MarkField,
    MarkItems,
    /// Give back a number in a list.
    DropSlot,
    Start,
    Watch,
    Overflow,
}

/// Something to call: a function that the compiler has numbered, or a routine
/// from the last numbers that fit a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Callee(pub(crate) usize);

const FIRST: usize = (1 << 26) - 256;

impl Callee {
    pub(crate) const fn helper(id: usize) -> Self {
        Self(FIRST + id)
    }
    /// The place of a routine in the table.
    pub(crate) const fn routine(self) -> Option<usize> {
        self.0.checked_sub(FIRST)
    }
}

include!(concat!(env!("OUT_DIR"), "/names.rs"));
