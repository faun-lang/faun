//! Memory in a function's stack frame.
//!
//! [`Op::Frame`] reserves bytes in the frame of the function that contains it.
//! [`FrameLayout`] gives each such reservation, called a slot, a fixed offset,
//! so the total size is known when the function is compiled.

use super::{Class, Exit, Op, Program, RegionId, ValueId};

/// The most bytes of slots that one function's frame can have.
///
/// x86-64 Linux reports a stack overflow if the faulting address is at most 64
/// KiB above the stack pointer. This limit is far below that, so that the whole
/// frame is in reach, including its spills and call area. Deep recursion then
/// still faults on the guard page and is reported, only slightly earlier than
/// without slots.
pub const FRAME_LIMIT: u32 = 4096;

/// The frame that a slot's address points into.
///
/// A function can pass its own slot to a call, and the callee's parameter then
/// borrows it. It can't pass its own slot to a tail call, which removes the
/// frame that the slot is in. A borrowed slot is in an outer frame, so it can
/// be passed to any call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Slot {
    /// The frame of the function that has the value.
    Own,
    /// A caller's frame. The address was received as a parameter.
    Borrowed,
}

/// An alignment in bytes, which is always a power of two.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Alignment {
    log2: u8,
}

impl Alignment {
    pub const BYTE: Self = Self { log2: 0 };

    /// Creates an alignment of `bytes`, or returns `None` if that isn't a power
    /// of two.
    ///
    /// # Panics
    /// Never: a power of two of 32 bits has fewer than 32 zeros below its one.
    #[must_use]
    pub fn new(bytes: u32) -> Option<Self> {
        bytes.is_power_of_two().then(|| Self {
            log2: u8::try_from(bytes.trailing_zeros()).expect("fewer than 32 bits"),
        })
    }

    #[must_use]
    pub const fn bytes(self) -> u32 {
        1 << self.log2
    }
}

/// The offset of each [`Op::Frame`] of one function.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FrameLayout {
    /// Sorted by value.
    offsets: Vec<(ValueId, u32)>,
    bytes: u32,
}

impl FrameLayout {
    /// Lays out the slots of the function whose body is `body`, in the order
    /// they appear. The first is at offset zero, which a target aligns to its
    /// word.
    ///
    /// Only one arm of a branch runs, so the slots of both take the same bytes,
    /// unless an address may leave the arm that made it.
    #[must_use]
    pub fn of(program: &Program, body: RegionId) -> Self {
        let mut layout = Self::default();
        layout.bytes = layout.place(program, body, 0);
        layout.offsets.sort_unstable_by_key(|&(slot, _)| slot);
        layout
    }

    /// Places the slots of a region from `at` on, and returns where they end.
    fn place(&mut self, program: &Program, region: RegionId, mut at: u32) -> u32 {
        for (op, results) in program.walk(region) {
            match *op {
                Op::Frame { bytes, align } => {
                    let start = at
                        .checked_next_multiple_of(align.bytes())
                        .unwrap_or(u32::MAX);
                    self.offsets.push((results[0], start));
                    at = start.saturating_add(bytes);
                }
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    let end = self.place(program, then_region, at);
                    let is_shared = end == at
                        || [then_region, else_region].map(|arm| keeps(program, arm)) == [true; 2];
                    let start = if is_shared { at } else { end };
                    at = end.max(self.place(program, else_region, start));
                }
                Op::Loop { body, .. } => at = self.place(program, body, at),
                _ => {}
            }
        }
        at
    }

    /// Returns the offset of the slot whose address is `slot`.
    ///
    /// # Panics
    /// If no [`Op::Frame`] of this function returns `slot`.
    #[must_use]
    pub fn offset(&self, slot: ValueId) -> u32 {
        let at = self
            .offsets
            .binary_search_by_key(&slot, |&(value, _)| value)
            .expect("a slot of this function");
        self.offsets[at].1
    }

    /// Returns the total size of the slots, which is at most [`FRAME_LIMIT`] in
    /// a valid program.
    #[must_use]
    pub const fn bytes(&self) -> u32 {
        self.bytes
    }
}

/// Whether no address of a slot leaves the arm of a branch, as its value or to
/// a loop that the branch is in.
fn keeps(program: &Program, arm: RegionId) -> bool {
    let passes_none = |region| {
        let mut passed = program.outgoing(region).iter();
        !passed.any(|&value| program.class(value) == Class::Frame(Slot::Own))
    };
    passes_none(arm) && keeps_from_loops(program, arm, &passes_none)
}

/// Whether nothing under `region` passes a slot to a loop outside it.
fn keeps_from_loops(
    program: &Program,
    region: RegionId,
    passes_none: &impl Fn(RegionId) -> bool,
) -> bool {
    program.walk(region).all(|(op, _)| match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => [then_region, else_region].into_iter().all(|arm| {
            let exit = program.region(arm).terminator.map(|last| last.exit);
            (exit == Some(Exit::Yield) || passes_none(arm))
                && keeps_from_loops(program, arm, passes_none)
        }),
        _ => true,
    })
}
