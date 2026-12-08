//! Addressable stack memory. [`Op::Frame`] reserves bytes of the frame of
//! the function it is in, and a function's frame is laid out when it is
//! compiled: [`FrameLayout`] gives each such operation a fixed offset among
//! the function's slots, and the function a fixed number of bytes of them.

use super::{Op, Program, RegionId, ValueId};

/// The most bytes of slots one function's frame may have.
///
/// x86-64 Linux reports a stack overflow for a fault at most 64 KiB above
/// the stack pointer. A cap well below that keeps the whole frame, with its
/// spills and call area, within reach, so deep recursion still faults on the
/// guard and is reported, only a little sooner than without slots.
pub const FRAME_LIMIT: u32 = 4096;

/// Whose frame a frame address points into.
///
/// A function's own slot may be passed to a call, where the callee's
/// parameter borrows it, but never to a call that leaves the function, as a
/// jump does: that would pop the frame it points into. A borrowed address
/// lies in an outer frame and may be passed on to any call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Slot {
    /// In the frame of the function the value is in.
    Own,
    /// In a caller's frame, received as a parameter.
    Borrowed,
}

/// A power of two, in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Alignment {
    log2: u8,
}

impl Alignment {
    pub const BYTE: Self = Self { log2: 0 };

    /// `bytes`, where it is a power of two.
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

/// Where each [`Op::Frame`] of one function lies among its slots.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FrameLayout {
    /// Sorted by value.
    offsets: Vec<(ValueId, u32)>,
    bytes: u32,
}

impl FrameLayout {
    /// The slots of the function whose body is `body`, in the order they are
    /// written. The first is at offset zero, which a target aligns to its word.
    #[must_use]
    pub fn of(program: &Program, body: RegionId) -> Self {
        let mut layout = Self::default();
        for (op, results) in program.walk_within(body) {
            let (&Op::Frame { bytes, align }, &[slot]) = (op, results) else {
                continue;
            };
            let at = (layout.bytes)
                .checked_next_multiple_of(align.bytes())
                .unwrap_or(u32::MAX);
            layout.offsets.push((slot, at));
            layout.bytes = at.saturating_add(bytes);
        }
        layout.offsets.sort_unstable_by_key(|&(slot, _)| slot);
        layout
    }

    /// The offset of the slot whose address is `slot`.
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

    /// How many bytes the slots take, at most [`FRAME_LIMIT`] in a valid program.
    #[must_use]
    pub const fn bytes(&self) -> u32 {
        self.bytes
    }
}
