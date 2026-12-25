//! Parts of code generation that a target with a register file uses.
//!
//! A new target of that kind provides a description of itself rather than an
//! allocator. Enter at [`registers`]. An allocation leaves moves on edges and
//! operands: [`parallel_copy`] orders them, and [`lowering`] says where they
//! go and where each function's frame is open.

pub mod layout;
#[cfg(test)]
mod layout_tests;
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

/// A set of registers, by number.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RegSet(u64);

impl RegSet {
    pub const EMPTY: Self = Self(0);
    pub const ALL: Self = Self(u64::MAX);

    #[must_use]
    pub fn of<R: Register>(regs: &[R]) -> Self {
        regs.iter().copied().collect()
    }

    #[must_use]
    pub fn just<R: Register>(reg: R) -> Self {
        Self(1 << reg.number())
    }

    /// The registers numbered `first` to `last`, and both of those.
    #[must_use]
    pub const fn numbered(first: u8, last: u8) -> Self {
        Self((u64::MAX >> (63 - last)) & (u64::MAX << first))
    }

    #[must_use]
    pub fn contains<R: Register>(self, reg: R) -> bool {
        self.intersects(Self::just(reg))
    }

    pub fn insert<R: Register>(&mut self, reg: R) {
        *self |= Self::just(reg);
    }

    pub fn remove<R: Register>(&mut self, reg: R) {
        *self = self.without(Self::just(reg));
    }

    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    #[must_use]
    pub const fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    #[must_use]
    pub const fn intersects(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }

    #[must_use]
    pub const fn is_subset(self, of: Self) -> bool {
        self.0 & !of.0 == 0
    }

    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// How many registers it holds.
    ///
    /// # Panics
    ///
    /// Never, since a set holds at most 64.
    #[must_use]
    pub fn len(self) -> usize {
        usize::try_from(self.0.count_ones()).expect("at most 64 registers")
    }
}

impl std::ops::BitOrAssign for RegSet {
    fn bitor_assign(&mut self, other: Self) {
        *self = self.union(other);
    }
}

impl std::ops::BitAndAssign for RegSet {
    fn bitand_assign(&mut self, other: Self) {
        *self = self.intersection(other);
    }
}

impl<R: Register> FromIterator<R> for RegSet {
    fn from_iter<I: IntoIterator<Item = R>>(regs: I) -> Self {
        let mut set = Self::EMPTY;
        for reg in regs {
            set.insert(reg);
        }
        set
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

/// Where a function's spill slots and the registers it saves for its caller
/// lie in its frame, in words past its outgoing area.
///
/// The slots read and written most come first, so that they take the
/// shortest offsets.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FrameOrder {
    slots: u32,
    saved: u32,
    saved_at: u32,
}

impl FrameOrder {
    pub(crate) const fn new(slots: u32, saved: u32, saved_at: u32) -> Self {
        Self {
            slots,
            saved,
            saved_at,
        }
    }

    /// Slot zero breaks cycles of copies and is seldom used, so it is last.
    #[must_use]
    pub const fn slot(self, slot: FrameSlot) -> u32 {
        let at = match slot.number().checked_sub(1) {
            Some(at) => at,
            None => self.slots.saturating_sub(1),
        };
        if at < self.saved_at {
            at
        } else {
            at + self.saved
        }
    }

    /// The word of the saved register at position `at`.
    #[must_use]
    pub const fn saved(self, at: u32) -> u32 {
        self.saved_at + at
    }

    #[must_use]
    pub const fn words(self) -> u32 {
        self.slots + self.saved
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_run_of_registers_includes_both_ends() {
        let numbers = |set: RegSet| {
            (0..64)
                .filter(|at| set.0 >> at & 1 == 1)
                .collect::<Vec<_>>()
        };
        assert_eq!(numbers(RegSet::numbered(3, 5)), [3, 4, 5]);
        assert_eq!(numbers(RegSet::numbered(63, 63)), [63]);
        assert_eq!(RegSet::numbered(0, 63), RegSet::ALL);
    }

    #[test]
    fn frame_order_puts_saved_registers_among_slots_and_slot_zero_last() {
        let order = FrameOrder::new(4, 2, 1);
        let words: Vec<_> = (0..4).map(|slot| order.slot(FrameSlot::at(slot))).collect();
        assert_eq!(words, [5, 0, 3, 4]);
        assert_eq!([order.saved(0), order.saved(1), order.words()], [1, 2, 6]);
    }
}
