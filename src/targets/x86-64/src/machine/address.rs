//! Where an instruction reads or writes memory.

use faun_regalloc::{FrameSlot, RegSet};

use super::{Reg, frame_bytes};

/// The sum `base + index * 2^scale + displacement`.
///
/// Most instructions use it as an address. [`super::Inst::Lea`] writes the sum
/// itself to a register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Address {
    pub(crate) base: Reg,
    pub(crate) index: Option<Index>,
    pub(crate) displacement: i32,
}

/// The register's number, shifted left by `scale`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Index {
    pub(crate) reg: Reg,
    /// At most three.
    pub(crate) scale: u8,
}

impl Address {
    pub(crate) const fn at(base: Reg, displacement: i32) -> Self {
        Self {
            base,
            index: None,
            displacement,
        }
    }

    /// The same address with `reg * 2^scale` as its index.
    pub(crate) const fn indexed(self, reg: Reg, scale: u8) -> Self {
        Self {
            index: Some(Index { reg, scale }),
            ..self
        }
    }

    /// Returns the same sum with its registers in the order that takes the
    /// fewest bytes. It also moves `rsp` to the base, because an instruction
    /// has no way to name it as an index.
    pub(super) fn shortest(self) -> Self {
        let Some(Index { reg, scale: 0 }) = self.index else {
            return self;
        };
        // An address with `rbp` or `r13` as its base always has a
        // displacement, even of zero.
        let swaps =
            reg == Reg::Rsp || (self.displacement == 0 && self.base.low() == 5 && reg.low() != 5);
        if !swaps {
            return self;
        }
        Self {
            base: reg,
            ..self.indexed(self.base, 0)
        }
    }

    /// Returns how to reach the same memory after the constants in `added` were
    /// added to registers. After `add rcx, 8`, `[rcx]` becomes `[rcx - 8]`.
    pub(super) fn after_adding(self, added: &[(Reg, i32)]) -> Option<Self> {
        let mut displacement = self.displacement;
        for &(reg, by) in added {
            if reg == self.base {
                displacement = displacement.checked_sub(by)?;
            }
            if let Some(index) = self.index
                && index.reg == reg
            {
                displacement = displacement.checked_sub(by.checked_mul(1 << index.scale)?)?;
            }
        }
        Some(Self {
            displacement,
            ..self
        })
    }

    pub(super) fn registers(self) -> RegSet {
        let index = self.index.map(|index| index.reg);
        std::iter::once(self.base).chain(index).collect()
    }

    /// Whether an instruction can hold this. It has no way to name `rsp` as an
    /// index.
    pub(super) fn has_valid_banks(self) -> bool {
        let is_index =
            |index: Index| !index.reg.is_xmm() && index.reg != Reg::Rsp && index.scale <= 3;
        !self.base.is_xmm() && self.index.is_none_or(is_index)
    }
}

/// Memory that an instruction reads or writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Memory {
    At(Address),
    Frame(FrameSlot),
}

impl Memory {
    /// The address that the instruction holds.
    ///
    /// # Panics
    /// If the slot is over 2 GiB away, which [`super::Allocated`] never
    /// contains.
    pub(crate) fn address(self) -> Address {
        match self {
            Self::At(address) => address,
            Self::Frame(slot) => {
                let offset = frame_bytes(slot.number()).expect("a verified x86 frame slot");
                Address::at(Reg::Rsp, offset)
            }
        }
    }

    /// Does what [`Address::after_adding`] does. A slot moves with `rsp`.
    pub(super) fn after_adding(self, added: &[(Reg, i32)]) -> Option<Self> {
        match self {
            Self::At(address) => address.after_adding(added).map(Self::At),
            Self::Frame(_) => {
                let moved = added.iter().any(|&(reg, _)| reg == Reg::Rsp);
                (!moved).then_some(self)
            }
        }
    }

    pub(super) fn registers(self) -> RegSet {
        match self {
            Self::At(address) => address.registers(),
            Self::Frame(_) => RegSet::just(Reg::Rsp),
        }
    }

    pub(super) fn has_valid_banks(self) -> bool {
        match self {
            Self::At(address) => address.has_valid_banks(),
            Self::Frame(_) => true,
        }
    }
}

impl From<Address> for Memory {
    fn from(address: Address) -> Self {
        Self::At(address)
    }
}

impl From<FrameSlot> for Memory {
    fn from(slot: FrameSlot) -> Self {
        Self::Frame(slot)
    }
}
