//! The optional memory routines that a target can provide in addition to
//! `grow`.
//!
//! A target provides those that its system supports, and the runtime works
//! without the others. If `map` or `remap` fails, it returns an address so near
//! the top of the address space that no block fits above it. `grow` reports
//! failure in the same way.
//!
//! New bytes are always zero, whether they come from a mapping or from growing
//! the heap, so the runtime doesn't clear them. `docs/memory.md` explains how
//! the runtime uses these routines.

use super::{Parameter, Returns, Routine};
use crate::ir::Class;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemoryRoutine {
    /// `map(bytes)`: create a new mapping of at least `bytes` at any address.
    /// It consists of whole pages filled with zeros.
    Map,
    /// `unmap(at, bytes)`: return the pages that hold `bytes` from `at` to the
    /// system. They can be all or part of what `map` or `remap` returned.
    Unmap,
    /// `remap(at, bytes, new_bytes)`: resize the pages at `at`, which are all
    /// or part of a mapping, to hold `new_bytes`.
    ///
    /// The first bytes are kept and any new ones are zero. The system may move
    /// the pages to another address without copying their bytes. The old
    /// address is then no longer mapped.
    Remap,
    /// `huge_pages(at, held, bytes)`: announce that the program is about to
    /// fill the pages at `at`, which hold `bytes`.
    ///
    /// All bytes after the first `held` are new. The system may use larger
    /// pages for them, and may write zeros to the new bytes.
    HugePages,
    /// `set_heap_end(at)`: move the end of the heap to `at`, and return where
    /// the heap ends now. The heap starts at the end of the image.
    ///
    /// If the system can't move the end, the result is the old end. If `at` is
    /// zero, the end is returned without moving it. Added bytes are zero, and
    /// removed bytes are returned to the system.
    SetHeapEnd,
}

impl MemoryRoutine {
    pub const ALL: [Self; 5] = [
        Self::Map,
        Self::Unmap,
        Self::Remap,
        Self::HugePages,
        Self::SetHeapEnd,
    ];

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Map => "map",
            Self::Unmap => "unmap",
            Self::Remap => "remap",
            Self::HugePages => "huge_pages",
            Self::SetHeapEnd => "set_heap_end",
        }
    }

    #[must_use]
    pub fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|routine| routine.name() == name)
    }

    pub(super) fn routine(self) -> Routine {
        let word = Parameter::Scalar(Class::Word);
        let address = Parameter::Scalar(Class::Address);
        let an_address = Returns::Value(Class::Address);
        match self {
            Self::Map => Routine::new(self.name(), &[word], an_address),
            Self::Unmap => Routine::new(self.name(), &[address, word], Returns::Unit),
            Self::Remap => Routine::new(self.name(), &[address, word, word], an_address),
            Self::HugePages => Routine::new(self.name(), &[address, word, word], Returns::Unit),
            Self::SetHeapEnd => Routine::new(self.name(), &[address], an_address),
        }
    }
}
