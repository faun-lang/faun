//! What the runtime asks of the system's memory, beyond `grow`.
//!
//! Each target provides what its system can. `map` and `remap` report
//! failure by an address so near the top of the address space that no block
//! fits above it, as `grow` does, and the runtime then does without them;
//! a target without a routine does not provide it. Fresh bytes,
//! from a mapping or from growth, are zero, so the runtime fills no zeros
//! there. Why: `docs/memory.md`.

use super::{Parameter, Returns, Routine};
use crate::ir::Class;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemoryRoutine {
    /// `map(bytes)`: a mapping of its own of at least `bytes`, anywhere,
    /// whole pages of zeros.
    Map,
    /// `unmap(at, bytes)`: give back the pages holding `bytes` from `at`, all
    /// or part of what `map` or `remap` returned.
    Unmap,
    /// `remap(at, bytes, new_bytes)`: the pages at `at`, all or part of a
    /// mapping, holding `new_bytes`, their first bytes kept and the rest zero. It may move, by moving pages
    /// rather than bytes; the old address is then no longer mapped.
    Remap,
    /// `huge_pages(at, held, bytes)`: the program is about to fill the pages
    /// at `at`, which hold `bytes`, all fresh past the first `held`. The
    /// system may give it larger pages for them, and may write zeros to the
    /// fresh ones.
    HugePages,
    /// `set_heap_end(at)`: move the end of the heap, which grows from where
    /// the image ends, to `at`, and return where it ends now, which is where
    /// it ended where the system could not. Zero only asks where it ends.
    /// Bytes added are zero, and bytes taken off are given back.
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
