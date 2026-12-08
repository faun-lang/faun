//! What the runtime asks of the system's memory, beyond `grow`.
//!
//! Each target provides what its system can. `map`, `remap` and `reserve` report
//! failure by an address so near the top of the address space that no block
//! fits above it, as `grow` does, and the runtime then does without them;
//! a target without a routine does not provide it. Fresh bytes,
//! from a mapping or from growth, are zero, so the runtime fills no zeros
//! there. Why: `notes/machine/system-memory.md`.

use super::{Parameter, Returns, Routine};
use crate::ir::Class;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemoryRoutine {
    /// `map(bytes)`: a mapping of its own of at least `bytes`, anywhere,
    /// whole pages of zeros.
    Map,
    /// `unmap(at, bytes)`: give back the whole mapping `map` or `remap`
    /// returned at `at` for `bytes`.
    Unmap,
    /// `remap(at, bytes, new_bytes)`: the mapping at `at` holding `new_bytes`,
    /// its first bytes kept and the rest zero. It may move, by moving pages
    /// rather than bytes; the old address is then no longer mapped.
    Remap,
    /// `set_heap_end(at)`: move the end of the heap, which grows from where
    /// the image ends, to `at`, and return where it ends now, which is where
    /// it ended where the system could not. Zero only asks where it ends.
    /// Bytes added are zero, and bytes taken off are given back.
    SetHeapEnd,
    /// `reserve(bytes)`: a range of at least `bytes` addresses of its own,
    /// whole pages, anywhere, that nothing may read or write until it is
    /// committed.
    Reserve,
    /// `commit(at, bytes)`: let the whole pages from `at`, inside a range
    /// `reserve` returned, be read and written, as zeros, and return zero;
    /// or return another word where the system has not the memory.
    Commit,
    /// `decommit(at, bytes)`: give back the whole committed pages from `at`
    /// and keep their addresses reserved.
    Decommit,
}

impl MemoryRoutine {
    pub const ALL: [Self; 7] = [
        Self::Map,
        Self::Unmap,
        Self::Remap,
        Self::SetHeapEnd,
        Self::Reserve,
        Self::Commit,
        Self::Decommit,
    ];

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Map => "map",
            Self::Unmap => "unmap",
            Self::Remap => "remap",
            Self::SetHeapEnd => "set_heap_end",
            Self::Reserve => "reserve",
            Self::Commit => "commit",
            Self::Decommit => "decommit",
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
            Self::Map | Self::Reserve => Routine::new(self.name(), &[word], an_address),
            Self::Unmap | Self::Decommit => {
                Routine::new(self.name(), &[address, word], Returns::Unit)
            }
            Self::Remap => Routine::new(self.name(), &[address, word, word], an_address),
            Self::SetHeapEnd => Routine::new(self.name(), &[address], an_address),
            Self::Commit => {
                Routine::new(self.name(), &[address, word], Returns::Value(Class::Word))
            }
        }
    }
}
