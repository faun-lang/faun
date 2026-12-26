//! Finds which registers each call overwrites.
//!
//! The whole program is known, so each function is allocated after the
//! functions it calls. If a callee only uses two registers, its caller can
//! keep values in the others across the call. When functions call each other,
//! some call is allocated before its callee. That call is assumed to
//! overwrite every register that the calling convention lets it overwrite.

use barb::index::Pool;

use super::{Code, Inst, InstId};
use crate::{FunctionId, RegSet, Register};

/// The registers that each instruction overwrites, apart from its scratch
/// registers and its result's.
pub(super) type Clobbers = Pool<InstId, RegSet>;

pub(super) struct Called {
    /// A call's set is narrowed when the function that contains it is
    /// entered.
    clobbers: Clobbers,
    /// The registers that calling each function may overwrite, once the
    /// function is allocated.
    writes: Vec<Option<RegSet>>,
}

impl Called {
    pub(super) fn new<R: Register>(code: &Code<R>) -> Self {
        Self {
            clobbers: code.instructions.iter().map(|inst| inst.clobbers).collect(),
            writes: vec![None; code.function_count()],
        }
    }

    pub(super) const fn clobbers(&self) -> &Clobbers {
        &self.clobbers
    }

    pub(super) fn into_clobbers(self) -> Clobbers {
        self.clobbers
    }

    /// Resolve a call as the hazard pass visits it. Scratch registers
    /// are overwritten too, but the scan needs them separately.
    pub(super) fn resolve(&mut self, at: InstId, inst: &Inst) -> RegSet {
        if let Some(callee) = inst.calls {
            let overwritten = self.overwritten(callee);
            self.clobbers[at] &= overwritten;
        }
        self.clobbers[at].union(inst.scratch)
    }

    pub(super) fn finish(&mut self, function: FunctionId, written: RegSet) {
        self.writes[function.index()] = Some(written);
    }

    pub(super) fn overwritten(&self, callee: FunctionId) -> RegSet {
        (self.writes.get(callee.index()).copied().flatten()).unwrap_or(RegSet::ALL)
    }
}
