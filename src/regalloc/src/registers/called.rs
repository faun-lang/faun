//! Finds which registers each call overwrites.
//!
//! The whole program is known, so each function is allocated after the
//! functions it calls. If a callee only uses two registers, its caller can
//! keep values in the others across the call. When functions call each other,
//! some call is allocated before its callee. That call is assumed to
//! overwrite every register that the calling convention lets it overwrite.

use barb::index::Pool;

use super::{Code, Flow, InstId, Terminator};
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

    /// Narrows the sets of the calls in `function` to what their callees use.
    /// This must run before `function` is allocated.
    pub(super) fn enter<R: Register>(&mut self, code: &Code<R>, flow: &Flow, function: FunctionId) {
        for &block in &flow.functions[function.index()] {
            for &at in code.instructions_in(block) {
                if let Some(callee) = code.instructions[at].calls {
                    let overwritten = self.overwritten(callee);
                    self.clobbers[at] &= overwritten;
                }
            }
        }
    }

    /// Records what a call of `function` overwrites. `written` contains the
    /// registers that its own allocation uses.
    pub(super) fn finish<R: Register>(
        &mut self,
        code: &Code<R>,
        flow: &Flow,
        function: FunctionId,
        mut written: RegSet,
    ) {
        for &block in &flow.functions[function.index()] {
            for &at in code.instructions_in(block) {
                written |= self.clobbers[at].union(code.instructions[at].scratch);
            }
            if let Terminator::Return {
                becomes: Some(next),
                ..
            } = code.blocks[block].terminator
            {
                written |= self.overwritten(next);
            }
        }
        self.writes[function.index()] = Some(written);
    }

    fn overwritten(&self, callee: FunctionId) -> RegSet {
        (self.writes.get(callee.index()).copied().flatten()).unwrap_or(RegSet::ALL)
    }
}
