//! Which registers each call overwrites.
//!
//! Every function and call of the program is known, so functions are
//! allocated after those they call. A call then overwrites only what its
//! callee's allocation writes, and its caller keeps values in the rest.
//! Functions that call each other are allocated in no useful order: a call
//! of one not yet finished overwrites every register a call may.

use barb::index::Pool;

use super::{Code, Flow, InstId, Terminator};
use crate::{FunctionId, RegSet, Register};

/// What each instruction overwrites besides its result.
pub(super) type Clobbers = Pool<InstId, RegSet>;

pub(super) struct Called {
    /// Those of a call are narrowed as its function is entered.
    clobbers: Clobbers,
    /// What a call of each finished function may overwrite.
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

    /// Narrow what the calls in `function` overwrite, before it is allocated.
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

    /// Record that `function`, now allocated, writes `written` itself.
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
