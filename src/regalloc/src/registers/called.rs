//! Which registers each call overwrites.
//!
//! Every function and call of the program is known, so functions are
//! allocated after those they call. A call then overwrites only what its
//! callee's allocation writes, and its caller keeps values in the rest.
//! Functions that call each other are allocated in no useful order: a call
//! of one not yet finished overwrites every register a call may.

use barb::index::Pool;

use super::{Block, BlockId, Code, InstId, RegSet, Register, Terminator};
use crate::FunctionId;

pub(super) struct Called {
    /// Each function's blocks, in order.
    blocks: Vec<Vec<BlockId>>,
    /// What each instruction overwrites, narrowed as its function is entered.
    clobbers: Pool<InstId, RegSet>,
    /// What a call of each finished function may overwrite.
    writes: Vec<Option<RegSet>>,
}

impl Called {
    pub(super) fn new<R: Register>(code: &Code<R>) -> Self {
        let functions = super::function_count(code);
        let mut blocks = vec![Vec::new(); functions];
        for (id, block) in code.blocks.iter_enumerated() {
            blocks[block.owner.index()].push(id);
        }
        Self {
            blocks,
            clobbers: code.instructions.iter().map(|inst| inst.clobbers).collect(),
            writes: vec![None; functions],
        }
    }

    pub(super) fn blocks(&self, function: FunctionId) -> &[BlockId] {
        &self.blocks[function.index()]
    }

    pub(super) fn clobbers(&self, instruction: InstId) -> RegSet {
        self.clobbers[instruction]
    }

    /// Reorder `order`, in which `owner` names the function of each block, so
    /// that a function comes after those it calls.
    pub(super) fn callees_first<R: Register>(
        &self,
        code: &Code<R>,
        order: &mut [usize],
        owner: impl Fn(usize) -> FunctionId,
    ) {
        let calls: Vec<Vec<FunctionId>> = (self.blocks.iter())
            .map(|blocks| {
                let called = |&id: &BlockId| called_in(code, &code.blocks[id]);
                blocks.iter().flat_map(called).collect()
            })
            .collect();
        let mut rank = vec![0; calls.len()];
        for (at, function) in barb::rounds(&calls).into_iter().flatten().enumerate() {
            rank[function.index()] = at;
        }
        order.sort_by_key(|&at| rank[owner(at).index()]);
    }

    /// Narrow what the calls in `function` overwrite, before it is allocated.
    pub(super) fn enter<R: Register>(&mut self, code: &Code<R>, function: FunctionId) {
        for &id in &self.blocks[function.index()] {
            for &at in &code.order[code.blocks[id].instructions.range()] {
                let inst = &code.instructions[at];
                if let Some(callee) = inst.calls {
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
        function: FunctionId,
        mut written: RegSet,
    ) {
        for &id in &self.blocks[function.index()] {
            let block = &code.blocks[id];
            for &at in &code.order[block.instructions.range()] {
                let scratch = code.instructions[at].scratch;
                written = written.union(self.clobbers[at]).union(scratch);
            }
            if let Terminator::Return {
                becomes: Some(next),
                ..
            } = block.terminator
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

fn called_in<R: Register>(code: &Code<R>, block: &Block<R>) -> impl Iterator<Item = FunctionId> {
    let becomes = match block.terminator {
        Terminator::Return { becomes, .. } => becomes,
        _ => None,
    };
    code.order[block.instructions.range()]
        .iter()
        .filter_map(|&at| code.instructions[at].calls)
        .chain(becomes)
}
