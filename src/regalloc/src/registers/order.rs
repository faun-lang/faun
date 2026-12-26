//! Chooses the order in which blocks are allocated.
//!
//! A block copies its starting state from a predecessor, so at least one
//! predecessor should be allocated first. If that predecessor contains a
//! call, most values are in memory at its end. Another predecessor without a
//! call would then have to store its values to match. So a block also waits
//! for a predecessor without a call, unless that predecessor can only be
//! reached through the block.
//!
//! Callees are allocated before their callers, because a call only overwrites
//! the registers that its callee turned out to use.

use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};

use super::{BlockId, Code, Flow};
use crate::Register;

/// The allocation order of each function's blocks. A block is `heavy` if
/// it rarely runs or contains a call that overwrites most registers.
pub(super) fn allocation_order<R: Register>(
    code: &Code<R>,
    flow: &Flow,
    heavy: &[bool],
) -> Vec<Vec<BlockId>> {
    let mut functions: Vec<_> = flow
        .functions
        .iter()
        .map(|blocks| Vec::with_capacity(blocks.len()))
        .collect();
    Ordering::new(flow, heavy).run(|block| {
        functions[code.blocks[block].owner.index()].push(block);
    });
    functions
}

struct Ordering<'a> {
    flow: &'a Flow,
    heavy: &'a [bool],
    /// Indexed by block, as are `waiting` and `released`.
    done: Vec<bool>,
    /// The blocks to try again after each block is done.
    waiting: Vec<Vec<BlockId>>,
    /// Blocks that have an allocated predecessor and still wait for one that
    /// is not heavy.
    held: BTreeSet<BlockId>,
    /// Blocks that no longer wait, because nothing else could be allocated
    /// next.
    released: Vec<bool>,
    ready: BinaryHeap<Reverse<BlockId>>,
}

impl<'a> Ordering<'a> {
    fn new(flow: &'a Flow, heavy: &'a [bool]) -> Self {
        let count = heavy.len();
        Self {
            flow,
            heavy,
            done: vec![false; count],
            waiting: vec![Vec::new(); count],
            held: BTreeSet::new(),
            released: vec![false; count],
            ready: BinaryHeap::new(),
        }
    }

    fn run(mut self, mut emit: impl FnMut(BlockId)) {
        let blocks = (0..self.done.len()).map(BlockId::at);
        for block in blocks.clone() {
            self.take(block, &mut emit);
        }
        while let Some(block) = self.held.pop_first() {
            self.released[block.index()] = true;
            self.take(block, &mut emit);
        }
        // The remaining blocks are unreachable.
        blocks.filter(|block| !self.is_done(*block)).for_each(emit);
    }

    /// Adds `start` to the order if it has nothing to wait for, and then the
    /// blocks that were waiting for it.
    fn take(&mut self, start: BlockId, emit: &mut impl FnMut(BlockId)) {
        self.ready.push(Reverse(start));
        while let Some(Reverse(block)) = self.ready.pop() {
            if self.is_done(block) {
                continue;
            }
            let pending = self.pending_predecessors(block);
            if !pending.is_empty() {
                if self.has_done_predecessor(block) {
                    self.held.insert(block);
                }
                for from in pending {
                    self.waiting[from.index()].push(block);
                }
                continue;
            }
            self.done[block.index()] = true;
            self.held.remove(&block);
            emit(block);
            let waited = std::mem::take(&mut self.waiting[block.index()]);
            self.ready.extend(waited.into_iter().map(Reverse));
        }
    }

    fn is_done(&self, block: BlockId) -> bool {
        self.done[block.index()]
    }

    fn predecessors(&self, block: BlockId) -> impl Iterator<Item = BlockId> + use<'a> {
        let flow = self.flow;
        flow.incoming[block.index()].iter().map(|edge| edge.from)
    }

    fn has_done_predecessor(&self, block: BlockId) -> bool {
        self.predecessors(block).any(|from| self.is_done(from))
    }

    /// The predecessors that `block` still waits for. If none is done, it
    /// waits for all of them. After that it waits until one that isn't heavy
    /// is done, but not for a back edge. A released block doesn't wait for a
    /// second one.
    fn pending_predecessors(&self, block: BlockId) -> Vec<BlockId> {
        if !self.has_done_predecessor(block) {
            return self.predecessors(block).collect();
        }
        let light = || {
            (self.flow.incoming[block.index()].iter()).filter(|edge| !self.heavy[edge.from.index()])
        };
        if self.released[block.index()] || light().any(|edge| self.is_done(edge.from)) {
            return Vec::new();
        }
        (light().filter(|edge| !edge.closes_loop))
            .map(|edge| edge.from)
            .collect()
    }
}
