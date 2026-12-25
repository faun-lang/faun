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

use super::{BlockId, Code, Flow, Terminator};
use crate::{FunctionId, Register};

/// The blocks of a function, in the order to allocate them.
pub(super) struct FunctionOrder {
    pub(super) function: FunctionId,
    pub(super) blocks: Vec<BlockId>,
}

/// A block is `heavy` if it rarely runs, or contains a call that overwrites
/// most registers.
pub(super) fn allocation_order<R: Register>(
    code: &Code<R>,
    flow: &Flow,
    heavy: &[bool],
) -> Vec<FunctionOrder> {
    let mut functions: Vec<_> = (0..flow.functions.len())
        .map(|at| FunctionOrder {
            function: FunctionId::at(at),
            blocks: Vec::with_capacity(flow.functions[at].len()),
        })
        .collect();
    for block in Ordering::new(flow, heavy).run() {
        functions[code.blocks[block].owner.index()]
            .blocks
            .push(block);
    }
    let rank = callees_first(code, flow);
    functions.sort_by_key(|order| rank[order.function.index()]);
    functions
}

/// The position of each function in an order that puts callees before
/// callers. Functions that call each other are next to each other, in any
/// order.
fn callees_first<R: Register>(code: &Code<R>, flow: &Flow) -> Vec<usize> {
    let calls: Vec<Vec<FunctionId>> = (flow.functions.iter())
        .map(|blocks| blocks.iter().flat_map(|&id| called_in(code, id)).collect())
        .collect();
    let mut rank = vec![0; calls.len()];
    for (at, function) in barb::rounds(&calls).into_iter().flatten().enumerate() {
        rank[function.index()] = at;
    }
    rank
}

fn called_in<R: Register>(code: &Code<R>, block: BlockId) -> impl Iterator<Item = FunctionId> {
    let becomes = match code.blocks[block].terminator {
        Terminator::Return { becomes, .. } => becomes,
        _ => None,
    };
    (code.instructions_in(block).iter())
        .filter_map(|&at| code.instructions[at].calls)
        .chain(becomes)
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
    order: Vec<BlockId>,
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
            order: Vec::with_capacity(count),
        }
    }

    fn run(mut self) -> Vec<BlockId> {
        let blocks = (0..self.done.len()).map(BlockId::at);
        for block in blocks.clone() {
            self.take(block);
        }
        while let Some(block) = self.held.pop_first() {
            self.released[block.index()] = true;
            self.take(block);
        }
        // The remaining blocks are unreachable.
        let Self {
            mut order, done, ..
        } = self;
        order.extend(blocks.filter(|block| !done[block.index()]));
        order
    }

    /// Adds `start` to the order if it has nothing to wait for, and then the
    /// blocks that were waiting for it.
    fn take(&mut self, start: BlockId) {
        let mut ready = BinaryHeap::from([Reverse(start)]);
        while let Some(Reverse(block)) = ready.pop() {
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
            self.order.push(block);
            let waited = std::mem::take(&mut self.waiting[block.index()]);
            ready.extend(waited.into_iter().map(Reverse));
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
