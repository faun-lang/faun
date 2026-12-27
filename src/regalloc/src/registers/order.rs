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

use super::{BlockId, Flow};
use crate::FunctionId;

/// Scratch for one function at a time. Blocks belong to just one function,
/// so the block-indexed tables only need initialization once per scan.
pub(super) struct Ordering<'a> {
    flow: &'a Flow,
    done: Vec<bool>,
    /// Each block heads a list of blocks to retry when it is done.
    heads: Vec<usize>,
    waiting: Vec<(BlockId, usize)>,
    /// Blocks with an allocated predecessor that still wait for a light one.
    held: BTreeSet<BlockId>,
    ready: BinaryHeap<Reverse<BlockId>>,
    order: Vec<BlockId>,
}

impl<'a> Ordering<'a> {
    pub(super) fn new(flow: &'a Flow) -> Self {
        let count = flow.incoming.len();
        Self {
            flow,
            done: vec![false; count],
            heads: vec![usize::MAX; count],
            waiting: Vec::new(),
            held: BTreeSet::new(),
            ready: BinaryHeap::new(),
            order: Vec::new(),
        }
    }

    /// A heavy block rarely runs or contains a call that overwrites most registers.
    pub(super) fn blocks(&mut self, function: FunctionId, heavy: &[bool]) -> &[BlockId] {
        let blocks = &self.flow.functions[function.index()];
        // In forward-only code every predecessor has already been visited.
        if blocks.len() <= 1
            || blocks.iter().all(|&id| {
                self.flow.incoming[id.index()]
                    .iter()
                    .all(|edge| edge.from < id)
            })
        {
            return blocks;
        }
        self.waiting.clear();
        self.order.clear();
        for &block in blocks {
            self.take(block, heavy, false);
        }
        while let Some(block) = self.held.pop_first() {
            self.take(block, heavy, true);
        }
        if self.order.len() < blocks.len() {
            // The remaining blocks are unreachable.
            self.order
                .extend(blocks.iter().copied().filter(|id| !self.done[id.index()]));
        }
        &self.order
    }

    /// Adds `start` if it has nothing to wait for, then retries its waiters.
    fn take(&mut self, start: BlockId, heavy: &[bool], released: bool) {
        if self.is_done(start) || (!released && self.wait(start, heavy)) {
            return;
        }
        self.emit(start);
        while let Some(Reverse(block)) = self.ready.pop() {
            if !self.is_done(block) && !self.wait(block, heavy) {
                self.emit(block);
            }
        }
    }

    fn emit(&mut self, block: BlockId) {
        self.done[block.index()] = true;
        self.held.remove(&block);
        self.order.push(block);
        let mut head = self.heads[block.index()];
        while let Some(&(waiter, next)) = self.waiting.get(head) {
            self.ready.push(Reverse(waiter));
            head = next;
        }
    }

    fn is_done(&self, block: BlockId) -> bool {
        self.done[block.index()]
    }

    /// Wait for any predecessor, then a light one unless it closes a loop.
    fn wait(&mut self, block: BlockId, heavy: &[bool]) -> bool {
        let incoming = &self.flow.incoming[block.index()];
        let started = incoming.iter().any(|edge| self.is_done(edge.from));
        if started
            && incoming
                .iter()
                .any(|edge| !heavy[edge.from.index()] && self.is_done(edge.from))
        {
            return false;
        }
        let mut waiting = false;
        for edge in incoming {
            if started && (heavy[edge.from.index()] || edge.closes_loop) {
                continue;
            }
            let head = &mut self.heads[edge.from.index()];
            self.waiting.push((block, *head));
            *head = self.waiting.len() - 1;
            waiting = true;
        }
        if started && waiting {
            self.held.insert(block);
        }
        waiting
    }
}
