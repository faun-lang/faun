//! The order in which blocks are allocated.
//!
//! A block allocated before all its predecessors makes each of them move
//! values to match it. One allocated after only heavy predecessors makes the
//! light edge move back what they moved out around their calls. So a block
//! waits for a predecessor, and for a light one if it can be reached without
//! the block. A function comes after those it calls, because a call
//! overwrites only what the allocation of its callee writes.

use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};

use super::{BlockId, Code, Flow, Terminator};
use crate::{FunctionId, Register};

pub(super) fn allocation_order<R: Register>(
    code: &Code<R>,
    flow: &Flow,
    heavy: &[bool],
) -> Vec<BlockId> {
    let mut order = Ordering::new(flow, heavy).run();
    let rank = callees_first(code, flow);
    order.sort_by_key(|&block| rank[code.blocks[block].owner.index()]);
    order
}

/// Each function's place in an order that has callees before callers, where
/// they do not call each other.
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
    /// Every list here is indexed by block.
    done: Vec<bool>,
    /// The blocks to look at again once each block is done.
    waiting: Vec<Vec<BlockId>>,
    /// Those that wait only for a light predecessor, and could go now.
    held: BTreeSet<BlockId>,
    /// Those no longer to wait for one, because they wait for each other.
    released: Vec<bool>,
    marks: Marks,
    order: Vec<BlockId>,
}

/// The blocks seen by the latest of several searches.
struct Marks {
    seen: Vec<u32>,
    search: u32,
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
            marks: Marks {
                seen: vec![0; count],
                search: 0,
            },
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
        // What is left is reached from nowhere.
        let Self {
            mut order, done, ..
        } = self;
        order.extend(blocks.filter(|block| !done[block.index()]));
        order
    }

    /// Adds `start` to the order if it waits for nothing, and then the blocks
    /// that waited for it.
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

    /// The predecessors `block` waits for: any where none is done, and
    /// otherwise the light ones it does not lead to, unless one is done.
    fn pending_predecessors(&mut self, block: BlockId) -> Vec<BlockId> {
        if !self.has_done_predecessor(block) {
            return self.predecessors(block).collect();
        }
        let light = || (self.predecessors(block)).filter(|from| !self.heavy[from.index()]);
        if self.released[block.index()] || light().any(|from| self.is_done(from)) {
            return Vec::new();
        }
        let mut pending: Vec<_> = light().collect();
        if !pending.is_empty() {
            self.marks.search_from(block, &self.flow.forward);
            pending.retain(|&from| !self.marks.has(from));
        }
        pending
    }
}

impl Marks {
    fn search_from(&mut self, block: BlockId, successors: &[[Option<BlockId>; 2]]) {
        self.search += 1;
        let targets = |block: BlockId| successors[block.index()].into_iter().flatten();
        let mut stack: Vec<_> = targets(block).collect();
        while let Some(next) = stack.pop() {
            if !self.has(next) {
                self.seen[next.index()] = self.search;
                stack.extend(targets(next));
            }
        }
    }

    fn has(&self, block: BlockId) -> bool {
        self.seen[block.index()] == self.search
    }
}
