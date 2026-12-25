//! How far ahead each value's next read is, counting loops.
//!
//! When registers run out, the value whose next read is furthest ahead is
//! the one to spill, because it is the longest time before it has to be
//! reloaded. Leaving a loop costs as much as a long path, so a value read
//! after a loop is evicted ahead of one read inside the loop.

use std::collections::VecDeque;

use super::flow::Loops;
use super::{BlockId, BlockPoints, Code, Flow, Liveness, Point, VReg, successors};
use crate::Register;

pub(super) const LOOP_EXIT_COST: u32 = 1 << 16;

pub(super) const NEVER: u32 = u32::MAX;

pub(super) struct Distances {
    /// Where each block's part of `out` starts.
    starts: Vec<usize>,
    /// How far beyond each block's terminator the values live there are
    /// read, in the order of its live values.
    out: Vec<u32>,
    /// Absolute next read in the current block, or a point beyond its end.
    /// A point plus a loop penalty can exceed u32 even for a valid distance.
    reads: Vec<u64>,
    /// Later reads hidden by the current instruction and those still ahead.
    later: Vec<u64>,
}

impl Distances {
    pub(super) fn new<R: Register>(code: &Code<R>, liveness: &Liveness, flow: &Flow) -> Self {
        let mut starts = Vec::with_capacity(code.blocks.len());
        let mut slots = 0;
        for layout in &liveness.blocks {
            starts.push(slots);
            slots += liveness.live(layout.terminator).len();
        }
        let costs = exit_costs(code, &flow.loops);
        let mut distances = Self {
            starts,
            out: vec![NEVER; slots],
            reads: vec![u64::MAX; code.values],
            later: Vec::new(),
        };
        distances.solve(code, liveness, &costs, flow);
        distances
    }

    /// Push each block's entry distances back to its predecessors. In DFS
    /// finish order only cycles need to revisit a block.
    fn solve<R: Register>(
        &mut self,
        code: &Code<R>,
        liveness: &Liveness,
        costs: &[[u32; 2]],
        flow: &Flow,
    ) {
        let mut pending = VecDeque::from(flow.finished.clone());
        let mut queued = vec![true; code.blocks.len()];
        while let Some(id) = pending.pop_front() {
            queued[id.index()] = false;
            let incoming = &flow.incoming[id.index()];
            if incoming.is_empty() {
                continue;
            }
            let layout = &liveness.blocks[id.index()];
            self.entry_reads(code, liveness, layout);
            for edge in incoming {
                let from = edge.from;
                let at = from.index();
                let targets = successors(code.blocks[from].terminator);
                let side = usize::from(targets[0] != Some(id));
                let cost = costs[at][side].saturating_add(1);
                if self.relax(liveness, from, layout.entry, cost) && !queued[at] {
                    queued[at] = true;
                    pending.push_back(from);
                }
            }
            self.clear(liveness, layout.entry);
        }
    }

    fn seed<R: Register>(&mut self, code: &Code<R>, liveness: &Liveness, layout: &BlockPoints) {
        let end = layout.terminator;
        let out = &self.out[self.starts[layout.block.index()]..];
        for (value, &distance) in liveness.live(end).iter().zip(out) {
            self.reads[value.index()] = u64::from(end.0) + u64::from(distance);
        }
        for value in code.read_at_end(layout.block) {
            self.reads[value.index()] = u64::from(end.0);
        }
    }

    /// A definition cuts off a read from preceding blocks. This leaves just
    /// the live inputs in the table, even when an edge passes arguments.
    fn entry_reads<R: Register>(
        &mut self,
        code: &Code<R>,
        liveness: &Liveness,
        layout: &BlockPoints,
    ) {
        self.seed(code, liveness, layout);
        for points in layout.instructions.iter().rev() {
            let inst = code.instructions[points.instruction];
            if let Some(result) = inst.result {
                self.reads[result.index()] = u64::MAX;
            }
            for value in code.reads(&inst) {
                self.reads[value.index()] = u64::from(points.early.0);
            }
        }
        for param in code.params(layout.block) {
            self.reads[param.index()] = u64::MAX;
        }
    }

    fn relax(&mut self, liveness: &Liveness, from: BlockId, entry: Point, cost: u32) -> bool {
        let at = from.index();
        let end = liveness.blocks[at].terminator;
        let mut changed = false;
        for (i, value) in liveness.live(end).iter().enumerate() {
            let far = self.next(entry, value).saturating_add(cost);
            let current = &mut self.out[self.starts[at] + i];
            if far < *current {
                *current = far;
                changed = true;
            }
        }
        changed
    }

    /// Allocation visits instructions in order. Walk backwards once to save
    /// the next read after each operand, then undo these writes as we go.
    pub(super) fn enter<R: Register>(
        &mut self,
        code: &Code<R>,
        liveness: &Liveness,
        layout: &BlockPoints,
    ) {
        debug_assert!(self.later.is_empty());
        self.seed(code, liveness, layout);
        for points in layout.instructions.iter().rev() {
            let inst = code.instructions[points.instruction];
            for value in code.reads(&inst).iter().rev() {
                let next = &mut self.reads[value.index()];
                self.later.push(*next);
                *next = u64::from(points.early.0);
            }
        }
    }

    pub(super) fn consumed(&mut self, operands: &[VReg]) {
        for value in operands {
            self.reads[value.index()] = self.later.pop().expect("one saved read per operand");
        }
    }

    pub(super) fn clear(&mut self, liveness: &Liveness, point: Point) {
        for value in liveness.live(point).iter() {
            self.reads[value.index()] = u64::MAX;
        }
    }

    /// Live exits have an absolute read, even when their distance saturates
    /// to NEVER. Only an absent read releases the value in this block.
    pub(super) fn needed(&self, value: VReg) -> bool {
        self.reads[value.index()] != u64::MAX
    }

    pub(super) fn next(&self, point: Point, value: VReg) -> u32 {
        u32::try_from(self.reads[value.index()] - u64::from(point.0)).unwrap_or(NEVER)
    }
}

/// What each way out of a block adds to the distances beyond it.
fn exit_costs<R: Register>(code: &Code<R>, loops: &Loops) -> Vec<[u32; 2]> {
    (code.blocks.iter_enumerated())
        .map(|(id, block)| {
            successors(block.terminator).map(|target| {
                target.map_or(0, |target| {
                    let left = u32::try_from(loops.left(id, target)).unwrap_or(u32::MAX);
                    LOOP_EXIT_COST.saturating_mul(left)
                })
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{Distances, NEVER, Point, VReg};

    #[test]
    fn a_saturated_exit_distance_still_needs_the_value() {
        let end = Point::at(10).unwrap();
        let distances = Distances {
            starts: Vec::new(),
            out: Vec::new(),
            reads: vec![u64::from(end.0) + u64::from(NEVER), u64::MAX],
            later: Vec::new(),
        };
        for index in [0, 1] {
            let value = VReg::at(index);
            assert_eq!(distances.next(end, value), NEVER);
            assert_eq!(distances.needed(value), index == 0);
        }
    }
}
