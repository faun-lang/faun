//! Computes how far away the next read of each value is.
//!
//! The distance is the number of points until the read, on the shortest path.
//! Leaving a loop adds [`LOOP_EXIT_COST`], which is more than the length of
//! most loops. So a value that is only read after a loop counts as further
//! away than the values that are read in it. When registers run out, the
//! value with the greatest distance is spilled, because its register stays
//! free for longest.

use std::collections::VecDeque;

use super::flow::Loops;
use super::{BlockId, BlockPoints, Code, Flow, Liveness, Point, VReg, successors};
use crate::Register;

pub(super) const LOOP_EXIT_COST: u32 = 1 << 16;

pub(super) const NEVER: u32 = u32::MAX;

pub(super) struct Distances {
    /// The index in `out` of each block's first distance.
    starts: Vec<usize>,
    /// For each block, the distance from its terminator to the next read of
    /// each value that is live there, in value order.
    out: Vec<u32>,
    /// The point of each value's next read, or `u64::MAX` if it has none. A
    /// read in a later block is a point past the end of the current one. The
    /// sum of a point and [`LOOP_EXIT_COST`] may not fit in 32 bits.
    reads: Vec<u64>,
    /// A stack of the reads that come after the ones in `reads`. The next
    /// instruction's are at the top.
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

    /// Propagates the distances at the start of each block to its
    /// predecessors until nothing changes. Blocks are visited after their
    /// successors, so only loops need more than one visit.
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

    /// Sets `reads` for the start of a block. A value that the block defines
    /// has no read there, so it is cleared.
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

    /// Prepares `reads` for allocating a block's instructions in order. This
    /// walks backward and pushes the next read after each operand onto
    /// `later`. [`consumed`](Self::consumed) then pops one for each operand.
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

    /// Whether operand `at` is still live after this instruction. The
    /// saved reads are in reverse order. For repeated operands only the
    /// last occurrence points past this instruction.
    pub(super) fn read_again(&self, operands: &[VReg], at: usize) -> bool {
        let value = operands[at];
        let last = operands[at + 1..]
            .iter()
            .rposition(|&other| other == value)
            .map_or(at, |n| at + 1 + n);
        self.later[self.later.len() - 1 - last] != u64::MAX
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

    /// Whether `value` is read again. A value that is live at the end of the
    /// block always is, even if its distance is so great that
    /// [`next`](Self::next) returns [`NEVER`].
    pub(super) fn needed(&self, value: VReg) -> bool {
        self.reads[value.index()] != u64::MAX
    }

    pub(super) fn next(&self, point: Point, value: VReg) -> u32 {
        u32::try_from(self.reads[value.index()] - u64::from(point.0)).unwrap_or(NEVER)
    }
}

/// The cost that each edge out of a block adds to the distances across it.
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
    fn repeated_operands_look_past_the_whole_instruction() {
        let [a, b] = [0, 1].map(VReg::at);
        let operands = [a, b, a];
        let mut distances = Distances {
            starts: Vec::new(),
            out: Vec::new(),
            reads: vec![8, 8],
            later: vec![u64::MAX, 10, 8],
        };
        assert!(!distances.read_again(&operands, 0));
        assert!(distances.read_again(&operands, 1));
        assert!(!distances.read_again(&operands, 2));
        distances.consumed(&operands);
        assert!(!distances.needed(a));
        assert!(distances.needed(b));
    }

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
