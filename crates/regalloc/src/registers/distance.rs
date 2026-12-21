//! How far ahead each value's next read is, counting loops.
//!
//! When registers run out, the value whose next read is furthest ahead is
//! the one to spill, because it is the longest time before it has to be
//! reloaded. Leaving a loop costs as much as a long path, so a value read
//! after a loop is evicted ahead of one read inside the loop.

use std::collections::VecDeque;

use super::{
    BlockId, BlockPoints, Code, Flow, Liveness, Point, Register, VReg, successors,
    visit_terminator_values,
};

pub(super) const LOOP_EXIT_COST: u32 = 1 << 16;

pub(super) const NEVER: u32 = u32::MAX;

pub(super) struct Distances {
    /// Distances beyond each terminator, in live-value order.
    starts: Vec<usize>,
    out: Vec<u32>,
    loop_depths: Vec<u32>,
    /// Absolute next read in the current block, or a point beyond its end.
    /// A point plus a loop penalty can exceed u32 even for a valid distance.
    reads: Vec<u64>,
    /// Later reads hidden by the current instruction and those still ahead.
    later: Vec<u64>,
}

impl Distances {
    pub(super) fn is_in_loop(&self, block: BlockId) -> bool {
        self.loop_depth(block) > 0
    }

    pub(super) fn loop_depth(&self, block: BlockId) -> u32 {
        self.loop_depths[block.index()]
    }

    pub(super) fn new<R: Register>(code: &Code<R>, liveness: &Liveness, flow: &Flow) -> Self {
        let mut starts = Vec::with_capacity(code.blocks.len());
        let mut slots = 0;
        for layout in &liveness.blocks {
            starts.push(slots);
            slots += liveness.live(layout.terminator).len();
        }
        let exits = exit_costs(code, flow);
        let mut distances = Self {
            starts,
            out: vec![NEVER; slots],
            loop_depths: exits.loop_depths,
            reads: vec![u64::MAX; code.values],
            later: Vec::new(),
        };
        distances.solve(code, liveness, &exits.costs, flow);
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
        let mut pending = VecDeque::from(flow.traversal.finished.clone());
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
        visit_terminator_values(code, code.blocks[layout.block].terminator, |value| {
            self.reads[value.index()] = u64::from(end.0);
        });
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
            for value in &code.operands[inst.operands.range()] {
                self.reads[value.index()] = u64::from(points.early.0);
            }
        }
        for param in &code.block_params[code.blocks[layout.block].params.range()] {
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
            for value in code.operands[inst.operands.range()].iter().rev() {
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

pub(super) fn loop_heads<R: Register>(code: &Code<R>, traversal: &DepthFirst) -> Vec<bool> {
    let mut heads = vec![false; code.blocks.len()];
    for (at, back) in traversal.back.iter().enumerate() {
        let targets = successors(code.blocks[BlockId::at(at)].terminator);
        for (target, &back) in targets.iter().zip(back) {
            if let (Some(target), true) = (target, back) {
                heads[target.index()] = true;
            }
        }
    }
    heads
}

pub(super) struct DepthFirst {
    /// Block order does not show back edges, because a branch's join may be
    /// created before its arms.
    pub(super) back: Vec<[bool; 2]>,
    /// Each block comes after every successor it reaches by an edge that is
    /// not a back edge.
    pub(super) finished: Vec<BlockId>,
}

pub(super) fn depth_first<R: Register>(code: &Code<R>) -> DepthFirst {
    let count = code.blocks.len();
    let mut seen = vec![Seen::Not; count];
    let mut traversal = DepthFirst {
        back: vec![[false; 2]; count],
        finished: Vec::with_capacity(count),
    };
    let roots = code
        .functions
        .iter()
        .map(|function| function.entry)
        .chain((0..count).map(BlockId::at));
    for root in roots {
        if seen[root.index()] == Seen::Not {
            depth_first_from(code, root, &mut seen, &mut traversal);
        }
    }
    traversal
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Seen {
    Not,
    Within,
    Finished,
}

fn depth_first_from<R: Register>(
    code: &Code<R>,
    root: BlockId,
    seen: &mut [Seen],
    traversal: &mut DepthFirst,
) {
    seen[root.index()] = Seen::Within;
    let mut stack = vec![Visit {
        block: root,
        edge: 0,
    }];
    while let Some(top) = stack.last_mut() {
        let Visit { block: at, edge } = *top;
        if edge == 2 {
            seen[at.index()] = Seen::Finished;
            traversal.finished.push(at);
            stack.pop();
            continue;
        }
        top.edge += 1;
        let Some(target) = successors(code.blocks[at].terminator)[edge] else {
            continue;
        };
        match seen[target.index()] {
            Seen::Not => {
                seen[target.index()] = Seen::Within;
                stack.push(Visit {
                    block: target,
                    edge: 0,
                });
            }
            Seen::Within => traversal.back[at.index()][edge] = true,
            Seen::Finished => {}
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Visit {
    block: BlockId,
    edge: usize,
}

fn enclosing_loops<R: Register>(code: &Code<R>, flow: &Flow) -> Vec<Vec<usize>> {
    let mut enclosing: Vec<Vec<usize>> = vec![Vec::new(); code.blocks.len()];
    // Every edge back to the same head closes the same loop. A tail call
    // taken on several arms gives one such edge from each arm.
    let mut numbers: Vec<Option<usize>> = vec![None; code.blocks.len()];
    let mut loops = 0;
    for (id, block) in code.blocks.iter_enumerated() {
        for (edge, head) in successors(block.terminator).into_iter().enumerate() {
            let Some(head) = head.filter(|_| flow.traversal.back[id.index()][edge]) else {
                continue;
            };
            let number = *numbers[head.index()].get_or_insert_with(|| {
                enclosing[head.index()].push(loops);
                loops += 1;
                loops - 1
            });
            let mut pending = vec![id];
            while let Some(member) = pending.pop() {
                if !enclosing[member.index()].contains(&number) {
                    enclosing[member.index()].push(number);
                    pending.extend(flow.incoming[member.index()].iter().map(|edge| edge.from));
                }
            }
        }
    }
    enclosing
}

fn exit_costs<R: Register>(code: &Code<R>, flow: &Flow) -> LoopExits {
    let enclosing = enclosing_loops(code, flow);
    let exit_costs = code
        .blocks
        .iter_enumerated()
        .map(|(id, block)| {
            successors(block.terminator).map(|target| {
                target.map_or(0, |target| {
                    let exited = enclosing[id.index()]
                        .iter()
                        .filter(|found| !enclosing[target.index()].contains(found))
                        .count();
                    LOOP_EXIT_COST.saturating_mul(u32::try_from(exited).unwrap_or(u32::MAX))
                })
            })
        })
        .collect();
    LoopExits {
        costs: exit_costs,
        loop_depths: enclosing
            .iter()
            .map(|loops| u32::try_from(loops.len()).unwrap_or(u32::MAX))
            .collect(),
    }
}

#[derive(Debug)]
struct LoopExits {
    costs: Vec<[u32; 2]>,
    loop_depths: Vec<u32>,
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
            loop_depths: Vec::new(),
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
