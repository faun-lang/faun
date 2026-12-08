//! How far ahead each value's next read is, counting loops.
//!
//! When registers run out, the value whose next read is furthest ahead is
//! the one to spill, because it is the longest time before it has to be
//! reloaded. Leaving a loop costs as much as a long path, so a value read
//! after a loop is evicted ahead of one read inside the loop.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::{BlockId, Code, Liveness, Point, Register, VReg, successors, visit_terminator_values};

pub(super) const LOOP_EXIT_COST: u32 = 1 << 16;

pub(super) const NEVER: u32 = u32::MAX;

pub(super) struct Distances {
    reads: Vec<Vec<Read>>,
    /// The entries are in the order the values are live at the block's end.
    out: Vec<Vec<u32>>,
    ends: Vec<Point>,
    loop_depths: Vec<u32>,
}

/// Reads sort by value first, then by point.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Read {
    value: VReg,
    at: u32,
}

impl Distances {
    pub(super) fn is_in_loop(&self, block: BlockId) -> bool {
        self.loop_depth(block) > 0
    }

    /// How many loops contain `block`. The loops come from the edges that
    /// branch back, since a block laid out between a loop's head and its
    /// end may be outside the loop.
    pub(super) fn loop_depth(&self, block: BlockId) -> u32 {
        self.loop_depths[block.index()]
    }

    pub(super) fn new<R: Register>(code: &Code<R>, liveness: &Liveness) -> Self {
        let blocks = code.blocks.len();
        let mut reads = vec![Vec::new(); blocks];
        let mut out = vec![Vec::new(); blocks];
        let mut ends = vec![Point(0); blocks];
        for layout in &liveness.blocks {
            let at = layout.block.index();
            let block = code.blocks[layout.block];
            let read = &mut reads[at];
            for points in &layout.instructions {
                let inst = code.instructions[points.instruction];
                for &operand in &code.operands[inst.operands.range()] {
                    read.push(Read {
                        value: operand,
                        at: points.early.0,
                    });
                }
            }
            visit_terminator_values(code, block.terminator, |value| {
                read.push(Read {
                    value,
                    at: layout.terminator.0,
                });
            });
            read.sort_unstable();
            read.dedup();
            out[at] = vec![NEVER; liveness.live(layout.terminator).len()];
            ends[at] = layout.terminator;
        }
        let traversal = depth_first(code);
        let exits = exit_costs(code, &traversal.back);
        let mut distances = Self {
            reads,
            out,
            ends,
            loop_depths: exits.loop_depths,
        };
        distances.solve(code, liveness, &exits.costs, &traversal.finished);
        distances
    }

    /// Blocks go in the order the traversal finished them, so a block is
    /// usually propagated once its successors are resolved. In any other
    /// order, a distance shortened late passes again through every block.
    fn solve<R: Register>(
        &mut self,
        code: &Code<R>,
        liveness: &Liveness,
        exit_costs: &[Vec<u32>],
        finished: &[BlockId],
    ) {
        let predecessors = predecessors(code);
        let mut rank = vec![0; code.blocks.len()];
        for (order, id) in finished.iter().enumerate() {
            rank[id.index()] = order;
        }
        let mut pending: BinaryHeap<Reverse<usize>> = (0..finished.len()).map(Reverse).collect();
        let mut queued = vec![true; code.blocks.len()];
        while let Some(Reverse(order)) = pending.pop() {
            let id = finished[order];
            let at = id.index();
            queued[at] = false;
            let mut changed = false;
            for (edge, target) in successors(code.blocks[id].terminator)
                .into_iter()
                .enumerate()
            {
                if let Some(target) = target {
                    changed |= self.relax(code, liveness, id, target, exit_costs[at][edge]);
                }
            }
            if changed {
                for &from in &predecessors[at] {
                    if !queued[from.index()] {
                        queued[from.index()] = true;
                        pending.push(Reverse(rank[from.index()]));
                    }
                }
            }
        }
    }

    fn relax<R: Register>(
        &mut self,
        code: &Code<R>,
        liveness: &Liveness,
        from: BlockId,
        target: BlockId,
        exit_cost: u32,
    ) -> bool {
        let at = from.index();
        let end = liveness.live(self.ends[at]);
        let entry = liveness.blocks[target.index()].entry;
        let params = &code.block_params[code.blocks[target].params.range()];
        let mut changed = false;
        for value in liveness.live(entry).iter() {
            if params.contains(&value) {
                continue;
            }
            let Some(position) = end.position(value) else {
                continue;
            };
            let far = self
                .next(liveness, target, entry, value)
                .saturating_add(exit_cost)
                .saturating_add(1);
            let current = &mut self.out[at][position];
            if far < *current {
                *current = far;
                changed = true;
            }
        }
        changed
    }

    pub(super) fn next(
        &self,
        liveness: &Liveness,
        block: BlockId,
        point: Point,
        value: VReg,
    ) -> u32 {
        let at = block.index();
        let reads = &self.reads[at];
        let ahead = reads.partition_point(|&read| read < Read { value, at: point.0 });
        if let Some(&Read {
            value: read,
            at: read_at,
        }) = reads.get(ahead)
            && read == value
        {
            return read_at - point.0;
        }
        let end = self.ends[at];
        liveness
            .live(end)
            .position(value)
            .map_or(NEVER, |position| {
                self.out[at][position].saturating_add(end.0 - point.0)
            })
    }
}

fn predecessors<R: Register>(code: &Code<R>) -> Vec<Vec<BlockId>> {
    let mut predecessors = vec![Vec::new(); code.blocks.len()];
    for (id, block) in code.blocks.iter_enumerated() {
        for target in successors(block.terminator).into_iter().flatten() {
            predecessors[target.index()].push(id);
        }
    }
    predecessors
}

pub(super) fn loop_heads<R: Register>(code: &Code<R>) -> Vec<bool> {
    let mut heads = vec![false; code.blocks.len()];
    for (at, back) in depth_first(code).back.iter().enumerate() {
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
    finished: Vec<BlockId>,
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

fn enclosing_loops<R: Register>(code: &Code<R>, back: &[[bool; 2]]) -> Vec<Vec<usize>> {
    let predecessors = predecessors(code);
    let mut enclosing: Vec<Vec<usize>> = vec![Vec::new(); code.blocks.len()];
    // Every edge back to the same head closes the same loop. A tail call
    // taken on several arms gives one such edge from each arm.
    let mut numbers: Vec<Option<usize>> = vec![None; code.blocks.len()];
    let mut loops = 0;
    for (id, block) in code.blocks.iter_enumerated() {
        for (edge, head) in successors(block.terminator).into_iter().enumerate() {
            let Some(head) = head.filter(|_| back[id.index()][edge]) else {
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
                    pending.extend(&predecessors[member.index()]);
                }
            }
        }
    }
    enclosing
}

fn exit_costs<R: Register>(code: &Code<R>, back: &[[bool; 2]]) -> LoopExits {
    let enclosing = enclosing_loops(code, back);
    let exit_costs = code
        .blocks
        .iter_enumerated()
        .map(|(id, block)| {
            successors(block.terminator)
                .into_iter()
                .map(|target| {
                    target.map_or(0, |target| {
                        let exited = enclosing[id.index()]
                            .iter()
                            .filter(|found| !enclosing[target.index()].contains(found))
                            .count();
                        LOOP_EXIT_COST.saturating_mul(u32::try_from(exited).unwrap_or(u32::MAX))
                    })
                })
                .collect()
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
    costs: Vec<Vec<u32>>,
    loop_depths: Vec<u32>,
}
