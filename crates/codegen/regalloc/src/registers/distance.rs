//! How far ahead each value's next read is, counting loops.
//!
//! When registers run out, the value whose next read is furthest ahead is
//! the one to spill, because it is the longest time before it has to be
//! reloaded. Leaving a loop costs as much as a long path, so a value read
//! after a loop is evicted ahead of one read inside the loop.

use std::collections::VecDeque;

use super::{
    BlockId, Code, Flow, Liveness, Point, Register, VReg, successors, visit_terminator_values,
};

pub(super) const LOOP_EXIT_COST: u32 = 1 << 16;

pub(super) const NEVER: u32 = u32::MAX;

pub(super) struct Distances {
    blocks: Vec<BlockDistances>,
    reads: Vec<Read>,
    out: Vec<u32>,
    loop_depths: Vec<u32>,
}

struct BlockDistances {
    reads: std::ops::Range<usize>,
    /// Offset into out, in the order values are live at the terminator.
    out: usize,
}

/// Reads sort by value first, then by point.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Read {
    value: VReg,
    at: u32,
}

/// Look up nondecreasing values in a sorted slice. Keep the first match,
/// since a value may have several reads and we want the earliest one.
fn sorted_lookup<T>(items: &[T], key: impl Fn(&T) -> VReg) -> impl FnMut(VReg) -> Option<usize> {
    let mut index = 0;
    move |value| {
        while let Some(item) = items.get(index) {
            match key(item).cmp(&value) {
                std::cmp::Ordering::Less => index += 1,
                std::cmp::Ordering::Equal => return Some(index),
                std::cmp::Ordering::Greater => break,
            }
        }
        None
    }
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

    pub(super) fn new<R: Register>(code: &Code<R>, liveness: &Liveness, flow: &Flow) -> Self {
        let mut blocks = Vec::with_capacity(code.blocks.len());
        let mut reads = Vec::with_capacity(code.operands.len());
        let mut slots = 0;
        for layout in &liveness.blocks {
            let block = code.blocks[layout.block];
            let first = reads.len();
            for points in &layout.instructions {
                let inst = code.instructions[points.instruction];
                for &operand in &code.operands[inst.operands.range()] {
                    reads.push(Read {
                        value: operand,
                        at: points.early.0,
                    });
                }
            }
            visit_terminator_values(code, block.terminator, |value| {
                reads.push(Read {
                    value,
                    at: layout.terminator.0,
                });
            });
            reads[first..].sort_unstable();
            blocks.push(BlockDistances {
                reads: first..reads.len(),
                out: slots,
            });
            slots += liveness.live(layout.terminator).len();
        }
        let exits = exit_costs(code, flow);
        let mut distances = Self {
            reads,
            blocks,
            out: vec![NEVER; slots],
            loop_depths: exits.loop_depths,
        };
        distances.solve(code, liveness, &exits.costs, flow);
        distances
    }

    /// Blocks go in the order the traversal finished them, so a block is
    /// usually propagated once its successors are resolved. In any other
    /// order, a distance shortened late passes again through every block.
    fn solve<R: Register>(
        &mut self,
        code: &Code<R>,
        liveness: &Liveness,
        exit_costs: &[[u32; 2]],
        flow: &Flow,
    ) {
        let mut pending = VecDeque::from(flow.traversal.finished.clone());
        let mut queued = vec![true; code.blocks.len()];
        while let Some(id) = pending.pop_front() {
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
                for edge in &flow.incoming[at] {
                    let from = edge.from;
                    if !queued[from.index()] {
                        queued[from.index()] = true;
                        pending.push_back(from);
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
        let end = liveness.live(liveness.blocks[at].terminator);
        let layout = &liveness.blocks[target.index()];
        let block = &self.blocks[target.index()];
        let reads = &self.reads[block.reads.clone()];
        // Entry values arrive in order, so each of these lists needs one scan.
        let mut source = sorted_lookup(end.0, |&v| v);
        let mut first_read = sorted_lookup(reads, |read| read.value);
        let mut outgoing = sorted_lookup(liveness.live(layout.terminator).0, |&v| v);
        let params = &code.block_params[code.blocks[target].params.range()];
        let mut changed = false;
        for value in liveness.live(layout.entry).iter() {
            if params.contains(&value) {
                continue;
            }
            let Some(position) = source(value) else {
                continue;
            };
            let next = if let Some(index) = first_read(value) {
                reads[index].at - layout.entry.0
            } else if let Some(slot) = outgoing(value) {
                self.out[block.out + slot].saturating_add(layout.terminator.0 - layout.entry.0)
            } else {
                NEVER
            };
            debug_assert_eq!(next, self.next(liveness, target, layout.entry, value));
            let far = next.saturating_add(exit_cost).saturating_add(1);
            let current = &mut self.out[self.blocks[at].out + position];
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
        let reads = &self.reads[self.blocks[at].reads.clone()];
        let ahead = reads.partition_point(|&read| read < Read { value, at: point.0 });
        if let Some(&Read {
            value: read,
            at: read_at,
        }) = reads.get(ahead)
            && read == value
        {
            return read_at - point.0;
        }
        let end = liveness.blocks[at].terminator;
        liveness
            .live(end)
            .position(value)
            .map_or(NEVER, |position| {
                self.out[self.blocks[at].out + position].saturating_add(end.0 - point.0)
            })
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
