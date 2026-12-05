//! Computes how far each value is from its next read, counting loops.
//!
//! When registers run out, the value whose next read is furthest ahead is
//! the one to spill, because it is the longest time before it has to be
//! reloaded. Distance is counted in points along the shortest path. Leaving
//! a loop costs as much as a long path, so a value read after a loop is
//! evicted ahead of one read inside the loop.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::{BlockId, Code, Liveness, Point, Register, VReg, successors, visit_terminator_values};

/// The cost of leaving one loop, in points.
pub(super) const LEAVING: u32 = 1 << 16;

/// The distance when there is no later read at all.
pub(super) const NEVER: u32 = u32::MAX;

pub(super) struct Distances {
    /// For each block, each value read in it and the point where it is
    /// read, in order.
    reads: Vec<Vec<(VReg, u32)>>,
    /// For each block, how far from its end each value live at its end is
    /// next read.
    ///
    /// The entries are in the order the values are live there.
    out: Vec<Vec<u32>>,
    /// For each block, the point of its terminator.
    ends: Vec<Point>,
    /// For each block, whether it is in a loop.
    looped: Vec<bool>,
}

impl Distances {
    /// Returns whether `block` is in a loop.
    pub(super) fn looped(&self, block: BlockId) -> bool {
        self.looped[block.index()]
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
                    read.push((operand, points.early.0));
                }
            }
            visit_terminator_values(code, block.terminator, |value| {
                read.push((value, layout.terminator.0));
            });
            read.sort_unstable();
            read.dedup();
            out[at] = vec![NEVER; liveness.live(layout.terminator).len()];
            ends[at] = layout.terminator;
        }
        let walk = walk(code);
        let (leaving, looped) = leaving(code, &walk.back);
        let mut distances = Self {
            reads,
            out,
            ends,
            looped,
        };
        distances.solve(code, liveness, &leaving, &walk.left);
        distances
    }

    /// Propagates each block's distances back to its predecessors until no
    /// distance gets shorter, revisiting only blocks whose successors changed.
    ///
    /// The pending block that the traversal finished first is processed
    /// next. So a block is usually propagated back once its successors are
    /// resolved. A block outside loops is propagated once, and a loop's body
    /// as many times as the loop has to iterate. In any other order, a
    /// distance shortened late is propagated back again through every block
    /// it has already passed through.
    fn solve<R: Register>(
        &mut self,
        code: &Code<R>,
        liveness: &Liveness,
        leaving: &[Vec<u32>],
        left: &[BlockId],
    ) {
        let predecessors = predecessors(code);
        let mut rank = vec![0; code.blocks.len()];
        for (order, id) in left.iter().enumerate() {
            rank[id.index()] = order;
        }
        let mut pending: BinaryHeap<Reverse<usize>> = (0..left.len()).map(Reverse).collect();
        let mut queued = vec![true; code.blocks.len()];
        while let Some(Reverse(order)) = pending.pop() {
            let id = left[order];
            let at = id.index();
            queued[at] = false;
            let mut changed = false;
            for (edge, target) in successors(code.blocks[id].terminator)
                .into_iter()
                .enumerate()
            {
                if let Some(target) = target {
                    changed |= self.relax(code, liveness, id, target, leaving[at][edge]);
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

    /// Shortens the distance `from` has for each value it passes to `target`.
    ///
    /// Each distance is shortened using the distance `target` has for that
    /// value, taking the edge, which costs `leaving`. Returns whether any
    /// distance got shorter.
    fn relax<R: Register>(
        &mut self,
        code: &Code<R>,
        liveness: &Liveness,
        from: BlockId,
        target: BlockId,
        leaving: u32,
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
                .saturating_add(leaving)
                .saturating_add(1);
            let held = &mut self.out[at][position];
            if far < *held {
                *held = far;
                changed = true;
            }
        }
        changed
    }

    /// Returns how many points from `point`, in `block`, `value` is next
    /// read.
    pub(super) fn next(
        &self,
        liveness: &Liveness,
        block: BlockId,
        point: Point,
        value: VReg,
    ) -> u32 {
        let at = block.index();
        let reads = &self.reads[at];
        let ahead = reads.partition_point(|&read| read < (value, point.0));
        if let Some(&(read, read_at)) = reads.get(ahead)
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

/// Returns whether each block is the head of a loop.
///
/// A block is a loop head when some edge the traversal finds goes back to
/// it.
pub(super) fn loop_heads<R: Register>(code: &Code<R>) -> Vec<bool> {
    let mut heads = vec![false; code.blocks.len()];
    for (at, back) in walk(code).back.iter().enumerate() {
        let targets = successors(code.blocks[BlockId::at(at)].terminator);
        for (target, &back) in targets.iter().zip(back) {
            if let (Some(target), true) = (target, back) {
                heads[target.index()] = true;
            }
        }
    }
    heads
}

/// The result of a depth-first traversal from each function's entry.
pub(super) struct Walk {
    /// For each block, which of its edges go back to a block the traversal
    /// is still within.
    ///
    /// These are the edges that close a loop. Block order does not show
    /// them, because a branch's join may be created before its arms, so
    /// each one is found by the traversal.
    pub(super) back: Vec<[bool; 2]>,
    /// Every block, in the order the traversal finished it.
    ///
    /// Each block comes after every successor it reaches by an edge that is
    /// not a back edge.
    left: Vec<BlockId>,
}

pub(super) fn walk<R: Register>(code: &Code<R>) -> Walk {
    let count = code.blocks.len();
    let mut seen = vec![Seen::Not; count];
    let mut walk = Walk {
        back: vec![[false; 2]; count],
        left: Vec::with_capacity(count),
    };
    // Traverse every function from its entry, then any block that no entry
    // reaches.
    let roots = code
        .functions
        .iter()
        .map(|function| function.entry)
        .chain((0..count).map(BlockId::at));
    for root in roots {
        if seen[root.index()] == Seen::Not {
            walk_from(code, root, &mut seen, &mut walk);
        }
    }
    walk
}

/// The state of a block in the traversal that [`back_edges`] performs.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Seen {
    Not,
    Within,
    Left,
}

/// Traverses depth first from `root`, marking each edge to a block the
/// traversal is still within and recording each block as it is finished.
fn walk_from<R: Register>(code: &Code<R>, root: BlockId, seen: &mut [Seen], walk: &mut Walk) {
    seen[root.index()] = Seen::Within;
    // Each block being traversed, and which of its edges is next.
    let mut walking = vec![(root, 0)];
    while let Some(top) = walking.last_mut() {
        let (at, edge) = *top;
        if edge == 2 {
            seen[at.index()] = Seen::Left;
            walk.left.push(at);
            walking.pop();
            continue;
        }
        top.1 += 1;
        let Some(target) = successors(code.blocks[at].terminator)[edge] else {
            continue;
        };
        match seen[target.index()] {
            Seen::Not => {
                seen[target.index()] = Seen::Within;
                walking.push((target, 0));
            }
            Seen::Within => walk.back[at.index()][edge] = true,
            Seen::Left => {}
        }
    }
}

/// Returns the loops each block is in, numbered in the order they were
/// found.
///
/// A loop is found by an edge back to a block the traversal is still
/// within. Its body is every block that reaches that edge's source without
/// passing through the loop's head.
fn within<R: Register>(code: &Code<R>, back: &[[bool; 2]]) -> Vec<Vec<usize>> {
    let predecessors = predecessors(code);
    let mut within: Vec<Vec<usize>> = vec![Vec::new(); code.blocks.len()];
    // The loop of each head, indexed by head. Every edge back to the same
    // head closes the same loop. This happens when a tail call taken on
    // several arms goes back to the start from each of them.
    let mut numbers: Vec<Option<usize>> = vec![None; code.blocks.len()];
    let mut loops = 0;
    for (id, block) in code.blocks.iter_enumerated() {
        for (edge, head) in successors(block.terminator).into_iter().enumerate() {
            let Some(head) = head.filter(|_| back[id.index()][edge]) else {
                continue;
            };
            let number = *numbers[head.index()].get_or_insert_with(|| {
                within[head.index()].push(loops);
                loops += 1;
                loops - 1
            });
            let mut pending = vec![id];
            while let Some(member) = pending.pop() {
                if !within[member.index()].contains(&number) {
                    within[member.index()].push(number);
                    pending.extend(&predecessors[member.index()]);
                }
            }
        }
    }
    within
}

/// Returns, for each block, the cost of taking each of its edges for the
/// loops the edge leaves, and whether the block is in a loop.
fn leaving<R: Register>(code: &Code<R>, back: &[[bool; 2]]) -> (Vec<Vec<u32>>, Vec<bool>) {
    let within = within(code, back);
    let leaving = code
        .blocks
        .iter_enumerated()
        .map(|(id, block)| {
            successors(block.terminator)
                .into_iter()
                .map(|target| {
                    target.map_or(0, |target| {
                        let left = within[id.index()]
                            .iter()
                            .filter(|found| !within[target.index()].contains(found))
                            .count();
                        LEAVING.saturating_mul(u32::try_from(left).unwrap_or(u32::MAX))
                    })
                })
                .collect()
        })
        .collect();
    (
        leaving,
        within.iter().map(|loops| !loops.is_empty()).collect(),
    )
}
