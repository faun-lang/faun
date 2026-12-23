//! The order a target writes its blocks in, entered at [`order`].
//!
//! Selection numbers a branch's arms and where they meet before it walks the
//! arms, so by number the blocks within an arm come after where the arms
//! meet, and jump back to it. The order starts instead with each arm whole,
//! then where they meet, so that the last arm goes on without a jump.
//!
//! In that order a loop's block that goes round jumps back to the head, and
//! a test that decides whether to go round jumps forward past that jump.
//! Each loop is laid out to go round on its test instead, so that one branch
//! a round both decides and goes back: where an arm of a branch goes round,
//! that arm is put before the head, and where the head is the test, the head
//! is put after the block that goes round. Entering the loop may then jump
//! once.
//!
//! Of two arms that meet again, the first jumps over the second. An arm
//! that only answers constants, as a read past the end does, is most often the
//! one not taken, so it is put first and the arm that works goes on without
//! a jump. Only the order changes, so the allocation is the same.

use rustc_hash::FxHashSet as HashSet;

use crate::registers::{BlockId, Code, Terminator, successors};
use crate::{RegSet, Register};

/// Each block once, the first of each function first.
#[must_use]
pub fn order<R: Register>(code: &Code<R>) -> Vec<BlockId> {
    let flow = Flow::of(code);
    let loops = flow.loops();
    let mut chain = Chain::new(&flow.nested(&loops));
    for (head, latches) in loops {
        if let Some(arms) = flow.arm_going_round(head, &latches) {
            chain.move_before(arms.round, head);
            if let Some(other) = arms.other {
                chain.move_after(other, arms.branch);
            }
        } else if let Some(test) = flow.head_test(head, &latches) {
            chain.move_after(head, test.latch);
            if let Some(exit) = test.exit {
                chain.move_after(exit, head);
            }
        }
    }
    for (branch, constant) in flow.constant_arms(&chain) {
        chain.move_after(constant, branch);
    }
    chain.blocks()
}

struct Flow<'a, R: 'static> {
    code: &'a Code<R>,
    predecessors: Vec<Vec<BlockId>>,
    /// Each edge back, as (head, from), sorted by head.
    back: Vec<(BlockId, BlockId)>,
    is_entry: Vec<bool>,
}

/// A branch one of whose arms goes round.
struct RoundArm {
    branch: BlockId,
    round: BlockId,
    /// The other arm, where the branch is its only way in, so it can follow
    /// the branch.
    other: Option<BlockId>,
}

/// A loop whose head decides whether to leave it, by the arm it leaves by.
struct HeadTest {
    latch: BlockId,
    /// The arm, where the head is its only way in, so it can follow it.
    exit: Option<BlockId>,
}

impl<'a, R: Register> Flow<'a, R> {
    fn of(code: &'a Code<R>) -> Self {
        let mut predecessors = vec![Vec::new(); code.blocks.len()];
        for (id, block) in code.blocks.iter_enumerated() {
            for target in successors(block.terminator).into_iter().flatten() {
                predecessors[target.index()].push(id);
            }
        }
        let mut is_entry = vec![false; code.blocks.len()];
        for function in &code.functions {
            is_entry[function.entry.index()] = true;
        }
        let mut back = back_edges(code);
        back.sort_unstable_by_key(|&(head, latch)| (head.index(), latch.index()));
        Self {
            code,
            predecessors,
            back,
            is_entry,
        }
    }

    /// Each loop's head and the blocks that jump back to it, latest first.
    fn loops(&self) -> Vec<(BlockId, Vec<BlockId>)> {
        let mut loops: Vec<(BlockId, Vec<BlockId>)> = Vec::new();
        for &(head, latch) in &self.back {
            match loops.last_mut() {
                Some((last, latches)) if *last == head => latches.insert(0, latch),
                _ => loops.push((head, vec![latch])),
            }
        }
        loops.retain(|&(head, _)| !self.is_entry[head.index()]);
        loops
    }

    /// How many loops each block is within.
    fn depths(&self, loops: &[(BlockId, Vec<BlockId>)]) -> Vec<u32> {
        let mut depths = vec![0; self.code.blocks.len()];
        for (head, latches) in loops {
            for block in self.within(*head, latches) {
                depths[block.index()] += 1;
            }
        }
        depths
    }

    /// Each block after the ones that reach it other than by going round,
    /// each arm of a branch whole before the next, and what follows a loop
    /// after the whole of it.
    fn nested(&self, loops: &[(BlockId, Vec<BlockId>)]) -> Vec<BlockId> {
        let depth = self.depths(loops);
        let mut seen = vec![false; self.code.blocks.len()];
        let mut order = Vec::with_capacity(self.code.blocks.len());
        for (root, _) in self.code.blocks.iter_enumerated() {
            if !self.is_entry[root.index()] {
                continue;
            }
            // Backwards: what is finished first is written last, so the way
            // out of a loop is followed first, and the second arm before
            // the first.
            let start = order.len();
            seen[root.index()] = true;
            let mut stack = vec![(root, 0)];
            while let Some(&mut (block, ref mut edge)) = stack.last_mut() {
                let [first, second] = successors(self.code.blocks[block].terminator);
                let leaves = |target: Option<BlockId>| {
                    target.is_some_and(|target| depth[target.index()] < depth[block.index()])
                };
                let targets = if leaves(first) && !leaves(second) {
                    [first, second]
                } else {
                    [second, first]
                };
                let Some(&target) = targets.get(*edge) else {
                    order.push(block);
                    stack.pop();
                    continue;
                };
                *edge += 1;
                if let Some(target) = target
                    && !std::mem::replace(&mut seen[target.index()], true)
                {
                    stack.push((target, 0));
                }
            }
            order[start..].reverse();
        }
        let unreached = self.code.blocks.iter_enumerated().map(|(block, _)| block);
        order.extend(unreached.filter(|block| !seen[block.index()]));
        order
    }

    fn jumps_to(&self, block: BlockId, head: BlockId) -> bool {
        matches!(self.code.blocks[block].terminator, Terminator::Jump { target, .. } if target == head)
    }

    /// The last block going round that is an arm of a branch: put before
    /// the head, that branch goes round.
    fn arm_going_round(&self, head: BlockId, latches: &[BlockId]) -> Option<RoundArm> {
        latches.iter().find_map(|&round| {
            if round == head || !self.jumps_to(round, head) {
                return None;
            }
            let &[branch] = self.predecessors[round.index()].as_slice() else {
                return None;
            };
            let Terminator::Branch {
                then_target,
                else_target,
                ..
            } = self.code.blocks[branch].terminator
            else {
                return None;
            };
            let other = if then_target == round {
                else_target
            } else {
                then_target
            };
            Some(RoundArm {
                branch,
                round,
                other: self.is_only_way_into(branch, other).then_some(other),
            })
        })
    }

    /// Each branch whose first arm jumps over the second where the second
    /// only answers constants and the first does more, and that second arm.
    fn constant_arms(&self, chain: &Chain) -> Vec<(BlockId, BlockId)> {
        let blocks = self.code.blocks.iter_enumerated();
        blocks
            .filter_map(|(branch, block)| {
                let Terminator::Branch {
                    then_target,
                    else_target,
                    ..
                } = block.terminator
                else {
                    return None;
                };
                let first = chain.next[branch.index()]?;
                let second = match first {
                    first if first == then_target => else_target,
                    first if first == else_target => then_target,
                    _ => return None,
                };
                let join = chain.next[second.index()]?;
                let jumped_over = self.jumps_to(second, join)
                    && chain.previous[second.index()]
                        .is_some_and(|before| self.jumps_to(before, join));
                (jumped_over
                    && self.is_only_way_into(branch, second)
                    && self.makes_constants(second)
                    && !self.makes_constants(first))
                .then_some((branch, second))
            })
            .collect()
    }

    /// Whether `block` does nothing but write values read from nowhere.
    fn makes_constants(&self, block: BlockId) -> bool {
        let instructions = self.code.blocks[block].instructions.range();
        self.code.order[instructions].iter().all(|&at| {
            let inst = &self.code.instructions[at];
            inst.result.is_some()
                && inst.operands.range().is_empty()
                && inst.clobbers == RegSet::EMPTY
        })
    }

    fn is_only_way_into(&self, from: BlockId, block: BlockId) -> bool {
        self.predecessors[block.index()].as_slice() == [from] && !self.is_entry[block.index()]
    }

    /// Where `head` branches out of its loop or into it: put after the last
    /// block going round, the head's branch goes round.
    fn head_test(&self, head: BlockId, latches: &[BlockId]) -> Option<HeadTest> {
        let Terminator::Branch {
            then_target,
            else_target,
            ..
        } = self.code.blocks[head].terminator
        else {
            return None;
        };
        let latch = latches
            .iter()
            .copied()
            .find(|&latch| latch != head && self.jumps_to(latch, head))?;
        let within = self.within(head, latches);
        let exit = match (within.contains(&then_target), within.contains(&else_target)) {
            (false, true) => then_target,
            (true, false) => else_target,
            _ => return None,
        };
        Some(HeadTest {
            latch,
            exit: self.is_only_way_into(head, exit).then_some(exit),
        })
    }

    /// The blocks of the loop at `head`: those that reach a block going
    /// round without passing the head.
    fn within(&self, head: BlockId, latches: &[BlockId]) -> HashSet<BlockId> {
        let mut within = HashSet::default();
        within.insert(head);
        let mut pending = latches.to_vec();
        while let Some(block) = pending.pop() {
            if within.insert(block) {
                pending.extend(&self.predecessors[block.index()]);
            }
        }
        within
    }
}

/// Every edge to a block on the path that reached it, as (head, from).
fn back_edges<R: Register>(code: &Code<R>) -> Vec<(BlockId, BlockId)> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Seen {
        Not,
        Within,
        Finished,
    }
    let mut seen = vec![Seen::Not; code.blocks.len()];
    let mut back = Vec::new();
    for root in code.functions.iter().map(|function| function.entry) {
        if seen[root.index()] != Seen::Not {
            continue;
        }
        seen[root.index()] = Seen::Within;
        let mut stack = vec![(root, 0)];
        while let Some(&mut (block, ref mut edge)) = stack.last_mut() {
            let targets = successors(code.blocks[block].terminator);
            let Some(&target) = targets.get(*edge) else {
                seen[block.index()] = Seen::Finished;
                stack.pop();
                continue;
            };
            *edge += 1;
            let Some(target) = target else {
                continue;
            };
            match seen[target.index()] {
                Seen::Not => {
                    seen[target.index()] = Seen::Within;
                    stack.push((target, 0));
                }
                Seen::Within => back.push((target, block)),
                Seen::Finished => {}
            }
        }
    }
    back
}

/// The blocks as a list that a block moves within in constant time.
struct Chain {
    next: Vec<Option<BlockId>>,
    previous: Vec<Option<BlockId>>,
    first: Option<BlockId>,
}

impl Chain {
    fn new(order: &[BlockId]) -> Self {
        let mut chain = Self {
            next: vec![None; order.len()],
            previous: vec![None; order.len()],
            first: order.first().copied(),
        };
        for pair in order.windows(2) {
            chain.next[pair[0].index()] = Some(pair[1]);
            chain.previous[pair[1].index()] = Some(pair[0]);
        }
        chain
    }

    fn unlink(&mut self, block: BlockId) {
        let (previous, next) = (self.previous[block.index()], self.next[block.index()]);
        match previous {
            Some(previous) => self.next[previous.index()] = next,
            None => self.first = next,
        }
        if let Some(next) = next {
            self.previous[next.index()] = previous;
        }
    }

    fn move_before(&mut self, block: BlockId, at: BlockId) {
        if block == at || self.next[block.index()] == Some(at) {
            return;
        }
        self.unlink(block);
        let previous = self.previous[at.index()];
        self.previous[block.index()] = previous;
        self.next[block.index()] = Some(at);
        self.previous[at.index()] = Some(block);
        match previous {
            Some(previous) => self.next[previous.index()] = Some(block),
            None => self.first = Some(block),
        }
    }

    fn move_after(&mut self, block: BlockId, at: BlockId) {
        if block == at || self.previous[block.index()] == Some(at) {
            return;
        }
        self.unlink(block);
        let next = self.next[at.index()];
        self.next[block.index()] = next;
        self.previous[block.index()] = Some(at);
        self.next[at.index()] = Some(block);
        if let Some(next) = next {
            self.previous[next.index()] = Some(block);
        }
    }

    fn blocks(&self) -> Vec<BlockId> {
        std::iter::successors(self.first, |block| self.next[block.index()]).collect()
    }
}
