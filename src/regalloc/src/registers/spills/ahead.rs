//! Chooses the stores to make before the values are spilled.
//!
//! A value spilled in one place outside a loop that does not define it is
//! written there. Any other is written on entry to each first block from
//! which every path spills it or enters a loop that does: a path that spills
//! it mostly runs one store, and a path that does not mostly runs none. Where
//! that block is the one defining it, it is written at its definition.
//!
//! [`Always`] finds the blocks from which every path spills each value, for
//! all values at once. A search per value would visit every block the value
//! is live in again.

use std::collections::VecDeque;

use barb::index::{BitSet, index};

use super::super::numbers::Numbers;
use super::super::scan::{Scanned, Shift};
use super::super::states::{Carried, Spot, States};
use super::super::{BlockId, Input, VReg, successors};
use crate::Register;

/// Where values are written before they are spilled.
pub(super) struct Ahead {
    pub(super) at_definition: Vec<bool>,
    /// The values written at the start of each block.
    pub(super) at_entry: Vec<Vec<VReg>>,
}

/// Where a value goes from a register to memory.
struct Spill {
    value: VReg,
    at: Site,
}

#[derive(Clone, Copy)]
enum Site {
    Within(BlockId),
    /// On the edge from one block to another.
    Between(BlockId, BlockId),
}

// A value to write ahead, by its place among those of its function, in order.
index!(Candidate);

pub(super) fn choose<R: Register>(input: Input<'_, R>, scanned: &Scanned<R>) -> Ahead {
    let Input { code, flow, .. } = input;
    let mut spills = spills(input, scanned);
    spills.sort_by_key(|spill| spill.value);
    let spills = || {
        (spills.chunk_by(|left, right| left.value == right.value))
            .filter(|spills| is_worth_writing_ahead(input, spills))
    };
    let mut candidates = vec![Vec::new(); code.function_count()];
    for spills in spills() {
        let value = spills[0].value;
        candidates[code.blocks[flow.definition(value)].owner.index()].push(value);
    }
    let numbers = Numbers::new(code.values, &candidates, |_| true);
    let mut always = Always::new(input, &scanned.states, numbers);
    let mut entering = EnteringLoops::new(code.blocks.len());
    for spills in spills() {
        let value = spills[0].value;
        for block in entering.before_loops(input, value, spills) {
            always.add(block, value);
        }
    }
    always.solve();
    always.first(&candidates)
}

fn spills<R: Register>(input: Input<'_, R>, scanned: &Scanned<R>) -> Vec<Spill> {
    let mut spills: Vec<_> = (scanned.shifts.iter())
        .filter(|shift| shift.is_to_memory())
        .map(|shift: &Shift<R>| Spill {
            value: shift.value,
            at: Site::Within(input.liveness.block_at(shift.at)),
        })
        .collect();
    for (from, block) in input.code.blocks.iter_enumerated() {
        for target in successors(block.terminator).into_iter().flatten() {
            let carried = scanned.states.carried(input, from, target);
            spills.extend(carried.filter(Carried::is_to_memory).map(|carried| Spill {
                value: carried.value,
                at: Site::Between(from, target),
            }));
        }
    }
    spills
}

/// Whether `spill` is in a loop that does not define its value.
fn repeats<R>(input: Input<'_, R>, spill: &Spill) -> bool {
    let definition = input.flow.definition(spill.value);
    let deeper = |block| (input.flow.loops).is_in_deeper_loop(block, definition);
    match spill.at {
        Site::Within(block) => deeper(block),
        Site::Between(from, target) => deeper(from) && deeper(target),
    }
}

/// Whether writing the value where `spills` spill it may not be as good.
fn is_worth_writing_ahead<R>(input: Input<'_, R>, spills: &[Spill]) -> bool {
    spills.len() > 1 || spills.iter().any(|spill| repeats(input, spill))
}

/// Looks for the blocks that enter loops, in the same memory for each value.
struct EnteringLoops {
    /// The value each block was last seen for.
    seen: Vec<Option<VReg>>,
}

impl EnteringLoops {
    fn new(blocks: usize) -> Self {
        Self {
            seen: vec![None; blocks],
        }
    }

    /// The blocks that spill `value`, but for those in loops that do not
    /// define it, the blocks that enter the loops.
    fn before_loops<R>(
        &mut self,
        input: Input<'_, R>,
        value: VReg,
        spills: &[Spill],
    ) -> Vec<BlockId> {
        let flow = input.flow;
        // The block after an edge starts with the value in memory, which says
        // enough unless the edge is in a loop.
        let mut pending: Vec<_> = (spills.iter())
            .filter_map(|spill| match spill.at {
                Site::Within(block) => Some(block),
                Site::Between(from, _) => repeats(input, spill).then_some(from),
            })
            .collect();
        let mut before = Vec::new();
        while let Some(block) = pending.pop() {
            if self.seen[block.index()].replace(value) == Some(value) {
                continue;
            }
            if (flow.loops).is_in_deeper_loop(block, flow.definition(value)) {
                pending.extend(flow.incoming[block.index()].iter().map(|edge| edge.from));
            } else {
                before.push(block);
            }
        }
        before
    }
}

/// The candidates that every path from each block spills before their
/// definition is reached again.
struct Always<'a, R: 'static> {
    input: Input<'a, R>,
    numbers: Numbers<Candidate>,
    /// Those that each block starts with in memory but does not define.
    in_memory: Vec<BitSet<Candidate>>,
    /// Those each block defines.
    defined: Vec<Vec<Candidate>>,
    /// Those known so far.
    from: Vec<BitSet<Candidate>>,
}

impl<'a, R: Register> Always<'a, R> {
    fn new(input: Input<'a, R>, states: &States<R>, numbers: Numbers<Candidate>) -> Self {
        let Input {
            code,
            flow,
            liveness,
        } = input;
        let mut defined = vec![Vec::new(); code.blocks.len()];
        for value in (0..code.values).map(VReg::at) {
            if let Some(candidate) = numbers.of(value) {
                defined[flow.definition(value).index()].push(candidate);
            }
        }
        let in_memory: Vec<_> = (code.blocks.iter_enumerated())
            .map(|(id, block)| {
                let mut found = numbers.empty_set(block.owner);
                if numbers.count(block.owner) > 0 {
                    for (value, spot) in states.entering(liveness, id).values() {
                        if spot == Spot::Memory
                            && let Some(candidate) = numbers.of(value)
                            && !flow.is_param_of(value, id)
                        {
                            found.insert(candidate);
                        }
                    }
                }
                found
            })
            .collect();
        Self {
            input,
            numbers,
            from: in_memory.clone(),
            in_memory,
            defined,
        }
    }

    /// Records that `block` spills `value`, which is a candidate.
    fn add(&mut self, block: BlockId, value: VReg) {
        let candidate = self.numbers.of(value).expect("a candidate");
        self.from[block.index()].insert(candidate);
    }

    /// Adds to each block's candidates those that all its successors have,
    /// until nothing changes.
    fn solve(&mut self) {
        let Input { code, flow, .. } = self.input;
        let mut pending = VecDeque::from(flow.finished.clone());
        let mut queued = vec![true; code.blocks.len()];
        while let Some(block) = pending.pop_front() {
            queued[block.index()] = false;
            let Some(mut both) = self.leaving(block) else {
                continue;
            };
            let known = &mut self.from[block.index()];
            both.union_with(known);
            if both == *known {
                continue;
            }
            *known = both;
            for edge in &flow.incoming[block.index()] {
                if !std::mem::replace(&mut queued[edge.from.index()], true) {
                    pending.push_back(edge.from);
                }
            }
        }
    }

    /// The candidates that every path out of `block` spills, or nothing where
    /// there can be none.
    fn leaving(&self, block: BlockId) -> Option<BitSet<Candidate>> {
        let code = self.input.code;
        if self.numbers.count(code.blocks[block].owner) == 0 {
            return None;
        }
        let beyond = |target: BlockId| {
            let mut spilled = self.from[target.index()].clone();
            for &candidate in &self.defined[target.index()] {
                spilled.remove(candidate);
            }
            spilled
        };
        let mut targets = (successors(code.blocks[block].terminator).into_iter()).flatten();
        let mut spilled = beyond(targets.next()?);
        if let Some(other) = targets.next() {
            spilled.intersect_with(&beyond(other));
        }
        Some(spilled)
    }

    /// Where the paths that all spill a candidate start: at its definition,
    /// or in each first block from which they do. One that starts with it in
    /// memory was written before. `candidates` lists them by function.
    fn first(&self, candidates: &[Vec<VReg>]) -> Ahead {
        let Input { code, flow, .. } = self.input;
        let mut ahead = Ahead {
            at_definition: vec![false; code.values],
            at_entry: vec![Vec::new(); code.blocks.len()],
        };
        for (value, is_written) in (0..).map(VReg::at).zip(&mut ahead.at_definition) {
            *is_written = (self.numbers.of(value)).is_some_and(|candidate| {
                self.from[flow.definition(value).index()].contains(candidate)
            });
        }
        for (target, block) in code.blocks.iter_enumerated() {
            if self.numbers.count(block.owner) == 0 {
                continue;
            }
            let mut first = self.numbers.empty_set(block.owner);
            for edge in &flow.incoming[target.index()] {
                let mut starting = self.from[target.index()].clone();
                starting.subtract(&self.from[edge.from.index()]);
                first.union_with(&starting);
            }
            first.subtract(&self.in_memory[target.index()]);
            let values = &candidates[block.owner.index()];
            ahead.at_entry[target.index()] = (first.iter())
                .map(|candidate| values[candidate.index()])
                .filter(|value| !ahead.at_definition[value.index()])
                .collect();
        }
        ahead
    }
}
