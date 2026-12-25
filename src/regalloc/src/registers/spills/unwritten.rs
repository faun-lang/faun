//! Finds stores of values that every path has already stored.

use barb::index::{BitSet, index};

use super::super::numbers::Numbers;
use super::super::scan::{Scanned, Shift};
use super::super::states::Spot;
use super::super::{BlockId, BlockPoints, Input, VReg, successors};
use super::ahead::Ahead;
use crate::Register;

// A number for each spilled value that isn't stored at its definition,
// counted within its function.
index!(Tracked);

/// For each block, the values that some path to its end hasn't stored. Values
/// that are stored at their definition aren't included.
pub(super) struct Unwritten {
    numbers: Numbers<Tracked>,
    /// The values that are in memory at the start of each block, which must
    /// have been stored before.
    in_memory: Vec<Vec<Tracked>>,
    at_end: Vec<BitSet<Tracked>>,
}

impl Unwritten {
    /// Solves for the end of every block. The sets start empty and grow until
    /// nothing changes.
    pub(super) fn solve<R: Register>(
        input: Input<'_, R>,
        scanned: &Scanned<R>,
        ahead: &Ahead,
    ) -> Self {
        let Input { code, liveness, .. } = input;
        let is_tracked = |value: VReg| !ahead.at_definition[value.index()];
        let numbers = Numbers::new(code.values, &scanned.spilled, is_tracked);
        let mut unwritten = Self {
            in_memory: (code.blocks.ids())
                .map(|block| in_memory(input, scanned, &numbers, block))
                .collect(),
            at_end: (code.blocks.iter())
                .map(|block| numbers.empty_set(block.owner))
                .collect(),
            numbers,
        };
        let written: Vec<Vec<Tracked>> = (liveness.blocks.iter())
            .map(|block| unwritten.written_in(scanned, ahead, block))
            .collect();
        unwritten.settle(input, &written);
        unwritten
    }

    /// Updates each block from its predecessors until nothing changes.
    fn settle<R: Register>(&mut self, input: Input<'_, R>, written: &[Vec<Tracked>]) {
        let Input { code, flow, .. } = input;
        // Blocks are visited after their predecessors, except on back edges.
        let mut pending = flow.finished.clone();
        let mut queued = vec![true; code.blocks.len()];
        let mut unwritten = BitSet::new(0);
        while let Some(block) = pending.pop() {
            queued[block.index()] = false;
            if self.numbers.count(code.blocks[block].owner) == 0 {
                continue;
            }
            self.enter(input, block, &mut unwritten);
            for &value in &written[block.index()] {
                unwritten.remove(value);
            }
            if unwritten == self.at_end[block.index()] {
                continue;
            }
            self.at_end[block.index()].clone_from(&unwritten);
            for next in (successors(code.blocks[block].terminator).into_iter()).flatten() {
                if !std::mem::replace(&mut queued[next.index()], true) {
                    pending.push(next);
                }
            }
        }
    }

    /// The values that are always stored by the end of `block`, whichever
    /// path led to it.
    fn written_in<R: Register>(
        &self,
        scanned: &Scanned<R>,
        ahead: &Ahead,
        block: &BlockPoints,
    ) -> Vec<Tracked> {
        let at = block.block.index();
        let shifts = shifts_in(&scanned.shifts, block).iter();
        let shifted = (shifts.filter(|shift| shift.is_to_memory())).map(|shift| shift.value);
        let stored = (ahead.at_entry[at].iter().copied()).chain(shifted);
        (self.in_memory[at].iter().copied())
            .chain(stored.filter_map(|value| self.numbers.of(value)))
            .collect()
    }

    /// Sets `unwritten` to the values that some path to the start of `block`
    /// hasn't stored.
    fn enter<R>(&self, input: Input<'_, R>, block: BlockId, unwritten: &mut BitSet<Tracked>) {
        if let Some((first, rest)) = input.flow.incoming[block.index()].split_first() {
            unwritten.clone_from(&self.at_end[first.from.index()]);
            for edge in rest {
                unwritten.union_with(&self.at_end[edge.from.index()]);
            }
        } else {
            let function = input.code.blocks[block].owner;
            *unwritten = self.numbers.empty_set(function);
            for value in (0..self.numbers.count(function)).map(Tracked::at) {
                unwritten.insert(value);
            }
        }
    }

    pub(super) fn is_written(&self, from: BlockId, value: VReg) -> bool {
        (self.numbers.of(value)).is_some_and(|value| !self.at_end[from.index()].contains(value))
    }

    /// Removes the stores of values that every path has already stored. It
    /// removes them from `at_entry`, and returns the shifts without them.
    pub(super) fn leave_out_repeats<R: Register>(
        &self,
        input: Input<'_, R>,
        scanned: &Scanned<R>,
        at_entry: &mut [Vec<VReg>],
    ) -> Vec<Shift<R>> {
        let mut kept = Vec::with_capacity(scanned.shifts.len());
        let mut unwritten = BitSet::new(0);
        for (block, at_entry) in input.liveness.blocks.iter().zip(at_entry) {
            let shifts = shifts_in(&scanned.shifts, block);
            if at_entry.is_empty() && !shifts.iter().any(Shift::is_to_memory) {
                kept.extend(shifts);
                continue;
            }
            self.enter(input, block.block, &mut unwritten);
            for &value in &self.in_memory[block.block.index()] {
                unwritten.remove(value);
            }
            // Returns whether this is the first store of the value on some
            // path, and marks the value as stored. Values that are stored at
            // their definition have no number, so their other stores are
            // never first.
            let mut is_first = |value: VReg| {
                self.numbers.of(value).is_some_and(|value| {
                    let is_first = unwritten.contains(value);
                    unwritten.remove(value);
                    is_first
                })
            };
            at_entry.retain(|&value| is_first(value));
            let shifts = shifts.iter().copied();
            kept.extend(shifts.filter(|shift| !shift.is_to_memory() || is_first(shift.value)));
        }
        kept
    }
}

/// The tracked values that are in memory at the start of `block`.
fn in_memory<R: Register>(
    input: Input<'_, R>,
    scanned: &Scanned<R>,
    numbers: &Numbers<Tracked>,
    block: BlockId,
) -> Vec<Tracked> {
    if numbers.count(input.code.blocks[block].owner) == 0 {
        return Vec::new();
    }
    (scanned.states.entering(input.liveness, block).values())
        .filter(|&(_, spot)| spot == Spot::Memory)
        .filter_map(|(value, _)| numbers.of(value))
        .collect()
}

/// The shifts at the points of `block`.
fn shifts_in<'a, R>(shifts: &'a [Shift<R>], block: &BlockPoints) -> &'a [Shift<R>] {
    let start = shifts.partition_point(|shift| shift.at.index() < block.entry.index());
    let end = shifts.partition_point(|shift| shift.at.index() <= block.terminator.index());
    &shifts[start..end]
}
