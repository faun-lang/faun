//! Decides where each spilled value is written to its slot.
//!
//! A value never changes, so along any path only its first spill needs a
//! store. A store at the definition covers every path, but runs each time
//! the value is defined, even if the value is spilled only on a cold path.
//! A store at the spill runs only there, but repeats on each iteration of a
//! loop that contains the spill and not the definition, and several of them
//! are more code. So a value spilled in one place outside such a loop is
//! written there. Any other is written on entry to each first block from
//! which every path spills it or enters a loop that does: a path that spills
//! it mostly runs one store, and a path that does not mostly runs none. Where
//! that block is the one defining it, it is written at its definition.
//!
//! [`choose_sites`] decides that. A store is then left out where every path
//! to it has written the value already ([`Unwritten`]).

use barb::index::{BitSet, index};

use super::scan::{Scanned, Shift};
use super::states::{Carried, Spot, States};
use super::{BlockId, BlockPoints, Input, Point, VReg, successors};
use crate::Register;

/// Where values are written to their slots. The shifts and edges that take a
/// value to memory write it where none of `writes` has.
pub(super) struct Stores<R> {
    /// In order of point.
    pub(super) writes: Vec<Write<R>>,
    /// Whether each of the walk's shifts is to be left out, because it takes
    /// a value to a slot that already contains it.
    pub(super) redundant: Vec<bool>,
    at_definition: Vec<bool>,
    unwritten: Unwritten,
}

/// A value is written to its slot from the register it is in at a point.
#[derive(Clone, Copy, Debug)]
pub(super) struct Write<R> {
    pub(super) at: Point,
    pub(super) value: VReg,
    pub(super) register: R,
}

impl<R> Stores<R> {
    /// Whether the slot of `value` contains it at the end of `from`.
    pub(super) fn is_written(&self, from: BlockId, value: VReg) -> bool {
        self.at_definition[value.index()] || self.unwritten.is_written(from, value)
    }
}

pub(super) fn place_stores<R: Register>(input: Input<'_, R>, scanned: &Scanned<R>) -> Stores<R> {
    let mut sites = choose_sites(input, scanned);
    let numbers = Numbers::new(input, scanned, &sites.at_definition);
    let unwritten = Unwritten::solve(input, scanned, numbers, &sites.at_entry);
    let redundant = unwritten.leave_out_repeats(input, scanned, &mut sites.at_entry);
    Stores {
        writes: sites.writes(input, scanned),
        redundant,
        at_definition: sites.at_definition,
        unwritten,
    }
}

/// The shifts made within a block, as indices of [`Scanned::shifts`].
fn shifts_in<R>(shifts: &[Shift<R>], block: &BlockPoints) -> std::ops::Range<usize> {
    let start = shifts.partition_point(|shift| shift.at.index() < block.entry.index());
    let end = shifts.partition_point(|shift| shift.at.index() <= block.terminator.index());
    start..end
}

impl<R: Register> Shift<R> {
    const fn is_to_memory(&self) -> bool {
        matches!((self.from, self.to), (Spot::Register(_), Spot::Memory))
    }
}

struct Sites {
    at_definition: Vec<bool>,
    at_entry: Vec<Vec<VReg>>,
}

impl Sites {
    fn writes<R: Register>(&self, input: Input<'_, R>, scanned: &Scanned<R>) -> Vec<Write<R>> {
        let Input { code, liveness, .. } = input;
        let mut writes = Vec::new();
        let mut write = |at, value, spot| {
            if let Some(Spot::Register(register)) = spot {
                writes.push(Write {
                    at,
                    value,
                    register,
                });
            }
        };
        let is_written_defined = |value: VReg| self.at_definition[value.index()];
        for block in &liveness.blocks {
            let entering = scanned.states.entering(liveness, block.block);
            let params = code.params(block.block).iter();
            let defined = params.filter(|&&param| is_written_defined(param));
            for &value in defined.chain(&self.at_entry[block.block.index()]) {
                write(block.entry, value, entering.spot(value));
            }
            for points in &block.instructions {
                if let Some(result) = code.instructions[points.instruction].result
                    && is_written_defined(result)
                {
                    let spot = scanned.results[points.instruction.index()];
                    write(points.late, result, spot);
                }
            }
        }
        writes
    }
}

/// Where a value goes from a register to memory.
#[derive(Clone, Copy)]
enum Spill {
    Within(BlockId),
    /// On the edge from one block to another.
    Between(BlockId, BlockId),
}

struct Spilled {
    value: VReg,
    at: Spill,
}

/// Chooses the stores that are worth making before the value is spilled.
fn choose_sites<R: Register>(input: Input<'_, R>, scanned: &Scanned<R>) -> Sites {
    let mut sites = Sites {
        at_definition: vec![false; input.code.values],
        at_entry: vec![Vec::new(); input.code.blocks.len()],
    };
    let mut spills = spills(input, scanned);
    spills.sort_by_key(|spill| spill.value);
    let mut search = Search::new(input, &scanned.states);
    for spills in spills.chunk_by(|left, right| left.value == right.value) {
        let value = spills[0].value;
        let definition = input.flow.definitions[value.index()].expect("a live value is defined");
        for block in search.written_ahead(value, definition, spills) {
            if block == definition {
                sites.at_definition[value.index()] = true;
            } else {
                sites.at_entry[block.index()].push(value);
            }
        }
    }
    sites
}

fn spills<R: Register>(input: Input<'_, R>, scanned: &Scanned<R>) -> Vec<Spilled> {
    let mut spills: Vec<_> = (scanned.shifts.iter())
        .filter(|shift| shift.is_to_memory())
        .map(|shift| Spilled {
            value: shift.value,
            at: Spill::Within(input.liveness.block_at(shift.at)),
        })
        .collect();
    for (from, block) in input.code.blocks.iter_enumerated() {
        for target in successors(block.terminator).into_iter().flatten() {
            let carried = scanned.states.carried(input, from, target);
            spills.extend(
                carried
                    .filter(Carried::is_to_memory)
                    .map(|carried| Spilled {
                        value: carried.value,
                        at: Spill::Between(from, target),
                    }),
            );
        }
    }
    spills
}

/// Looks for the blocks to write one value in, reusing its memory for the
/// next.
struct Search<'a, R: 'static> {
    input: Input<'a, R>,
    states: &'a States<R>,
    /// The blocks the value is live in, its definition first and then each
    /// after one before it.
    living: Vec<BlockId>,
    seen: Marks,
    /// The blocks that start with the value in memory.
    entered_in_memory: Marks,
    /// The blocks from which every path spills the value.
    spilling: Marks,
}

impl<'a, R: Register> Search<'a, R> {
    fn new(input: Input<'a, R>, states: &'a States<R>) -> Self {
        let marks = || Marks::new(input.code.blocks.len());
        Self {
            input,
            states,
            living: Vec::new(),
            seen: marks(),
            entered_in_memory: marks(),
            spilling: marks(),
        }
    }

    /// The blocks that write `value` before it is spilled: none where writing
    /// it where it is spilled is as good.
    fn written_ahead(
        &mut self,
        value: VReg,
        definition: BlockId,
        spills: &[Spilled],
    ) -> Vec<BlockId> {
        let loops = &self.input.flow.loops;
        let deeper = |block| loops.is_in_deeper_loop(block, definition);
        let repeats = |spill: &Spilled| match spill.at {
            Spill::Within(block) => deeper(block),
            Spill::Between(from, target) => deeper(from) && deeper(target),
        };
        if spills.len() < 2 && !spills.iter().any(repeats) {
            return Vec::new();
        }
        // The block after an edge starts with the value in memory, which says
        // enough unless the edge is in a loop.
        let blocks = (spills.iter())
            .filter_map(|spill| match spill.at {
                Spill::Within(block) => Some(block),
                Spill::Between(from, _) => repeats(spill).then_some(from),
            })
            .collect();
        self.find_living(value, definition);
        self.spilling.clear();
        self.mark_before_loops(blocks, definition);
        self.find_always_spilling();
        self.first_spilling(definition)
    }

    /// Finds the blocks `definition` reaches with `value` live.
    fn find_living(&mut self, value: VReg, definition: BlockId) {
        let Input { code, liveness, .. } = self.input;
        self.living.clear();
        self.living.push(definition);
        self.seen.clear();
        self.seen.insert(definition);
        self.entered_in_memory.clear();
        let mut at = 0;
        while let Some(&block) = self.living.get(at) {
            at += 1;
            for target in successors(code.blocks[block].terminator)
                .into_iter()
                .flatten()
            {
                if self.seen.contains(target) {
                    continue;
                }
                if let Some(spot) = self.states.entering(liveness, target).spot(value) {
                    self.seen.insert(target);
                    self.living.push(target);
                    if spot == Spot::Memory {
                        self.entered_in_memory.insert(target);
                    }
                }
            }
        }
    }

    /// Marks `blocks` as spilling the value, but for those in loops that
    /// `definition` is not in, the blocks that enter the loops.
    fn mark_before_loops(&mut self, blocks: Vec<BlockId>, definition: BlockId) {
        let flow = self.input.flow;
        self.seen.clear();
        let mut pending = blocks;
        while let Some(block) = pending.pop() {
            if !self.seen.insert(block) {
                continue;
            }
            if flow.loops.is_in_deeper_loop(block, definition) {
                pending.extend(flow.incoming[block.index()].iter().map(|edge| edge.from));
            } else {
                self.spilling.insert(block);
            }
        }
    }

    /// Marks the blocks from which every path reaches one that spills the
    /// value or starts with it in memory.
    fn find_always_spilling(&mut self) {
        let code = self.input.code;
        for &block in &self.living {
            if self.entered_in_memory.contains(block) {
                self.spilling.insert(block);
            }
        }
        let definition = self.living[0];
        let mut changed = true;
        while changed {
            changed = false;
            for &block in self.living.iter().rev() {
                let mut targets = successors(code.blocks[block].terminator)
                    .into_iter()
                    .flatten()
                    .peekable();
                if targets.peek().is_some()
                    && targets.all(|target| target != definition && self.spilling.contains(target))
                {
                    changed |= self.spilling.insert(block);
                }
            }
        }
    }

    /// The first blocks on each path from which every path spills the value.
    /// One that starts with it in memory was written before.
    fn first_spilling(&self, definition: BlockId) -> Vec<BlockId> {
        if self.spilling.contains(definition) {
            return vec![definition];
        }
        let mut first = Vec::new();
        for &block in &self.living {
            if self.spilling.contains(block) {
                continue;
            }
            let terminator = self.input.code.blocks[block].terminator;
            for target in successors(terminator).into_iter().flatten() {
                if self.spilling.contains(target)
                    && !self.entered_in_memory.contains(target)
                    && !first.contains(&target)
                {
                    first.push(target);
                }
            }
        }
        first
    }
}

/// A set of blocks that is emptied without visiting them.
struct Marks {
    /// The round each block was last added in.
    rounds: Vec<u32>,
    round: u32,
}

impl Marks {
    fn new(blocks: usize) -> Self {
        Self {
            rounds: vec![0; blocks],
            round: 1,
        }
    }

    const fn clear(&mut self) {
        self.round += 1;
    }

    fn contains(&self, block: BlockId) -> bool {
        self.rounds[block.index()] == self.round
    }

    /// Returns whether `block` was not there yet.
    fn insert(&mut self, block: BlockId) -> bool {
        std::mem::replace(&mut self.rounds[block.index()], self.round) != self.round
    }
}

// A value that is not written at its definition, by its place among those of
// its function.
index!(Late);

/// The [`Late`] values of every function.
struct Numbers {
    of: Vec<Option<Late>>,
    /// How many each function has.
    counts: Vec<usize>,
}

impl Numbers {
    /// A set of them is only as wide as its own function needs.
    fn new<R: Register>(input: Input<'_, R>, scanned: &Scanned<R>, at_definition: &[bool]) -> Self {
        let mut of = vec![None; input.code.values];
        let number = |values: &Vec<VReg>| {
            let late = values.iter().filter(|value| !at_definition[value.index()]);
            let mut count = 0;
            for value in late {
                of[value.index()] = Some(Late::at(count));
                count += 1;
            }
            count
        };
        let counts = scanned.spilled.iter().map(number).collect();
        Self { of, counts }
    }
}

/// The values that some path to the end of each block leaves unwritten.
struct Unwritten {
    numbers: Numbers,
    at_end: Vec<BitSet<Late>>,
}

impl Unwritten {
    /// Every block's set starts empty and only grows. So a loop's head has
    /// what either its entry or the path around the loop leaves unwritten.
    fn solve<R: Register>(
        input: Input<'_, R>,
        scanned: &Scanned<R>,
        numbers: Numbers,
        at_entry: &[Vec<VReg>],
    ) -> Self {
        let Input {
            code,
            flow,
            liveness,
        } = input;
        let count = |block: BlockId| numbers.counts[code.blocks[block].owner.index()];
        let empty = code.blocks.ids().map(|block| BitSet::new(count(block)));
        let mut solved = Self {
            at_end: empty.collect(),
            numbers,
        };
        let written: Vec<Vec<Late>> = (liveness.blocks.iter())
            .map(|block| solved.written_in(input, scanned, at_entry, block))
            .collect();
        // Reverse finish order visits each predecessor first except on back
        // edges.
        let mut pending = flow.finished.clone();
        let mut queued = vec![true; code.blocks.len()];
        while let Some(block) = pending.pop() {
            queued[block.index()] = false;
            if solved.numbers.counts[code.blocks[block].owner.index()] == 0 {
                continue;
            }
            let mut unwritten = solved.entering(input, block);
            for &late in &written[block.index()] {
                unwritten.remove(late);
            }
            if unwritten != solved.at_end[block.index()] {
                solved.at_end[block.index()] = unwritten;
                for next in successors(code.blocks[block].terminator)
                    .into_iter()
                    .flatten()
                {
                    if !std::mem::replace(&mut queued[next.index()], true) {
                        pending.push(next);
                    }
                }
            }
        }
        solved
    }

    /// The late values in their slots at the end of `block` whatever came
    /// before it.
    fn written_in<R: Register>(
        &self,
        input: Input<'_, R>,
        scanned: &Scanned<R>,
        at_entry: &[Vec<VReg>],
        block: &BlockPoints,
    ) -> Vec<Late> {
        if self.numbers.counts[input.code.blocks[block.block].owner.index()] == 0 {
            return Vec::new();
        }
        let entering = in_memory(input, &scanned.states, block.block);
        let shifts = &scanned.shifts[shifts_in(&scanned.shifts, block)];
        let shifted = (shifts.iter().filter(|shift| shift.is_to_memory())).map(|shift| shift.value);
        (entering.chain(at_entry[block.block.index()].iter().copied()))
            .chain(shifted)
            .filter_map(|value| self.numbers.of[value.index()])
            .collect()
    }

    /// What some path to the start of `block` leaves unwritten.
    fn entering<R: Register>(&self, input: Input<'_, R>, block: BlockId) -> BitSet<Late> {
        let count = self.numbers.counts[input.code.blocks[block].owner.index()];
        let mut unwritten = BitSet::new(count);
        let incoming = &input.flow.incoming[block.index()];
        for edge in incoming {
            unwritten.union_with(&self.at_end[edge.from.index()]);
        }
        if incoming.is_empty() {
            for late in (0..count).map(Late::at) {
                unwritten.insert(late);
            }
        }
        unwritten
    }

    fn is_written(&self, from: BlockId, value: VReg) -> bool {
        self.numbers.of[value.index()].is_some_and(|late| !self.at_end[from.index()].contains(late))
    }

    /// Leaves out the stores of values that every path has written before:
    /// removes them from `at_entry`, and returns which shifts are.
    fn leave_out_repeats<R: Register>(
        &self,
        input: Input<'_, R>,
        scanned: &Scanned<R>,
        at_entry: &mut [Vec<VReg>],
    ) -> Vec<bool> {
        let mut redundant = vec![false; scanned.shifts.len()];
        for block in &input.liveness.blocks {
            let shifts = shifts_in(&scanned.shifts, block);
            let entry = &mut at_entry[block.block.index()];
            let to_memory = |&at: &usize| scanned.shifts[at].is_to_memory();
            if entry.is_empty() && !shifts.clone().any(|at| to_memory(&at)) {
                continue;
            }
            let mut unwritten = self.entering(input, block.block);
            for value in in_memory(input, &scanned.states, block.block) {
                if let Some(late) = self.numbers.of[value.index()] {
                    unwritten.remove(late);
                }
            }
            // Whether nothing had written the value, which something now does.
            let mut write = |value: VReg| {
                self.numbers.of[value.index()].is_some_and(|late| {
                    let is_first = unwritten.contains(late);
                    unwritten.remove(late);
                    is_first
                })
            };
            entry.retain(|&value| write(value));
            for at in shifts.filter(to_memory) {
                redundant[at] = !write(scanned.shifts[at].value);
            }
        }
        redundant
    }
}

/// The values in memory as `block` starts.
fn in_memory<'a, R: Register>(
    input: Input<'a, R>,
    states: &'a States<R>,
    block: BlockId,
) -> impl Iterator<Item = VReg> + 'a {
    (states.entering(input.liveness, block).values())
        .filter(|&(_, spot)| spot == Spot::Memory)
        .map(|(value, _)| value)
}
