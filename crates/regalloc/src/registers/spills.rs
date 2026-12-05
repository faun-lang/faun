//! Decides where each spilled value is written to its slot.
//!
//! A value never changes. Once its slot contains the value, the slot keeps
//! it for good, so along any path only the first spill of the value needs
//! to be written. Writing the value at its definition covers every path at
//! once. But it costs a store each time the value is defined, even though
//! the value may be spilled only on a cold path, such as around a rarely
//! taken call. Writing the value where it is spilled costs a store only
//! where the spill happens. But the spill then happens on each iteration
//! of a loop that contains it, if the value was defined outside that loop.
//!
//! So a value is written where it is spilled when it is spilled in only
//! one place, and that place is in no deeper a loop than its definition.
//! This follows how LLVM's spill placement and regalloc2 weigh where a
//! store goes. The store then runs no more often than the value is
//! defined, and it is still one instruction. Otherwise the value is
//! written at its definition, just as a loop-invariant store is hoisted
//! out of the loop. After that, a spill is written only where no path to
//! it has already written the value.

use super::{
    Allocator, BlockId, BlockPoints, Location, Predecessor, Register, Transition, VReg, edges,
    function_count,
};

/// Each block's predecessors, with the arguments each one passes to the
/// block.
type Predecessors = [Vec<Predecessor>];

/// Records where each spilled value is written to its slot.
pub(super) struct Spills {
    /// Whether each value is written at its definition.
    pub(super) at_definition: Vec<bool>,
    /// The number of each value that is written where it is spilled.
    /// Numbers start from zero.
    spill_numbers: Vec<Option<usize>>,
    /// For each block, which of those values have been written along every
    /// path to the block's end.
    written: Vec<Words>,
}

impl Spills {
    /// Returns whether a move of `value` into its slot at the end of `from`
    /// writes nothing new.
    pub(super) fn is_already_stored(&self, from: BlockId, value: VReg) -> bool {
        self.at_definition[value.index()]
            || self.spill_numbers[value.index()]
                .is_some_and(|at| self.written[from.index()].has(at))
    }
}

/// A set of the values that are written where they are spilled, indexed by
/// their numbers.
#[derive(Clone, PartialEq, Eq)]
struct Words(Vec<u64>);

impl Words {
    fn empty(count: usize) -> Self {
        Self(vec![0; count.div_ceil(64)])
    }

    fn full(count: usize) -> Self {
        Self(vec![u64::MAX; count.div_ceil(64)])
    }

    fn has(&self, at: usize) -> bool {
        self.0[at / 64] & (1 << (at % 64)) != 0
    }

    fn add(&mut self, at: usize) {
        self.0[at / 64] |= 1 << (at % 64);
    }

    fn meet(&mut self, other: &Self) {
        for (word, other) in self.0.iter_mut().zip(&other.0) {
            *word &= other;
        }
    }
}

/// Each block's transitions that write a value into its own slot.
///
/// Each entry gives the transition's position in the list. It also gives
/// the value's number, if the value is written where it is spilled.
type Writes = [Vec<SpillWrite>];

#[derive(Clone, Copy, Debug)]
struct SpillWrite {
    transition: usize,
    number: Option<usize>,
}

impl<R: Register> Allocator<'_, R> {
    /// Decides where each spilled value is written, and drops each
    /// transition into memory that writes nothing new.
    pub(super) fn place_spills(&mut self, predecessors: &Predecessors) -> Spills {
        let at_definition = self.stored_at_definition();
        // The values that are written where they are spilled are numbered
        // separately within each function. So the set for a block is as
        // wide as the set for its own function.
        let definition_blocks = self.definition_blocks();
        let owners = function_count(self.code);
        let mut spill_numbers = vec![None; self.code.values];
        let mut counts = vec![0; owners];
        for (value, slot) in self.value_spills.iter().enumerate() {
            if let (Some(_), false, Some(block)) =
                (slot, at_definition[value], definition_blocks[value])
            {
                let count = &mut counts[self.code.blocks[block].owner.index()];
                spill_numbers[value] = Some(*count);
                *count += 1;
            }
        }
        let count = |block: BlockId| counts[self.code.blocks[block].owner.index()];
        let starts = self.starting_in_memory(&spill_numbers, &count);
        let writes = self.writes_by_block(&spill_numbers);
        let written = self.written_at_ends(predecessors, &count, &starts, &writes);
        let redundant = self.redundant_writes(predecessors, &count, &starts, &writes, &written);
        let mut at = 0;
        self.transitions.retain(|_| {
            at += 1;
            !redundant[at - 1]
        });
        Spills {
            at_definition,
            spill_numbers,
            written,
        }
    }

    /// Returns each block's transitions that write a value into its own
    /// slot.
    fn writes_by_block(&self, spill_numbers: &[Option<usize>]) -> Vec<Vec<SpillWrite>> {
        let mut writes = vec![Vec::new(); self.code.blocks.len()];
        for (at, &transition) in self.transitions.iter().enumerate() {
            if let Some(value) = self.written_into_slot(transition) {
                let block = self.liveness.block_at(transition.at).index();
                writes[block].push(SpillWrite {
                    transition: at,
                    number: spill_numbers[value.index()],
                });
            }
        }
        writes
    }

    /// Returns whether each transition writes nothing new.
    ///
    /// A transition writes nothing new when its value is written at its
    /// definition, or when every path to the transition has already written
    /// the value.
    fn redundant_writes(
        &self,
        predecessors: &Predecessors,
        count: &impl Fn(BlockId) -> usize,
        starts: &[Vec<usize>],
        writes: &Writes,
        written: &[Words],
    ) -> Vec<bool> {
        let mut redundant = vec![false; self.transitions.len()];
        for layout in &self.liveness.blocks {
            let block = layout.block.index();
            let mut stored =
                written_at_entry(predecessors, layout.block, count(layout.block), written);
            for &at in &starts[block] {
                stored.add(at);
            }
            for &SpillWrite { transition, number } in &writes[block] {
                redundant[transition] = number.is_none_or(|number| {
                    let already = stored.has(number);
                    stored.add(number);
                    already
                });
            }
        }
        redundant
    }

    /// Returns the numbers of the values each block starts with in memory.
    ///
    /// Only values that are written where they are spilled are counted.
    /// Such a value is in memory only because it was written.
    fn starting_in_memory(
        &self,
        spill_numbers: &[Option<usize>],
        count: &impl Fn(BlockId) -> usize,
    ) -> Vec<Vec<usize>> {
        let mut starts = vec![Vec::new(); self.code.blocks.len()];
        for layout in &self.liveness.blocks {
            if count(layout.block) == 0 {
                continue;
            }
            if let Some(state) = self.state(layout.entry) {
                starts[layout.block.index()] = self
                    .liveness
                    .live(layout.entry)
                    .iter()
                    .filter(|&value| matches!(state.location(value), Some(Location::Spill(_))))
                    .filter_map(|value| spill_numbers[value.index()])
                    .collect();
            }
        }
        starts
    }

    /// Returns the value that `transition` writes into its own slot from a
    /// register.
    fn written_into_slot(&self, transition: Transition<R>) -> Option<VReg> {
        match (transition.from, transition.to) {
            (Location::Register(_), Location::Spill(slot))
                if self.value_spills[transition.value.index()] == Some(slot) =>
            {
                Some(transition.value)
            }
            _ => None,
        }
    }

    /// Returns whether each value is written at its definition.
    ///
    /// A value is written there when it is spilled in more than one place,
    /// or in a deeper loop than its definition.
    fn stored_at_definition(&self) -> Vec<bool> {
        let depth = self.loop_depths();
        let definition_blocks = self.definition_blocks();
        // For each value, how many places spill it, and the depth of the
        // deepest of those places.
        let mut places = vec![(0u32, 0u32); self.code.values];
        let mut count_spill = |value: VReg, block: BlockId| {
            let (count, deepest) = &mut places[value.index()];
            *count = count.saturating_add(1);
            *deepest = (*deepest).max(depth[block.index()]);
        };
        for &transition in &self.transitions {
            if let Some(value) = self.written_into_slot(transition) {
                count_spill(value, self.liveness.block_at(transition.at));
            }
        }
        for layout in &self.liveness.blocks {
            for (target, _) in edges(self.code.blocks[layout.block].terminator) {
                for value in self.stored_on_edge(layout.block, target) {
                    count_spill(value, layout.block);
                }
            }
        }
        (0..self.code.values)
            .map(|at| {
                let (count, deepest) = places[at];
                count > 1
                    || definition_blocks[at].is_none_or(|block| deepest > depth[block.index()])
            })
            .collect()
    }

    /// Returns the block where each value is defined.
    fn definition_blocks(&self) -> Vec<Option<BlockId>> {
        let mut definition_blocks = vec![None; self.code.values];
        for layout in &self.liveness.blocks {
            let block = self.code.blocks[layout.block];
            for &param in &self.code.block_params[block.params.range()] {
                definition_blocks[param.index()] = Some(layout.block);
            }
            for points in &layout.instructions {
                if let Some(result) = self.code.instructions[points.instruction].result {
                    definition_blocks[result.index()] = Some(layout.block);
                }
            }
        }
        definition_blocks
    }

    /// Returns how many loops contain each block.
    ///
    /// A loop is the run of blocks from its head to the last block that
    /// branches back to the head.
    fn loop_depths(&self) -> Vec<u32> {
        let mut depth = vec![0; self.code.blocks.len()];
        for layout in &self.liveness.blocks {
            let from = layout.block.index();
            for (target, _) in edges(self.code.blocks[layout.block].terminator) {
                if target.index() <= from {
                    for block_depth in &mut depth[target.index()..=from] {
                        *block_depth += 1;
                    }
                }
            }
        }
        depth
    }

    /// Returns the values that the edge from `from` to `target` moves from a
    /// register into their own slots.
    ///
    /// The result omits any parameter that the edge passes a value to.
    fn stored_on_edge(&self, from: BlockId, target: BlockId) -> Vec<VReg> {
        let (Some(end), Some(start)) = (
            self.state(self.liveness.blocks[from.index()].terminator),
            self.state(self.liveness.blocks[target.index()].entry),
        ) else {
            return Vec::new();
        };
        let block = self.code.blocks[target];
        let params = &self.code.block_params[block.params.range()];
        self.liveness
            .live(self.liveness.blocks[target.index()].entry)
            .iter()
            .filter(|&value| {
                let Some(slot) = self.value_spills[value.index()] else {
                    return false;
                };
                start.location(value) == Some(Location::Spill(slot))
                    && matches!(end.location(value), Some(Location::Register(_)))
                    && !params.contains(&value)
            })
            .collect()
    }

    /// Returns what has been written to memory along every path to each
    /// block's end.
    ///
    /// The computation starts with every block's set containing everything.
    /// The sets then shrink until no block's set changes. This way, a loop's
    /// head contains what both its entry and the path around the loop have
    /// written.
    fn written_at_ends(
        &self,
        predecessors: &Predecessors,
        count: &impl Fn(BlockId) -> usize,
        starts: &[Vec<usize>],
        writes: &Writes,
    ) -> Vec<Words> {
        let mut written: Vec<Words> = self
            .code
            .blocks
            .ids()
            .map(|block| Words::full(count(block)))
            .collect();
        // The blocks of one function are consecutive. So each function is
        // computed on its own, until nothing in it changes.
        let blocks = &self.liveness.blocks;
        let mut first = 0;
        while first < blocks.len() {
            let owner = self.code.blocks[blocks[first].block].owner;
            let end = blocks[first..]
                .iter()
                .position(|layout| self.code.blocks[layout.block].owner != owner)
                .map_or(blocks.len(), |run| first + run);
            if count(blocks[first].block) > 0 {
                Self::settle(
                    &blocks[first..end],
                    predecessors,
                    count,
                    starts,
                    writes,
                    &mut written,
                );
            }
            first = end;
        }
        written
    }

    /// Computes what each block in `function` has written by its end, and
    /// repeats until no block's result changes.
    fn settle(
        function: &[BlockPoints],
        predecessors: &Predecessors,
        count: &impl Fn(BlockId) -> usize,
        starts: &[Vec<usize>],
        writes: &Writes,
        written: &mut [Words],
    ) {
        let mut changed = true;
        while changed {
            changed = false;
            for layout in function {
                let block = layout.block.index();
                let mut stored =
                    written_at_entry(predecessors, layout.block, count(layout.block), written);
                for &at in &starts[block] {
                    stored.add(at);
                }
                for number in writes[block].iter().filter_map(|write| write.number) {
                    stored.add(number);
                }
                if stored != written[block] {
                    written[block] = stored;
                    changed = true;
                }
            }
        }
    }
}

/// Returns what every path into `block` has written to memory.
///
/// That is what the end of every predecessor contains.
fn written_at_entry(
    predecessors: &Predecessors,
    block: BlockId,
    count: usize,
    written: &[Words],
) -> Words {
    let mut common: Option<Words> = None;
    for predecessor in &predecessors[block.index()] {
        let from = &written[predecessor.from.index()];
        match &mut common {
            None => common = Some(from.clone()),
            Some(common) => common.meet(from),
        }
    }
    common.unwrap_or_else(|| Words::empty(count))
}
