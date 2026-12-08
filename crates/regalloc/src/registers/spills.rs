//! Decides where each spilled value is written to its slot.
//!
//! A value never changes, so along any path only its first spill needs a
//! store. A store at the definition covers every path, but runs each time
//! the value is defined, even if the value is spilled only on a cold path.
//! A store at the spill runs only there, but repeats on each iteration of a
//! loop that contains the spill and not the definition. So a value is
//! written where it is spilled when it is spilled in only one place, or
//! only in heavy blocks (rare ones, or ones making a call that spills it),
//! and in no deeper a loop than its definition, and at its definition
//! otherwise. Several stores in heavy blocks are more code than one at the
//! definition, but each runs beside a call or rarely, and the paths without
//! one run none; where every path from the definition spills the value, one
//! store at the definition runs as often. This follows how LLVM's spill
//! placement and regalloc2 weigh where a store goes.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{
    Allocator, BlockId, BlockPoints, Location, Predecessor, Register, Transition, VReg, edges,
    function_count, successors,
};

type Predecessors = [Vec<Predecessor>];

pub(super) struct Spills {
    pub(super) at_definition: Vec<bool>,
    /// Only a value written where it is spilled has a number.
    spill_numbers: Vec<Option<usize>>,
    /// The numbered values written along every path to each block's end.
    written: Vec<Words>,
}

impl Spills {
    pub(super) fn is_already_stored(&self, from: BlockId, value: VReg) -> bool {
        self.at_definition[value.index()]
            || self.spill_numbers[value.index()]
                .is_some_and(|at| self.written[from.index()].has(at))
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Words(Vec<u64>);

impl Words {
    pub(super) fn empty(count: usize) -> Self {
        Self(vec![0; count.div_ceil(64)])
    }

    pub(super) fn full(count: usize) -> Self {
        Self(vec![u64::MAX; count.div_ceil(64)])
    }

    pub(super) fn has(&self, at: usize) -> bool {
        self.0[at / 64] & (1 << (at % 64)) != 0
    }

    pub(super) fn add(&mut self, at: usize) {
        self.0[at / 64] |= 1 << (at % 64);
    }

    pub(super) fn meet(&mut self, other: &Self) {
        for (word, other) in self.0.iter_mut().zip(&other.0) {
            *word &= other;
        }
    }

    pub(super) fn join(&mut self, other: &Self) {
        for (word, other) in self.0.iter_mut().zip(&other.0) {
            *word |= other;
        }
    }

    pub(super) fn meets(&self, other: &Self) -> bool {
        self.0
            .iter()
            .zip(&other.0)
            .any(|(word, other)| word & other != 0)
    }
}

/// Where one value goes from a register into its slot.
#[derive(Clone, Copy, Default)]
struct SpillSites {
    count: u32,
    deepest: u32,
    /// Whether one of them is outside the heavy blocks.
    often: bool,
}

impl SpillSites {
    fn add(&mut self, loop_depth: u32, heavy: bool) {
        self.count = self.count.saturating_add(1);
        self.deepest = self.deepest.max(loop_depth);
        self.often |= !heavy;
    }
}

type Writes = [Vec<SpillWrite>];

#[derive(Clone, Copy, Debug)]
struct SpillWrite {
    transition: usize,
    number: Option<usize>,
}

impl<R: Register> Allocator<'_, R> {
    pub(super) fn place_spills(&mut self, predecessors: &Predecessors) -> Spills {
        let at_definition = self.stored_at_definition();
        // Numbers are per function, so a block's set is only as wide as the
        // set for its own function.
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

    /// A value written where it is spilled is in memory only because it was
    /// written.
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

    fn stored_at_definition(&self) -> Vec<bool> {
        let definition_blocks = self.definition_blocks();
        let mut sites = vec![SpillSites::default(); self.code.values];
        let mut written_in: HashMap<VReg, Vec<BlockId>> = HashMap::default();
        for &transition in &self.transitions {
            if let Some(value) = self.written_into_slot(transition) {
                let block = self.liveness.block_at(transition.at);
                sites[value.index()].add(self.distances.loop_depth(block), self.is_heavy(block));
                written_in.entry(value).or_default().push(block);
            }
        }
        for layout in &self.liveness.blocks {
            for (target, _) in edges(self.code.blocks[layout.block].terminator) {
                let heavy = self.is_heavy(layout.block) || self.is_heavy(target);
                for value in self.stored_on_edge(layout.block, target) {
                    sites[value.index()].add(self.distances.loop_depth(layout.block), heavy);
                }
            }
        }
        sites
            .iter()
            .zip(definition_blocks)
            .enumerate()
            .map(|(value, (sites, definition))| {
                let Some(definition) = definition else {
                    return true;
                };
                (sites.count > 1 && sites.often)
                    || sites.deepest > self.distances.loop_depth(definition)
                    || (sites.count > 1 && {
                        let value = VReg::at(value);
                        let written = written_in.get(&value).map_or(&[][..], Vec::as_slice);
                        self.is_written_on_every_path(value, definition, written)
                    })
            })
            .collect()
    }

    /// Whether every path from `definition` that `value` lives along reaches a
    /// place where it is in memory. Then one store at its definition runs
    /// as often as the stores beside its spills, and takes less code.
    fn is_written_on_every_path(
        &self,
        value: VReg,
        definition: BlockId,
        written: &[BlockId],
    ) -> bool {
        let slot = self.value_spills[value.index()].map(Location::Spill);
        let order = self.blocks_living(value, definition);
        let index: HashMap<BlockId, usize> = order
            .iter()
            .enumerate()
            .map(|(at, &block)| (block, at))
            .collect();
        let mut covered: Vec<bool> = order
            .iter()
            .map(|&block| {
                let entry = self.liveness.blocks[block.index()].entry;
                written.contains(&block)
                    || (block != definition
                        && self.state(entry).and_then(|state| state.location(value)) == slot)
            })
            .collect();
        let mut changed = true;
        while changed {
            changed = false;
            for at in (0..order.len()).rev() {
                let mut targets = successors(self.code.blocks[order[at]].terminator)
                    .into_iter()
                    .flatten()
                    .peekable();
                if !covered[at]
                    && targets.peek().is_some()
                    && targets.all(|target| {
                        target != definition
                            && index.get(&target).is_some_and(|&other| covered[other])
                    })
                {
                    covered[at] = true;
                    changed = true;
                }
            }
        }
        covered[0]
    }

    /// `definition` first, then every block it reaches with `value` live.
    fn blocks_living(&self, value: VReg, definition: BlockId) -> Vec<BlockId> {
        let mut order = vec![definition];
        let mut seen = HashSet::from_iter([definition]);
        let mut at = 0;
        while let Some(&block) = order.get(at) {
            at += 1;
            for target in successors(self.code.blocks[block].terminator)
                .into_iter()
                .flatten()
            {
                let entry = self.liveness.blocks[target.index()].entry;
                if self.liveness.live(entry).contains(value) && seen.insert(target) {
                    order.push(target);
                }
            }
        }
        order
    }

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

    /// Every block's set starts full and only shrinks. So a loop's head
    /// contains what both its entry and the path around the loop have written.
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
        // The blocks of one function are consecutive.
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
