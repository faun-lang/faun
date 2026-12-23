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

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{
    Allocator, BlockId, Flow, Location, Predecessor, Register, Transition, VReg, edges,
    function_count, successors,
};

type Predecessors = [Vec<Predecessor>];

pub(super) struct Spills {
    pub(super) at_definition: Vec<bool>,
    /// The values written on entry to each block.
    pub(super) at_entry: Vec<Vec<VReg>>,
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
#[derive(Clone, Copy)]
enum Site {
    Within(BlockId),
    /// On the edge from one block to another.
    Between(BlockId, BlockId),
}

/// Where values go from registers into their slots, by block.
struct Writes<'a> {
    entry: Vec<Vec<VReg>>,
    transitions: Vec<Vec<SpillWrite>>,
    numbers: &'a [Option<usize>],
}

impl Writes<'_> {
    fn at_entry(&self, block: usize) -> impl Iterator<Item = (VReg, usize)> + '_ {
        (self.entry[block].iter()).filter_map(|&value| Some((value, self.numbers[value.index()]?)))
    }
}

#[derive(Clone, Copy, Debug)]
struct SpillWrite {
    transition: usize,
    number: Option<usize>,
}

impl<R: Register> Allocator<'_, R> {
    pub(super) fn place_spills(&mut self, flow: &Flow) -> Spills {
        let definition_blocks = &flow.definitions;
        let (at_definition, at_entry) = self.choose_sites(flow);
        // Numbers are per function, so a block's set is only as wide as the
        // set for its own function.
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
        let writes = Writes {
            entry: at_entry,
            transitions: self.writes_by_block(&spill_numbers),
            numbers: &spill_numbers,
        };
        let written = self.written_at_ends(flow, &count, &starts, &writes);
        let (redundant, at_entry) =
            self.redundant_writes(&flow.incoming, &starts, &writes, &written);
        let mut at = 0;
        self.transitions.retain(|_| {
            at += 1;
            !redundant[at - 1]
        });
        Spills {
            at_definition,
            at_entry,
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
        starts: &[Vec<usize>],
        writes: &Writes<'_>,
        written: &[Words],
    ) -> (Vec<bool>, Vec<Vec<VReg>>) {
        let mut redundant = vec![false; self.transitions.len()];
        let mut at_entry = vec![Vec::new(); writes.entry.len()];
        let mut stored = Words::empty(0);
        for layout in &self.liveness.blocks {
            let block = layout.block.index();
            if writes.transitions[block].is_empty() && writes.entry[block].is_empty() {
                continue;
            }
            stored.read_entry(predecessors, layout.block, written);
            for &at in &starts[block] {
                stored.add(at);
            }
            for (value, number) in writes.at_entry(block) {
                if !stored.has(number) {
                    stored.add(number);
                    at_entry[block].push(value);
                }
            }
            for &SpillWrite { transition, number } in &writes.transitions[block] {
                redundant[transition] = number.is_none_or(|number| {
                    let already = stored.has(number);
                    stored.add(number);
                    already
                });
            }
        }
        (redundant, at_entry)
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

    /// Which values are written where they are defined, and which on entry to
    /// each block.
    fn choose_sites(&self, flow: &Flow) -> (Vec<bool>, Vec<Vec<VReg>>) {
        let mut sites: Vec<Vec<Site>> = vec![Vec::new(); self.code.values];
        for &transition in &self.transitions {
            if let Some(value) = self.written_into_slot(transition) {
                let block = self.liveness.block_at(transition.at);
                sites[value.index()].push(Site::Within(block));
            }
        }
        for layout in &self.liveness.blocks {
            for (target, _) in edges(self.code.blocks[layout.block].terminator) {
                for value in self.stored_on_edge(layout.block, target) {
                    sites[value.index()].push(Site::Between(layout.block, target));
                }
            }
        }
        let mut at_definition = vec![true; self.code.values];
        let mut at_entry = vec![Vec::new(); self.code.blocks.len()];
        for (at, sites) in sites.iter().enumerate() {
            let Some(definition) = flow.definitions[at] else {
                continue;
            };
            let value = VReg::at(at);
            let blocks = self.written_ahead(value, sites, definition, flow);
            at_definition[at] = blocks.contains(&definition);
            for block in blocks.into_iter().filter(|&block| block != definition) {
                at_entry[block.index()].push(value);
            }
        }
        (at_definition, at_entry)
    }

    /// The blocks that write `value` before it is spilled: none where writing
    /// it at `sites` is as good.
    fn written_ahead(
        &self,
        value: VReg,
        sites: &[Site],
        definition: BlockId,
        flow: &Flow,
    ) -> Vec<BlockId> {
        let deeper = |block| self.distances.is_in_deeper_loop(block, definition);
        let repeats = |site: &Site| match *site {
            Site::Within(block) => deeper(block),
            Site::Between(from, target) => deeper(from) && deeper(target),
        };
        if sites.len() < 2 && !sites.iter().any(repeats) {
            return Vec::new();
        }
        // The block after an edge starts with the value in memory, which says
        // enough unless the edge is in a loop.
        let blocks = (sites.iter())
            .filter_map(|site| match *site {
                Site::Within(block) => Some(block),
                Site::Between(from, _) => repeats(site).then_some(from),
            })
            .collect();
        self.first_spilling(
            value,
            definition,
            &self.before_loops(blocks, definition, flow),
        )
    }

    /// `blocks`, with those in loops `definition` is not in replaced by the
    /// blocks that enter the loops.
    fn before_loops(&self, blocks: Vec<BlockId>, definition: BlockId, flow: &Flow) -> Vec<BlockId> {
        let mut pending = blocks;
        let mut seen: HashSet<BlockId> = pending.iter().copied().collect();
        let mut outside = Vec::new();
        while let Some(block) = pending.pop() {
            if self.distances.is_in_deeper_loop(block, definition) {
                let before = flow.incoming[block.index()].iter().map(|edge| edge.from);
                pending.extend(before.filter(|&from| seen.insert(from)));
            } else {
                outside.push(block);
            }
        }
        outside
    }

    /// The blocks from which every path `value` lives along reaches a place
    /// where it is in memory, and which a path enters from one where that is
    /// not so with `value` in a register.
    fn first_spilling(
        &self,
        value: VReg,
        definition: BlockId,
        written: &[BlockId],
    ) -> Vec<BlockId> {
        let slot = self.value_spills[value.index()].map(Location::Spill);
        let order = self.blocks_living(value, definition);
        let index: HashMap<BlockId, usize> = order
            .iter()
            .enumerate()
            .map(|(at, &block)| (block, at))
            .collect();
        let entered_in_memory = |block: BlockId| {
            let entry = self.liveness.blocks[block.index()].entry;
            block != definition && self.state(entry).and_then(|state| state.location(value)) == slot
        };
        let mut covered: Vec<bool> = order
            .iter()
            .map(|&block| written.contains(&block) || entered_in_memory(block))
            .collect();
        let targets = |at: usize| {
            successors(self.code.blocks[order[at]].terminator)
                .into_iter()
                .flatten()
        };
        let mut changed = true;
        while changed {
            changed = false;
            for at in (0..order.len()).rev() {
                let mut targets = targets(at).peekable();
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
        if covered[0] {
            return vec![definition];
        }
        let mut first = Vec::new();
        for at in (0..order.len()).filter(|&at| !covered[at]) {
            for target in targets(at) {
                if index.get(&target).is_some_and(|&other| covered[other])
                    && !entered_in_memory(target)
                    && !first.contains(&target)
                {
                    first.push(target);
                }
            }
        }
        first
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
        flow: &Flow,
        count: &impl Fn(BlockId) -> usize,
        starts: &[Vec<usize>],
        writes: &Writes<'_>,
    ) -> Vec<Words> {
        let mut written: Vec<Words> = self
            .code
            .blocks
            .ids()
            .map(|block| Words::full(count(block)))
            .collect();
        // Reverse finish order visits each predecessor first except on back edges.
        let mut pending = flow.traversal.finished.clone();
        let mut queued = vec![true; written.len()];
        let mut stored = Words::empty(0);
        while let Some(id) = pending.pop() {
            let block = id.index();
            queued[block] = false;
            if written[block].0.is_empty() {
                continue;
            }
            stored.read_entry(&flow.incoming, id, &written);
            for &at in &starts[block] {
                stored.add(at);
            }
            let transitions = writes.transitions[block].iter();
            for number in (writes.at_entry(block).map(|(_, number)| number))
                .chain(transitions.filter_map(|write| write.number))
            {
                stored.add(number);
            }
            if stored != written[block] {
                std::mem::swap(&mut stored, &mut written[block]);
                for next in successors(self.code.blocks[id].terminator)
                    .into_iter()
                    .flatten()
                {
                    if !queued[next.index()] {
                        pending.push(next);
                        queued[next.index()] = true;
                    }
                }
            }
        }
        written
    }
}

impl Words {
    fn read_entry(&mut self, predecessors: &Predecessors, block: BlockId, written: &[Self]) {
        let Some((first, rest)) = predecessors[block.index()].split_first() else {
            self.0.clear();
            self.0.resize(written[block.index()].0.len(), 0);
            return;
        };
        self.0.clone_from(&written[first.from.index()].0);
        for edge in rest {
            self.meet(&written[edge.from.index()]);
        }
    }
}
