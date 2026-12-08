//! Checks that a value in its slot was written there on every path.
//!
//! [`spills`](super::spills) leaves out each store another one makes
//! redundant, and nothing else in an allocation says that a slot contains
//! its value. This follows the stores, the moves into slots at each point
//! and on each edge, and the values defined in their slots, and fails where
//! a value is in its slot at a point that some path reaches without writing
//! it.

use rustc_hash::FxHashMap as HashMap;

use super::spills::Words;
use super::{
    Allocator, BlockId, BlockPoints, EdgeMoves, FunctionId, Location, Place, Register, Store, VReg,
    function_count,
};

/// A write of the slot numbered `slot` within its function, at a point.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Write {
    at: usize,
    slot: usize,
}

struct Slots {
    /// Each spilled value's number within its function.
    numbers: Vec<Option<usize>>,
    by_slot: HashMap<(FunctionId, u32), usize>,
    /// How many each function has.
    counts: Vec<usize>,
}

impl<R: Register> Allocator<'_, R> {
    pub(super) fn verify_slots_written(&self, stores: &[Store<R>]) -> Result<(), String> {
        let slots = self.numbered_slots();
        let writes = self.slot_writes(&slots, stores);
        let entering = self.written_entering(&slots, &writes);
        for layout in &self.liveness.blocks {
            let mut written = entering[layout.block.index()].clone();
            let mut writes = writes_in(&writes, layout).iter().peekable();
            for at in layout.entry.index()..=layout.terminator.index() {
                while let Some(write) = writes.next_if(|write| write.at == at) {
                    written.add(write.slot);
                }
                let state = self
                    .states
                    .at(self.liveness, at)
                    .ok_or_else(|| format!("allocation has no state at p{at}"))?;
                for (value, location) in state.values() {
                    if let (Location::Spill(_), Some(slot)) =
                        (location, slots.numbers[value.index()])
                        && !written.has(slot)
                    {
                        return Err(format!(
                            "v{} is in a slot that a path to p{at} did not write",
                            value.index()
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn numbered_slots(&self) -> Slots {
        let mut slots = Slots {
            numbers: vec![None; self.code.values],
            by_slot: HashMap::default(),
            counts: vec![0; function_count(self.code)],
        };
        for layout in &self.liveness.blocks {
            let block = self.code.blocks[layout.block];
            let results = layout
                .instructions
                .iter()
                .filter_map(|points| self.code.instructions[points.instruction].result);
            let params = &self.code.block_params[block.params.range()];
            for value in params.iter().copied().chain(results) {
                if let Some(slot) = self.value_spills[value.index()] {
                    let count = &mut slots.counts[block.owner.index()];
                    slots.numbers[value.index()] = Some(*count);
                    slots.by_slot.insert((block.owner, slot.0), *count);
                    *count += 1;
                }
            }
        }
        slots
    }

    /// The writes at points, ordered by point.
    fn slot_writes(&self, slots: &Slots, stores: &[Store<R>]) -> Vec<Write> {
        let mut writes = Vec::new();
        let mut write = |at: super::Point, value: VReg| {
            if let Some(slot) = slots.numbers[value.index()] {
                writes.push(Write {
                    at: at.index(),
                    slot,
                });
            }
        };
        for &transition in &self.transitions {
            if matches!(transition.to, Location::Spill(_)) {
                write(transition.at, transition.value);
            }
        }
        for layout in &self.liveness.blocks {
            let block = self.code.blocks[layout.block];
            let kept = |at| {
                stores[stores.partition_point(|store| store.at.0 < at)..]
                    .iter()
                    .take_while(move |store| store.at.0 == at)
            };
            let mut define = |at: super::Point, value: VReg| {
                let in_slot = matches!(self.location(at, value), Ok(Location::Spill(_)));
                let slot = self.value_spills[value.index()];
                if in_slot || kept(at.0).any(|store| Some(store.slot) == slot) {
                    write(at, value);
                }
            };
            for &param in &self.code.block_params[block.params.range()] {
                define(layout.entry, param);
            }
            for points in &layout.instructions {
                if let Some(result) = self.code.instructions[points.instruction].result {
                    define(points.late, result);
                }
            }
        }
        writes.sort_unstable();
        writes
    }

    /// The slots written on every path to each block's entry. Each set
    /// starts full and only shrinks, as in [`super::spills`].
    fn written_entering(&self, slots: &Slots, writes: &[Write]) -> Vec<Words> {
        let count = |block: BlockId| slots.counts[self.code.blocks[block].owner.index()];
        let mut incoming: Vec<Vec<&EdgeMoves<R>>> = vec![Vec::new(); self.code.blocks.len()];
        for edge in &self.edge_moves {
            incoming[edge.target.index()].push(edge);
        }
        let mut leaving: Vec<_> = self
            .code
            .blocks
            .ids()
            .map(|block| Words::full(count(block)))
            .collect();
        let mut entering = leaving.clone();
        let mut changed = true;
        while changed {
            changed = false;
            for layout in &self.liveness.blocks {
                let at = layout.block.index();
                let mut written: Option<Words> = None;
                for edge in &incoming[at] {
                    let from = self.written_along(slots, edge, &leaving[edge.from.index()]);
                    match &mut written {
                        None => written = Some(from),
                        Some(written) => written.meet(&from),
                    }
                }
                let mut written = written.unwrap_or_else(|| Words::empty(count(layout.block)));
                entering[at] = written.clone();
                for write in writes_in(writes, layout) {
                    written.add(write.slot);
                }
                if written != leaving[at] {
                    leaving[at] = written;
                    changed = true;
                }
            }
        }
        entering
    }
}

impl<R: Register> Allocator<'_, R> {
    fn written_along(&self, slots: &Slots, edge: &EdgeMoves<R>, leaving: &Words) -> Words {
        let mut written = leaving.clone();
        let owner = self.code.blocks[edge.from].owner;
        for movement in &edge.moves {
            if let Place::Frame(slot) = movement.destination()
                && let Some(&slot) = slots.by_slot.get(&(owner, slot.number()))
            {
                written.add(slot);
            }
        }
        written
    }
}

fn writes_in<'a>(writes: &'a [Write], layout: &BlockPoints) -> &'a [Write] {
    let start = writes.partition_point(|write| write.at < layout.entry.index());
    let end = writes.partition_point(|write| write.at <= layout.terminator.index());
    &writes[start..end]
}
