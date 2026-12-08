//! Gives spilled values that are never live at once the same slot.
//!
//! Allocation gives each spilled value a slot of its own. Values share one
//! where neither is live at a point where the other is, which is where it
//! is defined: within a block a value is live from its definition, or the
//! block's start, to its last read. A block parameter takes the slot of an
//! argument passed to it where it can, so the edge moves nothing. Edges are
//! planned after this, so their moves see the shared slots.

use super::spills::Words;
use super::{
    Allocator, BlockPoints, FrameSlot, LiveSpan, Location, Register, SpillSlot, VReg, edges, span,
};

impl<R: Register> Allocator<'_, R> {
    pub(super) fn share_slots(&mut self) {
        // The blocks of one function are consecutive.
        let blocks = &self.liveness.blocks;
        let mut numbers = vec![Vec::new(); self.next_spill.len()];
        let mut first = 0;
        while first < blocks.len() {
            let owner = self.code.blocks[blocks[first].block].owner;
            let end = blocks[first..]
                .iter()
                .position(|layout| self.code.blocks[layout.block].owner != owner)
                .map_or(blocks.len(), |run| first + run);
            numbers[owner.index()] = self.shared(&blocks[first..end]);
            first = end;
        }
        self.renumber(&Renumbering(numbers));
    }

    /// Returns each old slot's new number, slot zero staying where it is.
    fn shared(&self, function: &[BlockPoints]) -> Vec<u32> {
        let owner = self.code.blocks[function[0].block].owner;
        let count = usize::try_from(self.next_spill[owner.index()]).expect("u32 fits usize");
        let conflicts = self.conflicts(function, count);
        let related = self.related(function, count);
        let mut renamed = vec![0; count];
        let mut members: Vec<Words> = Vec::new();
        for slot in 1..count {
            let fits = |shared: usize| !conflicts[slot].meets(&members[shared]);
            let preferred = related[slot]
                .iter()
                .map(|&other| renamed[other])
                .find(|&shared| shared > 0 && fits(index(shared) - 1))
                .map(|shared| index(shared) - 1);
            let fitting = preferred.or_else(|| (0..members.len()).find(|&shared| fits(shared)));
            let shared = fitting.unwrap_or_else(|| {
                members.push(Words::empty(count));
                members.len() - 1
            });
            members[shared].add(slot);
            renamed[slot] = u32::try_from(shared + 1).expect("fewer slots than before");
        }
        renamed
    }

    /// Which slots hold values live at once.
    fn conflicts(&self, function: &[BlockPoints], count: usize) -> Vec<Words> {
        let mut conflicts = vec![Words::empty(count); count];
        let slot_of =
            |value: VReg| self.value_spills[value.index()].map(|SpillSlot(slot)| index(slot));
        for layout in function {
            let mut live = Words::empty(count);
            let slots: Vec<_> = self
                .liveness
                .live(layout.entry)
                .iter()
                .filter_map(slot_of)
                .collect();
            for &slot in &slots {
                live.add(slot);
            }
            for &slot in &slots {
                conflicts[slot].join(&live);
            }
            for points in &layout.instructions {
                let result = self.code.instructions[points.instruction].result;
                let Some(slot) = result.and_then(slot_of) else {
                    continue;
                };
                for other in self.liveness.live(points.late).iter().filter_map(slot_of) {
                    conflicts[slot].add(other);
                    conflicts[other].add(slot);
                }
            }
        }
        conflicts
    }

    /// The slots of the arguments passed to each spilled parameter, and of
    /// the parameters each spilled argument is passed to.
    fn related(&self, function: &[BlockPoints], count: usize) -> Vec<Vec<usize>> {
        let mut related = vec![Vec::new(); count];
        let slot_of =
            |value: VReg| self.value_spills[value.index()].map(|SpillSlot(slot)| index(slot));
        for layout in function {
            for (target, args) in edges(self.code.blocks[layout.block].terminator) {
                let params = &self.code.block_params[self.code.blocks[target].params.range()];
                for (&arg, &param) in self.code.operands[args.range()].iter().zip(params) {
                    if let (Some(arg), Some(param)) = (slot_of(arg), slot_of(param)) {
                        related[arg].push(param);
                        related[param].push(arg);
                    }
                }
            }
        }
        related
    }

    fn renumber(&mut self, numbers: &Renumbering) {
        for layout in &self.liveness.blocks {
            let owner = self.code.blocks[layout.block].owner.index();
            let params = &self.code.block_params[self.code.blocks[layout.block].params.range()];
            let results = (layout.instructions.iter())
                .filter_map(|points| self.code.instructions[points.instruction].result);
            for value in params.iter().copied().chain(results) {
                if let Some(slot) = &mut self.value_spills[value.index()] {
                    *slot = SpillSlot(numbers.slot(owner, slot.0));
                }
            }
            for at in layout.entry.index()..=layout.terminator.index() {
                let LiveSpan { start, end } = self.liveness.at[at];
                for location in &mut self.states.locations[span(start, end)] {
                    *location = numbers.location(owner, *location);
                }
            }
            for points in &layout.instructions {
                let at = points.instruction.index();
                for location in self.operand_locations[at].iter_mut().flatten() {
                    *location = numbers.location(owner, *location);
                }
                for movement in self.operand_moves[at].iter_mut().flatten() {
                    *movement = movement.with_frame_slots(|slot| numbers.frame_slot(owner, slot));
                }
            }
        }
        for transition in &mut self.transitions {
            let owner = self.code.blocks[self.liveness.block_at(transition.at)]
                .owner
                .index();
            transition.from = numbers.location(owner, transition.from);
            transition.to = numbers.location(owner, transition.to);
        }
    }
}

/// Each function's new number for each of its slots.
struct Renumbering(Vec<Vec<u32>>);

impl Renumbering {
    fn slot(&self, owner: usize, slot: u32) -> u32 {
        self.0[owner].get(index(slot)).copied().unwrap_or(slot)
    }

    fn frame_slot(&self, owner: usize, slot: FrameSlot) -> FrameSlot {
        FrameSlot::at(self.slot(owner, slot.number()))
    }

    fn location<R: Register>(&self, owner: usize, location: Location<R>) -> Location<R> {
        match location {
            Location::Spill(SpillSlot(slot)) => Location::Spill(SpillSlot(self.slot(owner, slot))),
            Location::Register(_) => location,
        }
    }
}

fn index(slot: u32) -> usize {
    usize::try_from(slot).expect("u32 fits usize")
}
