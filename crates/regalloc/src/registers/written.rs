//! Checks that a value in its slot was the last written there on every path.
//!
//! [`spills`](super::spills) leaves out each store another one makes
//! redundant, and [`slots`](super::slots) gives values never live at once
//! one slot. Nothing else in an allocation says that a slot contains its
//! value. This follows what each slot contains through the stores, the moves
//! into slots at each point and on each edge, the values defined in their
//! slots and the parameters that share their argument's slot, and fails
//! where a value is in its slot at a point that some path reaches with
//! something else there.

use super::{
    Allocator, BlockPoints, CopyMove, Location, Place, PointState, Range, Register, SpillSlot,
    Store, VReg, edges,
};

/// What a slot contains where paths meet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Content {
    Unreached,
    Value(VReg),
    Unknown,
}

impl Content {
    fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unreached, content) | (content, Self::Unreached) => content,
            (left, right) if left == right => left,
            _ => Self::Unknown,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Write {
    at: usize,
    slot: usize,
    value: VReg,
}

struct Incoming<'a, R> {
    from: usize,
    args: Range,
    moves: &'a [CopyMove<R>],
}

impl<R: Register> Allocator<'_, R> {
    pub(super) fn verify_slots_written(&self, stores: &[Store<R>]) -> Result<(), String> {
        let writes = self.slot_writes(stores);
        let entering = self.contents_entering(&writes);
        for layout in &self.liveness.blocks {
            let mut contents = entering[layout.block.index()].clone();
            let mut writes = writes_in(&writes, layout).iter().peekable();
            for at in layout.entry.index()..=layout.terminator.index() {
                while let Some(write) = writes.next_if(|write| write.at == at) {
                    contents[write.slot] = Content::Value(write.value);
                }
                for (value, location) in self.state_at(at)?.values() {
                    if let Location::Spill(SpillSlot(slot)) = location
                        && contents[slot_index(slot)] != Content::Value(value)
                    {
                        return Err(format!(
                            "v{} is in a slot that a path to p{at} did not leave it in",
                            value.index()
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn state_at(&self, at: usize) -> Result<PointState<'_, R>, String> {
        self.states
            .at(self.liveness, at)
            .ok_or_else(|| format!("allocation has no state at p{at}"))
    }

    /// The writes at points, ordered by point.
    fn slot_writes(&self, stores: &[Store<R>]) -> Vec<Write> {
        let mut writes = self.writes_at_definitions(stores);
        for transition in &self.transitions {
            if let Location::Spill(SpillSlot(slot)) = transition.to {
                writes.push(Write {
                    at: transition.at.index(),
                    slot: slot_index(slot),
                    value: transition.value,
                });
            }
        }
        writes.sort_unstable();
        writes
    }

    /// A parameter in its slot was written there on the edges into its block.
    fn writes_at_definitions(&self, stores: &[Store<R>]) -> Vec<Write> {
        let mut writes = Vec::new();
        for layout in &self.liveness.blocks {
            let params = &self.code.block_params[self.code.blocks[layout.block].params.range()];
            let results = (layout.instructions.iter()).filter_map(|points| {
                let result = self.code.instructions[points.instruction].result?;
                Some((points.late, result))
            });
            let defined = params
                .iter()
                .map(|&param| (layout.entry, param))
                .chain(results);
            for (at, value) in defined {
                let Some(slot) = self.value_spills[value.index()] else {
                    continue;
                };
                let is_result = at != layout.entry;
                let first = stores.partition_point(|store| store.at.0 < at.0);
                let is_stored = (stores[first..].iter())
                    .take_while(|store| store.at == at)
                    .any(|store| store.slot == slot);
                if is_stored || (is_result && self.location(at, value) == Ok(Location::Spill(slot)))
                {
                    writes.push(Write {
                        at: at.index(),
                        slot: slot_index(slot.0),
                        value,
                    });
                }
            }
        }
        writes
    }

    /// What each slot contains on entry to each block. Paths not yet
    /// followed are left out of the meet, so a loop's head contains what
    /// both its entry and the path around the loop leave.
    fn contents_entering(&self, writes: &[Write]) -> Vec<Vec<Content>> {
        let slots = |block: usize| {
            let owner = self.code.blocks[super::BlockId::at(block)].owner.index();
            slot_index(self.next_spill[owner])
        };
        let incoming = self.incoming();
        let mut leaving: Vec<_> = (0..self.code.blocks.len())
            .map(|block| vec![Content::Unreached; slots(block)])
            .collect();
        let mut entering = leaving.clone();
        let mut changed = true;
        while changed {
            changed = false;
            for layout in &self.liveness.blocks {
                let at = layout.block.index();
                let mut contents = vec![Content::Unknown; slots(at)];
                for (edge, first) in incoming[at].iter().zip(0..) {
                    let along = self.along(edge, layout, &leaving[edge.from]);
                    for (content, along) in contents.iter_mut().zip(along) {
                        *content = if first == 0 {
                            along
                        } else {
                            content.meet(along)
                        };
                    }
                }
                entering[at].clone_from(&contents);
                for write in writes_in(writes, layout) {
                    contents[write.slot] = Content::Value(write.value);
                }
                if contents != leaving[at] {
                    leaving[at] = contents;
                    changed = true;
                }
            }
        }
        entering
    }

    fn incoming(&self) -> Vec<Vec<Incoming<'_, R>>> {
        let mut incoming: Vec<Vec<Incoming<'_, R>>> =
            (0..self.code.blocks.len()).map(|_| Vec::new()).collect();
        let mut planned = self.edge_moves.iter();
        for layout in &self.liveness.blocks {
            for (target, args) in edges(self.code.blocks[layout.block].terminator) {
                let moves = planned.next().map_or(&[][..], |edge| &edge.moves);
                incoming[target.index()].push(Incoming {
                    from: layout.block.index(),
                    args,
                    moves,
                });
            }
        }
        incoming
    }

    /// A parameter in its argument's slot takes it over with no move, and
    /// each move into a slot writes what the target expects there.
    fn along(
        &self,
        edge: &Incoming<'_, R>,
        target: &BlockPoints,
        leaving: &[Content],
    ) -> Vec<Content> {
        let mut contents = leaving.to_vec();
        let end = self.liveness.blocks[edge.from].terminator;
        let params = self.code.blocks[target.block].params;
        let args = &self.code.operands[edge.args.range()];
        for (&arg, &param) in args.iter().zip(&self.code.block_params[params.range()]) {
            if let Ok(Location::Spill(SpillSlot(slot))) = self.location(target.entry, param)
                && self.location(end, arg) == Ok(Location::Spill(SpillSlot(slot)))
                && contents[slot_index(slot)] == Content::Value(arg)
            {
                contents[slot_index(slot)] = Content::Value(param);
            }
        }
        let expected = self.state(target.entry);
        for movement in edge.moves {
            if let Place::Frame(slot) = movement.destination() {
                let written = Location::Spill(SpillSlot(slot.number()));
                let found = expected
                    .and_then(|state| state.values().find(|&(_, location)| location == written));
                contents[slot_index(slot.number())] =
                    found.map_or(Content::Unknown, |(value, _)| Content::Value(value));
            }
        }
        contents
    }
}

fn slot_index(slot: u32) -> usize {
    usize::try_from(slot).expect("u32 fits usize")
}

fn writes_in<'a>(writes: &'a [Write], layout: &BlockPoints) -> &'a [Write] {
    let start = writes.partition_point(|write| write.at < layout.entry.index());
    let end = writes.partition_point(|write| write.at <= layout.terminator.index());
    &writes[start..end]
}
