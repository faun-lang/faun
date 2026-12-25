use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpillSlot(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Location<R> {
    Register(R),
    Spill(SpillSlot),
}

#[must_use]
pub const fn place<R: Register>(location: Location<R>) -> Place<R> {
    match location {
        Location::Register(reg) => Place::Register(reg),
        Location::Spill(SpillSlot(slot)) => Place::Frame(FrameSlot::at(slot)),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transition<R> {
    pub value: VReg,
    pub at: Point,
    pub from: Location<R>,
    pub to: Location<R>,
}

/// A write of a value to its slot, where the value is produced or on entry
/// to a block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Store<R> {
    pub at: Point,
    pub value: VReg,
    pub register: R,
    pub slot: SpillSlot,
}

#[derive(Debug)]
pub struct EdgeMoves<R> {
    pub from: BlockId,
    pub target: BlockId,
    pub moves: Vec<Move<R>>,
}

#[derive(Debug)]
pub struct Allocation<R> {
    /// Where each operand is read, indexed as in [`Code::operands`].
    pub operands: Vec<Location<R>>,
    /// Where each operand is just before its instruction, indexed as in
    /// [`Code::operands`]. A terminator's operand is where it is read.
    pub sources: Vec<Location<R>>,
    pub results: Vec<Option<Location<R>>>,
    pub conditions: Vec<Option<Location<R>>>,
    /// The transitions are ordered by point.
    pub transitions: Vec<Transition<R>>,
    pub edge_moves: Vec<EdgeMoves<R>>,
    pub spill_slots: Vec<u32>,
    /// The stores are ordered by point. A value never changes, so its slot
    /// contains it from then on. Every other value is written where it goes
    /// into memory, and only where no path there has written it already.
    pub stores: Vec<Store<R>>,
    /// How often each function's slots are read and written, most first,
    /// as numbered from slot one.
    pub(super) slot_uses: Vec<Vec<u32>>,
    pub(super) occupancy: Vec<Occupancy>,
    pub(super) index: Index,
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Occupancy {
    pub(super) occupied: RegSet,
    pub(super) spilled: bool,
}

/// A lookup for one value or point searches only its own entries. Each list
/// contains where each point's run starts, followed by where the last ends.
#[derive(Debug, Default)]
pub(super) struct Index {
    pub(super) transitions: Vec<u32>,
    pub(super) stores: Vec<u32>,
}

impl Index {
    pub(super) fn new<R>(allocation: &Allocation<R>, points: usize) -> Self {
        Self {
            transitions: runs(&allocation.transitions, points, |transition| {
                transition.at.index()
            }),
            stores: runs(&allocation.stores, points, |store| store.at.index()),
        }
    }
}

pub(super) fn run_of(starts: &[u32], at: usize) -> std::ops::Range<usize> {
    span(starts[at], starts[at + 1])
}

/// `items` must be ordered by key.
pub(super) fn runs<T>(items: &[T], keys: usize, key: impl Fn(&T) -> usize) -> Vec<u32> {
    let mut starts = vec![0; keys + 1];
    for item in items {
        starts[key(item) + 1] += 1;
    }
    for at in 1..starts.len() {
        starts[at] += starts[at - 1];
    }
    starts
}

impl<R: Register> Allocation<R> {
    /// Returns the values created at `point` that are written to memory there.
    pub fn stores_at(&self, point: Point) -> impl Iterator<Item = (R, SpillSlot)> + '_ {
        let at = point.index();
        self.stores[run_of(&self.index.stores, at)]
            .iter()
            .map(|store| (store.register, store.slot))
    }

    /// Where `owner`'s slots go in its frame, and the `saved` registers it
    /// keeps for its caller, each written and read `uses` times in all.
    #[must_use]
    pub fn frame_order(&self, owner: FunctionId, saved: u32, uses: u32) -> FrameOrder {
        let slots = self.spill_slots.get(owner.index()).copied().unwrap_or(0);
        let ordered = self
            .slot_uses
            .get(owner.index())
            .map_or(&[][..], Vec::as_slice);
        let hotter = (0..slots.saturating_sub(1))
            .zip(ordered)
            .take_while(|&(_, &slot)| slot > uses)
            .count();
        FrameOrder::new(slots, saved, u32::try_from(hotter).unwrap_or(slots))
    }

    #[must_use]
    pub fn transitions_at(&self, point: Point) -> &[Transition<R>] {
        let at = point.index();
        &self.transitions[run_of(&self.index.transitions, at)]
    }

    #[must_use]
    pub fn occupied(&self, point: Point) -> RegSet {
        self.occupancy[point.index()].occupied
    }

    #[must_use]
    pub fn has_spill_at(&self, point: Point) -> bool {
        self.occupancy[point.index()].spilled
    }

    pub(super) fn verify(&self, code: &Code<R>, liveness: &Liveness) -> Result<(), String> {
        if [self.operands.len(), self.sources.len()] != [code.operands.len(); 2]
            || self.results.len() != code.instructions.len()
            || self.conditions.len() != code.blocks.len()
            || self.occupancy.len() != liveness.points()
        {
            return Err("allocation omitted a placement".to_owned());
        }
        // Any slot referred to was referred to at a point, and each frame is
        // sized by the slots its points refer to.
        for &Store {
            at: point,
            slot: SpillSlot(slot),
            ..
        } in &self.stores
        {
            let owner = owner_at(code, liveness, point)
                .ok_or_else(|| "spill store has no owning function".to_owned())?;
            if self
                .spill_slots
                .get(owner.index())
                .is_none_or(|&slots| slot >= slots)
            {
                return Err("allocation stores past its spill frame".to_owned());
            }
        }
        if !self
            .transitions
            .is_sorted_by_key(|transition| transition.at.0)
        {
            return Err("allocation transitions are out of point order".to_owned());
        }
        for transition in &self.transitions {
            if transition.from == transition.to
                || transition.at.index() >= liveness.points()
                || transition.value.index() >= code.values
            {
                return Err("allocation contains an invalid split transition".to_owned());
            }
        }
        Ok(())
    }
}
