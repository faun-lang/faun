//! What the allocator returns: where everything is, and what moves.

use super::edges::EdgeMoves;
use super::liveness::span;
use super::scan::Scanned;
use super::slots::{Frame, Slots};
use super::spills::Stores;
use super::states::Spot;
use super::{BlockId, Input, Liveness, Point, VReg};
use crate::parallel_copy::{Move, Place};
use crate::{FrameOrder, FrameSlot, FunctionId, RegSet, Register};

/// A place in a function's frame that values never needed at once share.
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

/// A value moves at a point, before the instruction reads its operands or
/// writes its result there.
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
pub struct Allocation<R> {
    /// Where each operand is read, indexed as in
    /// [`Code::operands`](super::Code::operands).
    pub operands: Vec<Location<R>>,
    /// Where each operand is just before its instruction, indexed as
    /// `operands`. A terminator's operand is where it is read.
    pub sources: Vec<Location<R>>,
    pub results: Vec<Option<Location<R>>>,
    pub conditions: Vec<Option<Location<R>>>,
    pub(crate) transitions: ByPoint<Transition<R>>,
    pub(crate) edge_moves: Vec<EdgeMoves<R>>,
    /// A value never changes, so its slot contains it from its store on. A
    /// value with no store here is written where it goes into memory, and
    /// only where no path there has written it already.
    pub(crate) stores: ByPoint<Store<R>>,
    /// What each function's slots take.
    pub(crate) frames: Vec<Frame>,
    /// The registers that hold a value at each point.
    occupied: Vec<RegSet>,
}

/// Items in order of the point they are at. A lookup searches only the run
/// of its own point.
#[derive(Debug)]
pub(crate) struct ByPoint<T> {
    items: Vec<T>,
    /// Where each point's run starts, followed by where the last ends.
    starts: Vec<u32>,
}

/// Something that happens at a point.
pub(crate) trait AtPoint {
    fn point(&self) -> Point;
}

impl<R> AtPoint for Transition<R> {
    fn point(&self) -> Point {
        self.at
    }
}

impl<R> AtPoint for Store<R> {
    fn point(&self) -> Point {
        self.at
    }
}

impl<T: AtPoint> ByPoint<T> {
    /// `items` must be in order of point.
    fn new(items: Vec<T>, points: usize) -> Self {
        debug_assert!(items.is_sorted_by_key(|item| item.point().index()));
        let mut starts = vec![0; points + 1];
        for item in &items {
            starts[item.point().index() + 1] += 1;
        }
        for at in 1..starts.len() {
            starts[at] += starts[at - 1];
        }
        Self { items, starts }
    }

    pub(crate) fn all(&self) -> &[T] {
        &self.items
    }

    fn at(&self, point: Point) -> &[T] {
        let at = point.index();
        &self.items[span(self.starts[at], self.starts[at + 1])]
    }
}

/// Puts together what the phases found, with each value in memory in its
/// slot.
pub(super) fn assemble<R: Register>(
    input: Input<'_, R>,
    scanned: &Scanned<R>,
    stores: &Stores<R>,
    slots: &Slots,
    edge_moves: Vec<EdgeMoves<R>>,
    frames: Vec<Frame>,
) -> Allocation<R> {
    let Input { code, liveness, .. } = input;
    // The list of operands has some that nothing reads, which have no place.
    let locate_operands = |spots: &[Option<Spot<R>>]| {
        (code.operands.iter().zip(spots))
            .map(|(&value, &spot)| {
                spot.map_or(Location::Spill(SpillSlot(0)), |spot| {
                    slots.locate(value, spot)
                })
            })
            .collect()
    };
    let locate = |value: Option<VReg>, spot: Option<Spot<R>>| Some(slots.locate(value?, spot?));
    let points = liveness.points();
    Allocation {
        operands: locate_operands(&scanned.operands),
        sources: locate_operands(&scanned.sources),
        results: (code.instructions.iter().zip(&scanned.results))
            .map(|(inst, &spot)| locate(inst.result, spot))
            .collect(),
        conditions: (code.blocks.iter().zip(&scanned.conditions))
            .map(|(block, &spot)| locate(block.terminator.condition(), spot))
            .collect(),
        transitions: ByPoint::new(transitions(scanned, stores, slots), points),
        edge_moves,
        stores: ByPoint::new(located_stores(stores, slots), points),
        frames,
        occupied: scanned.occupied.clone(),
    }
}

fn transitions<R: Register>(
    scanned: &Scanned<R>,
    stores: &Stores<R>,
    slots: &Slots,
) -> Vec<Transition<R>> {
    (scanned.shifts.iter().zip(&stores.redundant))
        .filter(|&(_, &redundant)| !redundant)
        .map(|(shift, _)| Transition {
            value: shift.value,
            at: shift.at,
            from: slots.locate(shift.value, shift.from),
            to: slots.locate(shift.value, shift.to),
        })
        .collect()
}

fn located_stores<R: Register>(stores: &Stores<R>, slots: &Slots) -> Vec<Store<R>> {
    (stores.writes.iter())
        .map(|write| Store {
            at: write.at,
            value: write.value,
            register: write.register,
            slot: slots.of(write.value),
        })
        .collect()
}

impl<R: Register> Allocation<R> {
    /// Returns the values created at `point` that are written to memory there.
    pub fn stores_at(&self, point: Point) -> impl Iterator<Item = (R, SpillSlot)> + '_ {
        (self.stores.at(point).iter()).map(|store| (store.register, store.slot))
    }

    /// The moves on the edge from `from` to `target`, if there is one.
    #[must_use]
    pub fn moves_on(&self, from: BlockId, target: BlockId) -> Option<&[Move<R>]> {
        let first = self.edge_moves.partition_point(|edge| edge.from < from);
        (self.edge_moves[first..].iter())
            .take_while(|edge| edge.from == from)
            .find(|edge| edge.target == target)
            .map(|edge| edge.moves.as_slice())
    }

    /// How many slots `owner` needs in its frame.
    #[must_use]
    pub fn slots(&self, owner: FunctionId) -> u32 {
        (self.frames.get(owner.index())).map_or(0, |frame| frame.slots)
    }

    /// Every transition, in order of point.
    #[must_use]
    pub fn transitions(&self) -> &[Transition<R>] {
        self.transitions.all()
    }

    #[must_use]
    pub fn transitions_at(&self, point: Point) -> &[Transition<R>] {
        self.transitions.at(point)
    }

    /// Where `owner`'s slots go in its frame, and the `saved` registers it
    /// keeps for its caller, each written and read `uses` times in all.
    #[must_use]
    pub fn frame_order(&self, owner: FunctionId, saved: u32, uses: u32) -> FrameOrder {
        let Some(frame) = self.frames.get(owner.index()) else {
            return FrameOrder::new(0, saved, 0);
        };
        let hotter = frame.uses.iter().take_while(|&&slot| slot > uses).count();
        FrameOrder::new(
            frame.slots,
            saved,
            u32::try_from(hotter).unwrap_or(frame.slots),
        )
    }

    #[must_use]
    pub fn occupied(&self, point: Point) -> RegSet {
        self.occupied[point.index()]
    }

    /// Whether some live value is in memory at `point`.
    #[must_use]
    pub fn has_spill_at(&self, liveness: &Liveness, point: Point) -> bool {
        liveness.live(point).len() > self.occupied(point).len()
    }
}
