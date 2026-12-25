//! The allocator's result: where each value is, and the moves between
//! instructions.

use super::edges::EdgeMoves;
use super::liveness::span;
use super::scan::Scanned;
use super::slots::{Frame, Slots};
use super::spills::Stores;
use super::states::Spot;
use super::{BlockId, Input, Liveness, Point, VReg};
use crate::parallel_copy::{Move, Place};
use crate::{FrameOrder, FrameSlot, FunctionId, RegSet, Register};

/// A numbered stack slot in a function's frame. Values that are never live
/// together can share one.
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

/// A move of a value at a point.
///
/// Moves at an instruction's early point come before the instruction. At its
/// late point, moves from a register come before the instruction, because it
/// may overwrite that register, and moves from memory come after it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transition<R> {
    pub value: VReg,
    pub at: Point,
    pub from: Location<R>,
    pub to: Location<R>,
}

/// A store of a value to its slot, right after the value is defined or at the
/// start of a block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Store<R> {
    pub at: Point,
    pub value: VReg,
    pub register: R,
    pub slot: SpillSlot,
}

#[derive(Debug)]
pub struct Allocation<R> {
    /// The place that each operand is read from, indexed like
    /// [`Code::operands`](super::Code::operands).
    pub operands: Vec<Location<R>>,
    /// The place of each operand just before its instruction, indexed like
    /// `operands`. If it differs from the place in `operands`, the value is
    /// copied there first. The two are the same for a terminator's operands.
    pub sources: Vec<Location<R>>,
    pub results: Vec<Option<Location<R>>>,
    pub conditions: Vec<Option<Location<R>>>,
    pub(crate) transitions: ByPoint<Transition<R>>,
    pub(crate) edge_moves: Vec<EdgeMoves<R>>,
    /// Stores that are made ahead of a spill. A transition to memory stores
    /// its value itself, and is left out if an earlier store already did.
    pub(crate) stores: ByPoint<Store<R>>,
    /// The size of each function's spill area and how often its slots are
    /// used.
    pub(crate) frames: Vec<Frame>,
    /// The registers that contain a live value at each point.
    occupied: Vec<RegSet>,
}

/// Items sorted by point, with an index that finds the ones at a given point.
#[derive(Debug)]
pub(crate) struct ByPoint<T> {
    items: Vec<T>,
    /// The index of each point's first item, followed by the number of items.
    starts: Vec<u32>,
}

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
    /// `items` must be sorted by point.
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

/// Combines the results of the phases, replacing memory with slots.
pub(super) fn assemble<R: Register>(
    input: Input<'_, R>,
    scanned: &Scanned<R>,
    stores: &Stores<R>,
    slots: &Slots,
    edge_moves: Vec<EdgeMoves<R>>,
    frames: Vec<Frame>,
) -> Allocation<R> {
    let Input { code, liveness, .. } = input;
    // Selection leaves unused entries in the list of operands. They have no
    // place, so any will do.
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
        transitions: ByPoint::new(transitions(stores, slots), points),
        edge_moves,
        stores: ByPoint::new(located_stores(stores, slots), points),
        frames,
        occupied: scanned.occupied.clone(),
    }
}

fn transitions<R: Register>(stores: &Stores<R>, slots: &Slots) -> Vec<Transition<R>> {
    (stores.shifts.iter())
        .map(|shift| Transition {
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
    /// The stores to make at `point`, each as the register to store and its
    /// slot.
    pub fn stores_at(&self, point: Point) -> impl Iterator<Item = (R, SpillSlot)> + '_ {
        (self.stores.at(point).iter()).map(|store| (store.register, store.slot))
    }

    /// The moves on the edge from `from` to `target`, in order. Returns
    /// `None` if there is no such edge.
    #[must_use]
    pub fn moves_on(&self, from: BlockId, target: BlockId) -> Option<&[Move<R>]> {
        let first = self.edge_moves.partition_point(|edge| edge.from < from);
        (self.edge_moves[first..].iter())
            .take_while(|edge| edge.from == from)
            .find(|edge| edge.target == target)
            .map(|edge| edge.moves.as_slice())
    }

    /// The number of slots in the frame of `owner`, including slot zero.
    #[must_use]
    pub fn slots(&self, owner: FunctionId) -> u32 {
        (self.frames.get(owner.index())).map_or(0, |frame| frame.slots)
    }

    /// All transitions, sorted by point.
    #[must_use]
    pub fn transitions(&self) -> &[Transition<R>] {
        self.transitions.all()
    }

    #[must_use]
    pub fn transitions_at(&self, point: Point) -> &[Transition<R>] {
        self.transitions.at(point)
    }

    /// The layout of the frame of `owner`, with room for `saved` callee-saved
    /// registers. Each of these is read and written `uses` times in total,
    /// and slots that are used more often than that come before them.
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
