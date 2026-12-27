//! Assigns stack slots to spilled values.
//!
//! [`share`] lets values use the same slot if they are never live at once. A
//! block parameter gets the slot of one of its arguments if possible, because
//! the edge then has nothing to move. Slots are assigned before the moves on
//! edges are planned, since those depend on the slots.
//!
//! When all moves are known, [`Shared::put_in_order`] renumbers the slots so
//! that the most used ones come first. Low numbers get small offsets, which
//! take fewer bytes to encode on some targets.

use std::cmp::Reverse;

use barb::index::{BitSet, Range, index};

use super::code::Edge;
use super::edges::EdgeMoves;
use super::liveness::LiveSet;
use super::numbers::Numbers;
use super::scan::Scanned;
use super::spills::Stores;
use super::states::Spot;
use super::{BlockId, Input, VReg};
use crate::parallel_copy::Place;
use crate::{FrameSlot, FunctionId, Register};

/// The slot of each spilled value, numbered within its function. Slot zero is
/// reserved for breaking cycles of moves.
pub(super) struct Slots(Vec<Option<FrameSlot>>);

impl Slots {
    /// The slot of `value`.
    ///
    /// # Panics
    ///
    /// Panics if `value` is never spilled.
    pub(super) fn of(&self, value: VReg) -> FrameSlot {
        self.0[value.index()].expect("a value in memory has a slot")
    }

    pub(super) fn place<R>(&self, value: VReg, spot: Spot<R>) -> Place<R> {
        match spot {
            Spot::Register(reg) => Place::Register(reg),
            Spot::Memory => Place::Frame(self.of(value)),
        }
    }
}

/// Slots with temporary numbers. [`put_in_order`](Self::put_in_order) assigns
/// the final ones.
pub(super) struct Shared {
    pub(super) slots: Slots,
    /// The number of slots in each function, not counting slot zero.
    counts: Vec<usize>,
}

/// The final slots, with the edges and frames that use their numbers.
pub(super) struct Ordered<R> {
    pub(super) slots: Slots,
    pub(super) edges: Vec<EdgeMoves<R>>,
    pub(super) frames: Vec<Frame>,
}

// A number for each spilled value, counted within its function.
index!(Spilled);

// The index of a slot in its function, not counting slot zero.
index!(SlotIndex);

impl SlotIndex {
    const fn slot(self) -> FrameSlot {
        FrameSlot::at(self.0 + 1)
    }

    /// Returns `None` for slot zero.
    fn of(slot: FrameSlot) -> Option<Self> {
        slot.number().checked_sub(1).map(Self)
    }
}

/// Assigns a slot to each value in `spilled`, which lists the values of each
/// function.
pub(super) fn share<R: Register>(input: Input<'_, R>, spilled: &[Vec<VReg>]) -> Shared {
    let numbers = Numbers::new(input.code.values, spilled, |_| true);
    let mut shared = Shared {
        slots: Slots(vec![None; input.code.values]),
        counts: Vec::with_capacity(spilled.len()),
    };
    for (values, blocks) in spilled.iter().zip(&input.flow.functions) {
        let sharing = Sharing {
            input,
            numbers: &numbers,
            count: values.len(),
            blocks,
        };
        let slots = sharing.slots();
        for (value, slot) in values.iter().zip(&slots) {
            shared.slots.0[value.index()] = Some(slot.slot());
        }
        let count = slots.iter().map(|slot| slot.index() + 1).max();
        shared.counts.push(count.unwrap_or(0));
    }
    shared
}

/// Assigns the slots of one function.
struct Sharing<'a, R: 'static> {
    input: Input<'a, R>,
    numbers: &'a Numbers<Spilled>,
    count: usize,
    blocks: &'a [BlockId],
}

/// Earlier spills that need different slots from one value. Short rows
/// list neighbors. A row with many neighbors switches to one bit per
/// earlier spill before the next growth of its list.
#[derive(Clone)]
enum Conflicts {
    Sparse(Vec<Spilled>),
    Dense(BitSet<Spilled>),
}

impl Conflicts {
    fn insert(&mut self, earlier: Spilled, later: Spilled) {
        let row = match self {
            Self::Sparse(row) => row,
            Self::Dense(bits) => {
                bits.insert(earlier);
                return;
            }
        };
        let bytes = later.index().div_ceil(8);
        if row.is_empty() || row.len() < row.capacity() || size_of_val(row.as_slice()) < bytes {
            row.push(earlier);
            return;
        }
        let mut bits = BitSet::new(later.index());
        for &other in row.iter() {
            bits.insert(other);
        }
        bits.insert(earlier);
        *self = Self::Dense(bits);
    }

    fn mark(&self, chosen: &[SlotIndex], taken: &mut [usize], at: usize) {
        let mark = |other: Spilled| taken[chosen[other.index()].index()] = at;
        match self {
            Self::Sparse(row) => row.iter().copied().for_each(mark),
            Self::Dense(bits) => bits.iter().for_each(mark),
        }
    }
}

impl<R: Register> Sharing<'_, R> {
    /// Assigns each value the first slot that no conflicting value uses.
    /// Slots of its arguments or parameters are tried first.
    fn slots(&self) -> Vec<SlotIndex> {
        if self.count <= 1 {
            return (0..self.count).map(SlotIndex::at).collect();
        }
        let conflicts = self.conflicts();
        let related = self.related();
        let mut chosen: Vec<SlotIndex> = Vec::with_capacity(self.count);
        // Stamp slots with the current spill number instead of clearing an
        // entire set for every value. Only earlier spills have slots.
        let mut taken = vec![usize::MAX; self.count];
        for (at, (conflicts, related)) in conflicts.iter().zip(&related).enumerate() {
            conflicts.mark(&chosen, &mut taken, at);
            let slot = (related.iter().map(|other| chosen[other.index()]))
                .chain((0..self.count).map(SlotIndex::at))
                .find(|&slot| taken[slot.index()] != at)
                .expect("fewer slots are taken than there are values");
            chosen.push(slot);
        }
        chosen
    }

    /// The values that are live at the same time as each value. If two values
    /// are live at once, one of them is live where the other is defined, so
    /// only definitions need to be checked.
    /// Keep only edges to earlier spills. A long function may spill many
    /// values without ever having more than a handful live together.
    fn conflicts(&self) -> Vec<Conflicts> {
        let Input { code, liveness, .. } = self.input;
        let mut conflicts = vec![Conflicts::Sparse(Vec::new()); self.count];
        let mut define = |value: VReg, live: LiveSet<'_>| {
            if let Some(value) = self.numbers.of(value) {
                for other in live.iter().filter_map(|other| self.numbers.of(other)) {
                    if value != other {
                        let later = value.max(other);
                        conflicts[later.index()].insert(value.min(other), later);
                    }
                }
            }
        };
        for &block in self.blocks {
            let layout = &liveness.blocks[block.index()];
            for &param in code.params(block) {
                define(param, liveness.live(layout.entry));
            }
            for points in &layout.instructions {
                if let Some(result) = code.instructions[points.instruction].result {
                    define(result, liveness.live(points.late));
                }
            }
        }
        conflicts
    }

    /// Links a parameter and its arguments in order of occurrence. Only
    /// the later one can take the slot already assigned to the earlier one.
    fn related(&self) -> Vec<Vec<Spilled>> {
        let code = self.input.code;
        let mut related = vec![Vec::new(); self.count];
        for &block in self.blocks {
            for Edge { target, args } in code.blocks[block].terminator.edges() {
                for (&arg, &param) in code.args(args).iter().zip(code.params(target)) {
                    if let (Some(arg), Some(param)) = (self.numbers.of(arg), self.numbers.of(param))
                        && arg != param
                    {
                        related[arg.max(param).index()].push(arg.min(param));
                    }
                }
            }
        }
        related
    }
}

/// The slots that a function needs in its frame.
#[derive(Clone, Debug)]
pub(crate) struct Frame {
    /// The number of slots, including slot zero.
    pub(crate) slots: u32,
    /// The number of reads and writes of each slot, from slot one. Sorted
    /// from most to least.
    pub(super) uses: Vec<u32>,
}

impl Shared {
    /// Renumbers the slots from most to least used.
    pub(super) fn put_in_order<R: Register>(
        self,
        input: Input<'_, R>,
        scanned: &Scanned<R>,
        stores: &Stores<R>,
        mut edges: Vec<EdgeMoves<R>>,
    ) -> Ordered<R> {
        let orders: Vec<_> = (self.count_uses(input, scanned, stores, &edges).iter())
            .map(|uses| Order::of(uses))
            .collect();
        let mut slots = self.slots;
        for (values, order) in scanned.spilled.iter().zip(&orders) {
            for &value in values {
                slots.0[value.index()] = Some(order.renumber(slots.of(value)));
            }
        }
        for edge in &mut edges {
            let order = &orders[input.code.blocks[edge.from].owner.index()];
            for movement in &mut edge.moves {
                *movement = movement.with_frame_slots(|slot| order.renumber(slot));
            }
        }
        Ordered {
            slots,
            edges,
            frames: orders.into_iter().map(|order| order.frame).collect(),
        }
    }

    /// Counts the reads and writes of each slot of each function. Slot zero
    /// isn't counted.
    fn count_uses<R: Register>(
        &self,
        input: Input<'_, R>,
        scanned: &Scanned<R>,
        stores: &Stores<R>,
        edges: &[EdgeMoves<R>],
    ) -> Vec<Vec<u32>> {
        let Input { code, liveness, .. } = input;
        let owner_at = |point| code.blocks[liveness.block_at(point)].owner;
        let mut uses: Vec<_> = (self.counts.iter()).map(|&count| vec![0; count]).collect();
        let mut count = |function: FunctionId, slot| {
            if let Some(slot) = SlotIndex::of(slot) {
                uses[function.index()][slot.index()] += 1;
            }
        };
        for block in &code.blocks {
            for &id in &code.order[block.instructions.range()] {
                for value in loaded(input, scanned, code.instructions[id].operands) {
                    count(block.owner, self.slots.of(value));
                }
            }
        }
        for shift in &stores.shifts {
            for spot in [shift.from, shift.to] {
                if spot == Spot::Memory {
                    count(owner_at(shift.at), self.slots.of(shift.value));
                }
            }
        }
        for write in &stores.writes {
            count(owner_at(write.at), self.slots.of(write.value));
        }
        for edge in edges {
            for place in (edge.moves.iter()).flat_map(|copy| [copy.source, copy.destination]) {
                if let Place::Frame(slot) = place {
                    count(code.blocks[edge.from].owner, slot);
                }
            }
        }
        uses
    }
}

/// The values that an instruction loads from memory for its operands. A value
/// that is loaded into two registers is returned twice.
fn loaded<R: Register>(
    input: Input<'_, R>,
    scanned: &Scanned<R>,
    operands: Range,
) -> impl Iterator<Item = VReg> {
    let load = move |at: usize| {
        let is_loaded = scanned.sources[at] == Some(Spot::Memory);
        is_loaded.then_some((input.code.operands[at], scanned.operands[at]))
    };
    (operands.range())
        .filter(move |&at| !(operands.range().start..at).any(|earlier| load(earlier) == load(at)))
        .filter_map(load)
        .map(|(value, _)| value)
}

/// The final order of one function's slots.
struct Order {
    /// The new number of each slot.
    numbers: Vec<SlotIndex>,
    frame: Frame,
}

impl Order {
    /// Slots that are never read or written are left out of the frame. This
    /// happens when a value is spilled and moved back before the next point.
    fn of(uses: &[u32]) -> Self {
        let mut order: Vec<_> = (0..uses.len()).map(SlotIndex::at).collect();
        order.sort_by_key(|slot| Reverse(uses[slot.index()]));
        let mut numbers = vec![SlotIndex::at(0); order.len()];
        for (at, slot) in order.iter().enumerate() {
            numbers[slot.index()] = SlotIndex::at(at);
        }
        let uses: Vec<_> = (order.iter().map(|slot| uses[slot.index()]))
            .take_while(|&uses| uses > 0)
            .collect();
        // A frame with any slots also has slot zero.
        let slots = match u32::try_from(uses.len()).expect("no more slots than values") {
            0 => 0,
            count => count + 1,
        };
        Self {
            numbers,
            frame: Frame { slots, uses },
        }
    }

    fn renumber(&self, slot: FrameSlot) -> FrameSlot {
        SlotIndex::of(slot).map_or(slot, |slot| self.numbers[slot.index()].slot())
    }
}

#[test]
fn sparse_and_dense_conflicts_mark_only_their_neighbors() {
    let chosen: Vec<_> = (0..257).map(SlotIndex::at).collect();
    let mut taken = vec![0; chosen.len()];
    let mut row = Conflicts::Sparse(Vec::new());
    for n in [1, 128] {
        for index in 0..n {
            row.insert(Spilled::at(index * 2), Spilled::at(chosen.len()));
        }
        assert_eq!(matches!(row, Conflicts::Sparse(_)), n == 1);
        row.mark(&chosen, &mut taken, n);
        for (index, &stamp) in taken.iter().enumerate() {
            assert_eq!(stamp == n, index.is_multiple_of(2) && index / 2 < n);
        }
    }
}
