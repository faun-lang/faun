//! Gives the values that go to memory their slots.
//!
//! [`share`] gives values that are never live at once the same slot: where
//! neither is live at a point where the other is defined. Within a block a
//! value is live from its definition, or the block's start, to its last
//! read. A block parameter takes the slot of an argument passed to it where
//! it can, so the edge moves nothing. Edges are planned after this, so their
//! moves see the shared slots.
//!
//! Once every move is known, [`Shared::put_in_order`] numbers the slots again
//! from the one read and written most, because a slot's number decides how
//! long its offset is.

use std::cmp::Reverse;

use barb::index::{BitSet, Range, index};

use super::code::Edge;
use super::edges::EdgeMoves;
use super::liveness::LiveSet;
use super::numbers::Numbers;
use super::scan::Scanned;
use super::spills::Stores;
use super::states::Spot;
use super::{BlockId, Input, Location, SpillSlot, VReg, place};
use crate::parallel_copy::Place;
use crate::{FrameSlot, FunctionId, Register};

/// The slot of each value that is ever in memory, numbered within its
/// function. Slot zero is kept for breaking cycles of copies.
pub(super) struct Slots(Vec<Option<SpillSlot>>);

impl Slots {
    /// # Panics
    ///
    /// Panics if `value` is never in memory.
    pub(super) fn of(&self, value: VReg) -> SpillSlot {
        self.0[value.index()].expect("a value in memory has a slot")
    }

    pub(super) fn locate<R>(&self, value: VReg, spot: Spot<R>) -> Location<R> {
        match spot {
            Spot::Register(reg) => Location::Register(reg),
            Spot::Memory => Location::Spill(self.of(value)),
        }
    }

    pub(super) fn place<R: Register>(&self, value: VReg, spot: Spot<R>) -> Place<R> {
        place(self.locate(value, spot))
    }
}

/// Slots in the order they were needed, which are still to be put in order
/// of use.
pub(super) struct Shared {
    pub(super) slots: Slots,
    /// How many each function has beside slot zero.
    counts: Vec<usize>,
}

/// Slots in order of use, and what refers to them.
pub(super) struct Ordered<R> {
    pub(super) slots: Slots,
    pub(super) edges: Vec<EdgeMoves<R>>,
    pub(super) frames: Vec<Frame>,
}

// A value that goes to memory, by its place among those of its function.
index!(Spilled);

// A slot of a function, counted from the one after slot zero.
index!(SlotIndex);

impl SlotIndex {
    const fn slot(self) -> SpillSlot {
        SpillSlot(self.0 + 1)
    }

    /// Returns nothing for slot zero.
    fn of(SpillSlot(slot): SpillSlot) -> Option<Self> {
        slot.checked_sub(1).map(Self)
    }
}

/// `spilled` lists the values of each function that are ever in memory.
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

/// One function, whose spilled values are to share slots.
struct Sharing<'a, R: 'static> {
    input: Input<'a, R>,
    numbers: &'a Numbers<Spilled>,
    count: usize,
    blocks: &'a [BlockId],
}

impl<R: Register> Sharing<'_, R> {
    /// The slot of each value, the first that is free of those related to it
    /// or else of all.
    fn slots(&self) -> Vec<SlotIndex> {
        if self.count <= 1 {
            return (0..self.count).map(SlotIndex::at).collect();
        }
        let conflicts = self.conflicts();
        let related = self.related();
        let mut chosen: Vec<SlotIndex> = Vec::with_capacity(self.count);
        for (conflicts, related) in conflicts.iter().zip(&related) {
            let mut taken = BitSet::new(self.count);
            for other in conflicts.iter() {
                if let Some(&slot) = chosen.get(other.index()) {
                    taken.insert(slot);
                }
            }
            let slot = (related
                .iter()
                .filter_map(|other| chosen.get(other.index()).copied()))
            .chain((0..self.count).map(SlotIndex::at))
            .find(|&slot| !taken.contains(slot))
            .expect("fewer slots are taken than there are values");
            chosen.push(slot);
        }
        chosen
    }

    /// The values each value is live at once with, one bit for each two. Of
    /// two such values, one is live where the other is defined.
    fn conflicts(&self) -> Vec<BitSet<Spilled>> {
        let Input { code, liveness, .. } = self.input;
        let mut conflicts = vec![BitSet::new(self.count); self.count];
        let mut define = |value: VReg, live: LiveSet<'_>| {
            if let Some(value) = self.numbers.of(value) {
                for other in live.iter().filter_map(|other| self.numbers.of(other)) {
                    conflicts[value.index()].insert(other);
                    conflicts[other.index()].insert(value);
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

    /// The arguments passed to each parameter, and the parameters each
    /// argument is passed to.
    fn related(&self) -> Vec<Vec<Spilled>> {
        let code = self.input.code;
        let mut related = vec![Vec::new(); self.count];
        for &block in self.blocks {
            for Edge { target, args } in code.blocks[block].terminator.edges() {
                for (&arg, &param) in code.args(args).iter().zip(code.params(target)) {
                    if let (Some(arg), Some(param)) = (self.numbers.of(arg), self.numbers.of(param))
                    {
                        related[arg.index()].push(param);
                        related[param.index()].push(arg);
                    }
                }
            }
        }
        related
    }
}

/// The slots one function needs in its frame.
#[derive(Clone, Debug)]
pub(crate) struct Frame {
    /// How many there are, counting slot zero.
    pub(crate) slots: u32,
    /// How often each is read and written, from slot one, most first.
    pub(super) uses: Vec<u32>,
}

impl Shared {
    /// Numbers the slots again from the one used most.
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
                *movement = movement.with_frame_slots(|slot| {
                    let SpillSlot(slot) = order.renumber(SpillSlot(slot.number()));
                    FrameSlot::at(slot)
                });
            }
        }
        Ordered {
            slots,
            edges,
            frames: orders.into_iter().map(|order| order.frame).collect(),
        }
    }

    /// How many moves and stores read or write each slot of each function
    /// but slot zero.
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
                    count(code.blocks[edge.from].owner, SpillSlot(slot.number()));
                }
            }
        }
        uses
    }
}

/// The value of each of `operands` that is loaded as it is read, once for
/// each register it is loaded into.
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

/// The slots of one function from the one used most.
struct Order {
    /// Each slot's new number.
    numbers: Vec<SlotIndex>,
    frame: Frame,
}

impl Order {
    /// A slot that nothing reads or writes is left out of the frame. Its
    /// values were back in registers before anything was moved.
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
        // One that has any has slot zero too.
        let slots = match u32::try_from(uses.len()).expect("no more slots than values") {
            0 => 0,
            count => count + 1,
        };
        Self {
            numbers,
            frame: Frame { slots, uses },
        }
    }

    fn renumber(&self, slot: SpillSlot) -> SpillSlot {
        SlotIndex::of(slot).map_or(slot, |slot| self.numbers[slot.index()].slot())
    }
}
