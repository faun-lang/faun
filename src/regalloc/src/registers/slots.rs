//! Gives the values that go to memory their slots.
//!
//! [`share`] gives values that are never live at once the same slot: where
//! neither is live at a point where the other is defined. Within a block a
//! value is live from its definition, or the block's start, to its last
//! read. A block parameter takes the slot of an argument passed to it where
//! it can, so the edge moves nothing. Edges are planned after this, so their
//! moves see the shared slots.
//!
//! Once every move is known, [`put_busiest_first`] numbers the slots again
//! from the one read and written most, because a slot's number decides how
//! long its offset is.

use std::cmp::Reverse;

use barb::index::{BitSet, index};

use super::code::Edge;
use super::edges::EdgeMoves;
use super::scan::Scanned;
use super::spills::Stores;
use super::states::Spot;
use super::{BlockId, Input, InstId, Location, SpillSlot, VReg, place};
use crate::parallel_copy::{Distinct, Move, Place, PlanError};
use crate::{FrameSlot, Register};

/// The slot of each value that is ever in memory, numbered within its
/// function. Slot zero is kept for breaking cycles of copies.
pub(super) struct Slots {
    of: Vec<Option<SpillSlot>>,
    /// How many slots each function has beside slot zero.
    counts: Vec<usize>,
}

impl Slots {
    /// # Panics
    ///
    /// Panics if `value` is never in memory.
    pub(super) fn of(&self, value: VReg) -> SpillSlot {
        self.of[value.index()].expect("a value in memory has a slot")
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

// A value that goes to memory, by its place among those of its function.
index!(Spilled);

// A slot of a function that is not slot zero, which comes before the first.
index!(Shared);

impl Shared {
    const fn slot(self) -> SpillSlot {
        SpillSlot(self.0 + 1)
    }
}

/// `spilled` lists the values of each function that are ever in memory.
pub(super) fn share<R: Register>(input: Input<'_, R>, spilled: &[Vec<VReg>]) -> Slots {
    let mut numbers = vec![None; input.code.values];
    for values in spilled {
        for (at, value) in values.iter().enumerate() {
            numbers[value.index()] = Some(Spilled::at(at));
        }
    }
    let mut slots = Slots {
        of: vec![None; input.code.values],
        counts: Vec::with_capacity(spilled.len()),
    };
    for (values, blocks) in spilled.iter().zip(&input.flow.functions) {
        let sharing = Sharing {
            input,
            numbers: &numbers,
            count: values.len(),
            blocks,
        };
        let shared = sharing.shared();
        for (value, shared) in values.iter().zip(&shared) {
            slots.of[value.index()] = Some(shared.slot());
        }
        let count = shared.iter().map(|shared| shared.index() + 1).max();
        slots.counts.push(count.unwrap_or(0));
    }
    slots
}

/// One function, whose spilled values are to share slots.
struct Sharing<'a, R: 'static> {
    input: Input<'a, R>,
    numbers: &'a [Option<Spilled>],
    count: usize,
    blocks: &'a [BlockId],
}

impl<R: Register> Sharing<'_, R> {
    /// The slot of each value, the first that is free of those related to it
    /// or else of all.
    fn shared(&self) -> Vec<Shared> {
        if self.count <= 1 {
            return (0..self.count).map(Shared::at).collect();
        }
        let conflicts = self.conflicts();
        let related = self.related();
        let mut shared: Vec<Shared> = Vec::with_capacity(self.count);
        for (conflicts, related) in conflicts.iter().zip(&related) {
            let mut taken = BitSet::new(self.count);
            for other in conflicts.iter() {
                if let Some(&slot) = shared.get(other.index()) {
                    taken.insert(slot);
                }
            }
            let chosen = (related
                .iter()
                .filter_map(|other| shared.get(other.index()).copied()))
            .chain((0..self.count).map(Shared::at))
            .find(|&slot| !taken.contains(slot))
            .expect("fewer slots are taken than there are values");
            shared.push(chosen);
        }
        shared
    }

    fn number(&self, value: VReg) -> Option<Spilled> {
        self.numbers[value.index()]
    }

    /// The values each value is live at once with.
    fn conflicts(&self) -> Vec<BitSet<Spilled>> {
        let Input { code, liveness, .. } = self.input;
        let mut conflicts = vec![BitSet::new(self.count); self.count];
        for &block in self.blocks {
            let layout = &liveness.blocks[block.index()];
            let mut entering = BitSet::new(self.count);
            for value in liveness.live(layout.entry).iter() {
                if let Some(value) = self.number(value) {
                    entering.insert(value);
                }
            }
            for value in entering.iter() {
                conflicts[value.index()].union_with(&entering);
            }
            for points in &layout.instructions {
                let result = code.instructions[points.instruction].result;
                let Some(result) = result.and_then(|value| self.number(value)) else {
                    continue;
                };
                for other in liveness.live(points.late).iter() {
                    if let Some(other) = self.number(other) {
                        conflicts[result.index()].insert(other);
                        conflicts[other.index()].insert(result);
                    }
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
                    if let (Some(arg), Some(param)) = (self.number(arg), self.number(param)) {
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

/// Numbers the slots again from the one used most, and returns what each
/// function's frame needs.
pub(super) fn put_busiest_first<R: Register>(
    input: Input<'_, R>,
    scanned: &Scanned<R>,
    stores: &Stores<R>,
    slots: &mut Slots,
    edges: &mut [EdgeMoves<R>],
) -> Result<Vec<Frame>, PlanError<R>> {
    let orders: Vec<_> = count_uses(input, scanned, stores, slots, edges)?
        .into_iter()
        .map(Uses::busiest_first)
        .collect();
    for (values, order) in scanned.spilled.iter().zip(&orders) {
        for &value in values {
            slots.of[value.index()] = Some(order.renumber(slots.of(value)));
        }
    }
    for edge in edges {
        let order = &orders[input.code.blocks[edge.from].owner.index()];
        for movement in &mut edge.moves {
            *movement = movement.with_frame_slots(|slot| {
                let SpillSlot(slot) = order.renumber(SpillSlot(slot.number()));
                FrameSlot::at(slot)
            });
        }
    }
    Ok(orders.into_iter().map(|order| order.frame).collect())
}

/// The slots of one function from the one used most.
struct Order {
    /// Each slot's new number.
    numbers: Vec<Shared>,
    frame: Frame,
}

impl Order {
    fn renumber(&self, SpillSlot(slot): SpillSlot) -> SpillSlot {
        (slot.checked_sub(1)).map_or(SpillSlot(0), |at| self.numbers[Shared(at).index()].slot())
    }
}

/// How many moves and stores read or write each slot of a function.
struct Uses {
    zero: u32,
    shared: Vec<u32>,
}

impl Uses {
    /// A slot that nothing reads or writes, because its stores proved
    /// needless, is left out of the frame.
    fn busiest_first(self) -> Order {
        let mut order: Vec<_> = (0..self.shared.len()).map(Shared::at).collect();
        order.sort_by_key(|slot| Reverse(self.shared[slot.index()]));
        let mut numbers = vec![Shared::at(0); order.len()];
        for (at, slot) in order.iter().enumerate() {
            numbers[slot.index()] = Shared::at(at);
        }
        let uses: Vec<_> = (order.iter().map(|slot| self.shared[slot.index()]))
            .take_while(|&uses| uses > 0)
            .collect();
        let slots = match u32::try_from(uses.len()).expect("no more slots than values") {
            0 => u32::from(self.zero > 0),
            shared => shared + 1,
        };
        Order {
            numbers,
            frame: Frame { slots, uses },
        }
    }

    fn count<R: Copy>(&mut self, place: Place<R>) {
        if let Place::Frame(slot) = place {
            match slot.number().checked_sub(1) {
                Some(at) => self.shared[Shared(at).index()] += 1,
                None => self.zero += 1,
            }
        }
    }

    fn count_moves<R: Copy>(&mut self, moves: &[Move<R>]) {
        for movement in moves {
            self.count(movement.source);
            self.count(movement.destination);
        }
    }

    /// Counts the moves that make `copies`, no two of which are alike, at
    /// once. Where the target has a register to break a cycle with, they are
    /// the copies themselves.
    fn count_copies<R: Register>(
        &mut self,
        input: Input<'_, R>,
        copies: &[Move<R>],
    ) -> Result<(), PlanError<R>> {
        if input.code.copy_scratch.is_some() {
            self.count_moves(copies);
        } else {
            self.count_moves(input.code.plan(copies)?.moves());
        }
        Ok(())
    }
}

/// Counts the uses of each function's slots.
fn count_uses<R: Register>(
    input: Input<'_, R>,
    scanned: &Scanned<R>,
    stores: &Stores<R>,
    slots: &Slots,
    edges: &[EdgeMoves<R>],
) -> Result<Vec<Uses>, PlanError<R>> {
    let Input { code, liveness, .. } = input;
    let owner_at = |point| code.blocks[liveness.block_at(point)].owner.index();
    let mut uses: Vec<_> = (slots.counts.iter())
        .map(|&count| Uses {
            zero: 0,
            shared: vec![0; count],
        })
        .collect();
    for block in &code.blocks {
        for &id in &code.order[block.instructions.range()] {
            let copies = operand_copies(input, scanned, slots, id);
            uses[block.owner.index()].count_copies(input, &copies)?;
        }
    }
    let mut together = Vec::new();
    let kept = (scanned.shifts.iter().zip(&stores.redundant)).filter(|&(_, &redundant)| !redundant);
    let kept: Vec<_> = kept.map(|(shift, _)| shift).collect();
    for shifts in kept.chunk_by(|left, right| left.at == right.at) {
        together.clear();
        together.extend(shifts.iter().map(|shift| {
            let at = |spot| slots.place(shift.value, spot);
            Move::between(at(shift.from), at(shift.to))
        }));
        uses[owner_at(shifts[0].at)].count_copies(input, &together)?;
    }
    for write in &stores.writes {
        let slot: Place<R> = slots.place(write.value, Spot::Memory);
        uses[owner_at(write.at)].count(slot);
    }
    for edge in edges {
        uses[code.blocks[edge.from].owner.index()].count_moves(&edge.moves);
    }
    Ok(uses)
}

/// The copies that bring the operands of an instruction from where they are
/// before it to where it reads them.
fn operand_copies<R: Register>(
    input: Input<'_, R>,
    scanned: &Scanned<R>,
    slots: &Slots,
    id: InstId,
) -> Vec<Move<R>> {
    let operands = input.code.instructions[id].operands.range();
    let mut copies = Vec::new();
    let mut distinct = Distinct::default();
    for at in operands {
        if let (Some(source), Some(read)) = (scanned.sources[at], scanned.operands[at])
            && source != read
        {
            let value = input.code.operands[at];
            let copy = Move::between(slots.place(value, source), slots.place(value, read));
            if distinct.new_copy(&copies, copy) {
                copies.push(copy);
            }
        }
    }
    copies
}
