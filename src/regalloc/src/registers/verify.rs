//! Checks an allocation against the code, in debug builds.
//!
//! At each point no two values may share a register, each instruction must
//! find its operands and leave its result where it accepts them, and nothing
//! may stay in a register that is overwritten.
//!
//! [`spills`](super::spills) leaves out each store another one makes
//! redundant, and [`slots`](super::slots) gives values never live at once
//! one slot. Nothing in an allocation says that a slot contains its value.
//! [`Contents`] follows what each slot contains through the stores, the
//! moves into slots at each point and on each edge and the parameters that
//! share their argument's slot. It is wrong for a value to be in its slot at
//! a point that some path reaches with something else there.

use super::code::Edge;
use super::edges::EdgeMoves;
use super::scan::Scanned;
use super::slots::Slots;
use super::states::{PointState, Spot, States};
use super::{
    Allocation, BlockId, BlockPoints, Constraint, Input, Inst, InstPoints, Location, OperandSpec,
    Point, SpillSlot, Store, Terminator, Transition, VReg,
};
use crate::parallel_copy::Place;
use crate::{RegSet, Register};

pub(super) fn verify<R: Register>(
    input: Input<'_, R>,
    scanned: &Scanned<R>,
    slots: &Slots,
    allocation: &Allocation<R>,
) -> Result<(), String> {
    let states = &scanned.states;
    verify_occupied(input, states, allocation)?;
    for block in &input.liveness.blocks {
        verify_entry(input, states, block)?;
        for points in &block.instructions {
            verify_instruction(input, scanned, allocation, points)?;
        }
        verify_terminator(input, states, block)?;
    }
    Contents::new(input, states, slots, allocation).verify()
}

fn state<'a, R: Register>(
    input: Input<'a, R>,
    states: &'a States<R>,
    point: Point,
) -> Result<PointState<'a, R>, String> {
    (states.at(input.liveness, point))
        .ok_or_else(|| format!("allocation has no state at p{}", point.index()))
}

/// Checks that no register holds two values, and that the allocation says
/// which ones hold any.
fn verify_occupied<R: Register>(
    input: Input<'_, R>,
    states: &States<R>,
    allocation: &Allocation<R>,
) -> Result<(), String> {
    for at in 0..input.liveness.points() {
        let mut assigned = RegSet::EMPTY;
        let point = Point::at(at)?;
        for (_, spot) in state(input, states, point)?.values() {
            if let Spot::Register(reg) = spot {
                if assigned.contains(reg) {
                    return Err(format!("allocation assigns {reg:?} twice at p{at}"));
                }
                assigned.insert(reg);
            }
        }
        if assigned != allocation.occupied(point) {
            return Err(format!("allocation omits an occupied register at p{at}"));
        }
    }
    Ok(())
}

/// The register `value` is in, one of `allowed`.
fn register_in<R: Register>(
    state: PointState<'_, R>,
    value: VReg,
    allowed: RegSet,
) -> Result<R, String> {
    match state.spot(value) {
        Some(Spot::Register(reg)) if allowed.contains(reg) => Ok(reg),
        spot => Err(format!(
            "v{} is at {spot:?}, outside {allowed:?}",
            value.index()
        )),
    }
}

/// The registers a specification accepts, ties aside.
fn accepted<R: Register>(spec: &OperandSpec<R>) -> RegSet {
    match spec.constraint {
        Constraint::Fixed(reg) => spec.allowed.intersection(RegSet::just(reg)),
        Constraint::Any | Constraint::Tied | Constraint::Commutes => spec.allowed,
    }
}

/// A parameter may start in memory, unless it must be in one register.
fn verify_entry<R: Register>(
    input: Input<'_, R>,
    states: &States<R>,
    block: &BlockPoints,
) -> Result<(), String> {
    let code = input.code;
    let entering = state(input, states, block.entry)?;
    for (&param, spec) in (code.params(block.block).iter()).zip(code.param_specs(block.block)) {
        let is_fixed = matches!(spec.constraint, Constraint::Fixed(_));
        if is_fixed || entering.spot(param) != Some(Spot::Memory) {
            register_in(entering, param, accepted(spec))?;
        }
    }
    Ok(())
}

fn verify_instruction<R: Register>(
    input: Input<'_, R>,
    scanned: &Scanned<R>,
    allocation: &Allocation<R>,
    points: &InstPoints,
) -> Result<(), String> {
    let code = input.code;
    let inst = &code.instructions[points.instruction];
    let read = verify_operands(input, allocation, inst)?;
    let held = (read.registers).union(allocation.occupied(points.early));
    if inst.scratch.intersects(held) {
        return Err(format!(
            "a scratch register holds a value at p{}",
            points.early.index()
        ));
    }
    let after = state(input, &scanned.states, points.late)?;
    if let (Some(result), Some(spec)) = (inst.result, code.result_spec(inst)) {
        let reg = register_in(after, result, accepted(spec))?;
        if read.tied.is_some() && ![read.tied, read.commuted].contains(&Some(reg)) {
            return Err("a tied operand and the result are in different registers".to_owned());
        }
        if allocation.results[points.instruction.index()] != Some(Location::Register(reg)) {
            return Err("an instruction's result is elsewhere than after it".to_owned());
        }
    }
    let overwritten = scanned.clobbers[points.instruction].union(inst.scratch);
    let survives = |&(value, spot): &(VReg, Spot<R>)| {
        Some(value) != inst.result
            && matches!(spot, Spot::Register(reg) if overwritten.contains(reg))
    };
    match after.values().find(survives) {
        Some((value, _)) => Err(format!(
            "value v{} survives a clobber in a register",
            value.index()
        )),
        None => Ok(()),
    }
}

/// The registers an instruction reads.
struct Read<R> {
    registers: RegSet,
    tied: Option<R>,
    /// That of the operand that may be tied in place of the first.
    commuted: Option<R>,
}

fn verify_operands<R: Register>(
    input: Input<'_, R>,
    allocation: &Allocation<R>,
    inst: &Inst,
) -> Result<Read<R>, String> {
    let mut read = Read {
        registers: RegSet::EMPTY,
        tied: None,
        commuted: None,
    };
    let locations = &allocation.operands[inst.operands.range()];
    for (&location, spec) in locations.iter().zip(input.code.read_specs(inst)) {
        let Location::Register(reg) = location else {
            return Err("an operand is read from memory".to_owned());
        };
        if !accepted(spec).contains(reg) {
            return Err(format!("{reg:?} violates {spec:?}"));
        }
        read.registers.insert(reg);
        match spec.constraint {
            Constraint::Tied => {
                if read.tied.is_some_and(|tied| tied != reg) {
                    return Err("tied operands are in different registers".to_owned());
                }
                read.tied = Some(reg);
            }
            Constraint::Commutes => read.commuted = Some(reg),
            Constraint::Any | Constraint::Fixed(_) => {}
        }
    }
    Ok(read)
}

fn verify_terminator<R: Register>(
    input: Input<'_, R>,
    states: &States<R>,
    block: &BlockPoints,
) -> Result<(), String> {
    let leaving = state(input, states, block.terminator)?;
    match input.code.blocks[block.block].terminator {
        Terminator::Branch {
            condition, allowed, ..
        } => {
            register_in(leaving, condition, allowed)?;
        }
        Terminator::Return {
            values, registers, ..
        } => {
            for (&value, &reg) in input.code.args(values).iter().zip(registers) {
                register_in(leaving, value, RegSet::just(reg))?;
            }
        }
        Terminator::Jump { .. } | Terminator::Halt => {}
    }
    Ok(())
}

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
    from: BlockId,
    edge: Edge,
    moves: &'a EdgeMoves<R>,
}

/// Follows what each slot contains.
struct Contents<'a, R: 'static> {
    input: Input<'a, R>,
    states: &'a States<R>,
    slots: &'a Slots,
    allocation: &'a Allocation<R>,
    /// The writes at points, in order.
    writes: Vec<Write>,
    incoming: Vec<Vec<Incoming<'a, R>>>,
}

impl<'a, R: Register> Contents<'a, R> {
    fn new(
        input: Input<'a, R>,
        states: &'a States<R>,
        slots: &'a Slots,
        allocation: &'a Allocation<R>,
    ) -> Self {
        let mut incoming: Vec<_> = input.code.blocks.iter().map(|_| Vec::new()).collect();
        let mut planned = allocation.edge_moves.iter();
        for (from, block) in input.code.blocks.iter_enumerated() {
            for edge in block.terminator.edges() {
                let moves = planned.next().expect("moves for every edge");
                incoming[edge.target.index()].push(Incoming { from, edge, moves });
            }
        }
        Self {
            input,
            states,
            slots,
            allocation,
            writes: slot_writes(allocation),
            incoming,
        }
    }

    fn verify(&self) -> Result<(), String> {
        let entering = self.entering()?;
        for (block, mut contents) in self.input.liveness.blocks.iter().zip(entering) {
            let mut writes = self.writes_in(block).iter().peekable();
            for at in block.entry.index()..=block.terminator.index() {
                while let Some(write) = writes.next_if(|write| write.at == at) {
                    *slot_in(&mut contents, write.slot)? = Content::Value(write.value);
                }
                for (value, spot) in state(self.input, self.states, Point::at(at)?)?.values() {
                    if spot == Spot::Memory
                        && *slot_in(&mut contents, index(self.slots.of(value)))?
                            != Content::Value(value)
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

    fn writes_in(&self, block: &BlockPoints) -> &[Write] {
        let writes = &self.writes;
        let start = writes.partition_point(|write| write.at < block.entry.index());
        let end = writes.partition_point(|write| write.at <= block.terminator.index());
        &writes[start..end]
    }

    /// What each slot contains on entry to each block. Paths not yet
    /// followed are left out of the meet, so a loop's head contains what
    /// both its entry and the path around the loop leave.
    fn entering(&self) -> Result<Vec<Vec<Content>>, String> {
        let slots = |block: BlockId| {
            let owner = self.input.code.blocks[block].owner;
            usize::try_from(self.allocation.frames[owner.index()].slots).expect("u32 fits usize")
        };
        let blocks = &self.input.liveness.blocks;
        let mut leaving: Vec<_> = (blocks.iter())
            .map(|block| vec![Content::Unreached; slots(block.block)])
            .collect();
        let mut entering = leaving.clone();
        let mut changed = true;
        while changed {
            changed = false;
            for block in blocks {
                let at = block.block.index();
                let mut contents = if self.incoming[at].is_empty() {
                    vec![Content::Unknown; slots(block.block)]
                } else {
                    vec![Content::Unreached; slots(block.block)]
                };
                for incoming in &self.incoming[at] {
                    let along = self.along(incoming, &leaving[incoming.from.index()])?;
                    for (content, along) in contents.iter_mut().zip(along) {
                        *content = content.meet(along);
                    }
                }
                entering[at].clone_from(&contents);
                for write in self.writes_in(block) {
                    *slot_in(&mut contents, write.slot)? = Content::Value(write.value);
                }
                if contents != leaving[at] {
                    leaving[at] = contents;
                    changed = true;
                }
            }
        }
        Ok(entering)
    }

    /// What the slots contain at the end of an edge. A parameter in its
    /// argument's slot takes it over with no move, and each move into a slot
    /// writes what the target expects there.
    fn along(
        &self,
        incoming: &Incoming<'_, R>,
        leaving: &[Content],
    ) -> Result<Vec<Content>, String> {
        let Input { code, liveness, .. } = self.input;
        let &Incoming {
            from,
            edge: Edge { target, args },
            moves,
        } = incoming;
        let mut contents = leaving.to_vec();
        let left = self.states.leaving(liveness, from);
        let expected = self.states.entering(liveness, target);
        for (&arg, &param) in code.args(args).iter().zip(code.params(target)) {
            if left.spot(arg) == Some(Spot::Memory)
                && expected.spot(param) == Some(Spot::Memory)
                && self.slots.of(arg) == self.slots.of(param)
            {
                let content = slot_in(&mut contents, index(self.slots.of(arg)))?;
                if *content == Content::Value(arg) {
                    *content = Content::Value(param);
                }
            }
        }
        for movement in &moves.moves {
            if let Place::Frame(slot) = movement.destination {
                let written = SpillSlot(slot.number());
                let found = (expected.values())
                    .find(|&(value, spot)| spot == Spot::Memory && self.slots.of(value) == written);
                *slot_in(&mut contents, index(written))? =
                    found.map_or(Content::Unknown, |(value, _)| Content::Value(value));
            }
        }
        Ok(contents)
    }
}

fn slot_writes<R: Register>(allocation: &Allocation<R>) -> Vec<Write> {
    let stored = allocation
        .stores
        .all()
        .iter()
        .map(|store: &Store<R>| Write {
            at: store.at.index(),
            slot: index(store.slot),
            value: store.value,
        });
    let moved = (allocation.transitions.all().iter()).filter_map(|transition: &Transition<R>| {
        match transition.to {
            Location::Spill(slot) => Some(Write {
                at: transition.at.index(),
                slot: index(slot),
                value: transition.value,
            }),
            Location::Register(_) => None,
        }
    });
    let mut writes: Vec<_> = stored.chain(moved).collect();
    writes.sort_unstable();
    writes
}

fn slot_in(contents: &mut [Content], slot: usize) -> Result<&mut Content, String> {
    (contents.get_mut(slot)).ok_or_else(|| "a slot is past its function's frame".to_owned())
}

fn index(SpillSlot(slot): SpillSlot) -> usize {
    usize::try_from(slot).expect("u32 fits usize")
}
