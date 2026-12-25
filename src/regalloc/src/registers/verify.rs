//! Checks an allocation against the code. This only runs in debug builds.
//!
//! First it checks each point on its own: no register contains two values,
//! every operand and result is in a register that its instruction allows, and
//! no value stays in a register that is overwritten.
//!
//! Then [`Replay`] executes all moves, loads and stores along every path, and
//! tracks which value each register and slot contains. This catches a missing
//! store, for example, because the slot doesn't contain the value when it is
//! loaded.

use super::code::Edge;
use super::scan::Scanned;
use super::slots::Slots;
use super::states::{PointState, Spot, States};
use super::{
    Allocation, BlockId, BlockPoints, Constraint, Input, Inst, InstPoints, Location, OperandSpec,
    Point, SpillSlot, Terminator, VReg, place,
};
use crate::parallel_copy::{Move, Place};
use crate::{FrameSlot, RegSet, Register};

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
    let replay = Replay {
        input,
        scanned,
        slots,
        allocation,
    };
    replay.verify()
}

fn state<'a, R: Register>(
    input: Input<'a, R>,
    states: &'a States<R>,
    point: Point,
) -> Result<PointState<'a, R>, String> {
    (states.at(input.liveness, point))
        .ok_or_else(|| format!("allocation has no state at p{}", point.index()))
}

/// Checks that no register contains two values, and that `occupied` matches
/// the state at each point.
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

/// Returns the register that contains `value`, or an error if it isn't one of
/// `allowed`.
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

/// The registers that a specification allows, ignoring ties.
fn accepted<R: Register>(spec: &OperandSpec<R>) -> RegSet {
    match spec.constraint {
        Constraint::Fixed(reg) => spec.allowed.intersection(RegSet::just(reg)),
        Constraint::Any | Constraint::Tied | Constraint::Commutes => spec.allowed,
    }
}

/// Checks where a block's parameters start. A parameter without a fixed
/// register may start in memory.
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

/// The registers that an instruction reads.
struct Read<R> {
    registers: RegSet,
    tied: Option<R>,
    /// The register of the operand that may be tied instead.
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

/// The value in each register and slot. `None` means that it is unknown, or
/// differs between paths.
#[derive(Clone, PartialEq, Eq)]
struct Contents {
    registers: Vec<Option<VReg>>,
    slots: Vec<Option<VReg>>,
}

impl Contents {
    fn at<R: Register>(&mut self, place: Place<R>) -> Result<&mut Option<VReg>, String> {
        match place {
            Place::Register(reg) => Ok(&mut self.registers[usize::from(reg.number())]),
            Place::Frame(slot) => (self.slots)
                .get_mut(usize::try_from(slot.number()).expect("u32 fits usize"))
                .ok_or_else(|| "a slot is past its function's frame".to_owned()),
        }
    }

    fn all(&mut self) -> impl Iterator<Item = &mut Option<VReg>> {
        self.registers.iter_mut().chain(&mut self.slots)
    }

    /// Clears every place whose value differs in `other`. Returns whether
    /// anything changed.
    fn meet(&mut self, other: &Self) -> bool {
        let mut changed = false;
        let other = other.registers.iter().chain(&other.slots);
        for (content, other) in self.all().zip(other) {
            if content.is_some() && content != other {
                *content = None;
                changed = true;
            }
        }
        changed
    }

    /// Performs `copies` in parallel.
    fn copy<R: Register>(&mut self, copies: &[Move<R>]) -> Result<(), String> {
        let read = (copies.iter().map(|copy| self.at(copy.source).copied()))
            .collect::<Result<Vec<_>, _>>()?;
        for (copy, value) in copies.iter().zip(read) {
            *self.at(copy.destination)? = value;
        }
        Ok(())
    }

    /// Writes a new `value` to `place`. In a loop, other places may still
    /// contain the value from the previous iteration. They are cleared,
    /// because that is a different value.
    fn define<R: Register>(&mut self, value: VReg, place: Place<R>) -> Result<(), String> {
        for content in self.all().filter(|content| **content == Some(value)) {
            *content = None;
        }
        *self.at(place)? = Some(value);
        Ok(())
    }

    fn expect<R: Register>(
        &mut self,
        value: VReg,
        place: Place<R>,
        at: Point,
    ) -> Result<(), String> {
        let found = *self.at(place)?;
        if found == Some(value) {
            return Ok(());
        }
        Err(format!(
            "{place:?} contains {found:?} rather than v{} at p{}",
            value.index(),
            at.index()
        ))
    }
}

/// Executes the moves of an allocation and checks the contents of registers
/// and slots.
struct Replay<'a, R: 'static> {
    input: Input<'a, R>,
    scanned: &'a Scanned<R>,
    slots: &'a Slots,
    allocation: &'a Allocation<R>,
}

impl<R: Register> Replay<'_, R> {
    /// Executes blocks until the contents at the start of each one stop
    /// changing. When a second path reaches a block with different contents,
    /// only the places that agree are kept, and the block is checked again.
    fn verify(&self) -> Result<(), String> {
        let Input { code, liveness, .. } = self.input;
        let mut entering: Vec<_> = vec![None; code.blocks.len()];
        let mut pending = Vec::new();
        for function in &code.functions {
            entering[function.entry.index()] = Some(self.arriving(function.entry)?);
            pending.push(function.entry);
        }
        while let Some(from) = pending.pop() {
            let mut leaving = entering[from.index()].clone().expect("a block reached");
            self.block(&liveness.blocks[from.index()], &mut leaving)?;
            let planned = &self.allocation.edge_moves;
            let first = planned.partition_point(|edge| edge.from < from);
            for (edge, planned) in code.blocks[from].terminator.edges().zip(&planned[first..]) {
                let mut along = leaving.clone();
                for &movement in &planned.moves {
                    along.copy(&[movement])?;
                }
                self.pass(edge, &mut along)?;
                let entering = &mut entering[edge.target.index()];
                let changed = if let Some(known) = entering {
                    known.meet(&along)
                } else {
                    *entering = Some(along);
                    true
                };
                if changed && !pending.contains(&edge.target) {
                    pending.push(edge.target);
                }
            }
        }
        Ok(())
    }

    /// The contents at the start of a function, where only its parameters
    /// have places.
    fn arriving(&self, entry: BlockId) -> Result<Contents, String> {
        let Input { code, liveness, .. } = self.input;
        let slots = self.allocation.slots(code.blocks[entry].owner);
        let mut contents = Contents {
            registers: vec![None; 64],
            slots: vec![None; usize::try_from(slots).expect("u32 fits usize")],
        };
        let state = self.scanned.states.entering(liveness, entry);
        for &param in code.params(entry) {
            if let Some(Spot::Register(reg)) = state.spot(param) {
                *contents.at(Place::Register(reg))? = Some(param);
            }
        }
        Ok(contents)
    }

    /// Renames the arguments of an edge to the parameters they are passed to.
    fn pass(&self, edge: Edge, contents: &mut Contents) -> Result<(), String> {
        let Input { code, liveness, .. } = self.input;
        let entering = self.scanned.states.entering(liveness, edge.target);
        let mut passed = Vec::new();
        for (&arg, &param) in code.args(edge.args).iter().zip(code.params(edge.target)) {
            let spot = entering.spot(param).ok_or("a parameter has no place")?;
            let place = self.slots.place(param, spot);
            // If the argument isn't there, the parameter isn't either.
            if *contents.at(place)? == Some(arg) && arg != param {
                passed.push((param, place));
            } else if arg != param {
                *contents.at(place)? = None;
            }
        }
        // Clear the parameters' old values, which may still be somewhere from
        // the previous iteration.
        for &(param, _) in &passed {
            for content in contents.all().filter(|content| **content == Some(param)) {
                *content = None;
            }
        }
        for (param, place) in passed {
            *contents.at(place)? = Some(param);
        }
        Ok(())
    }

    fn block(&self, block: &BlockPoints, contents: &mut Contents) -> Result<(), String> {
        self.store(block.entry, contents)?;
        self.check(contents, block.entry)?;
        for points in &block.instructions {
            self.instruction(points, contents)?;
        }
        contents.copy(&self.moves(block.terminator, |_| true))?;
        self.check(contents, block.terminator)?;
        let condition = self.input.code.blocks[block.block].terminator.condition();
        if let (Some(value), Some(read)) =
            (condition, self.allocation.conditions[block.block.index()])
        {
            contents.expect(value, place(read), block.terminator)?;
        }
        Ok(())
    }

    fn instruction(&self, points: &InstPoints, contents: &mut Contents) -> Result<(), String> {
        let inst = &self.input.code.instructions[points.instruction];
        let mut copies = self.moves(points.early, |_| true);
        copies.extend(inst.operands.range().map(|at| {
            Move::between(
                place(self.allocation.sources[at]),
                place(self.allocation.operands[at]),
            )
        }));
        contents.copy(&copies)?;
        self.check(contents, points.early)?;
        let is_from_register = |from| matches!(from, Location::Register(_));
        contents.copy(&self.moves(points.late, is_from_register))?;
        for at in inst.operands.range() {
            let read = place(self.allocation.operands[at]);
            contents.expect(self.input.code.operands[at], read, points.late)?;
        }
        let overwritten = self.scanned.clobbers[points.instruction].union(inst.scratch);
        for &reg in &self.input.code.registers {
            if overwritten.contains(reg) {
                *contents.at(Place::Register(reg))? = None;
            }
        }
        if let (Some(result), Some(location)) = (
            inst.result,
            self.allocation.results[points.instruction.index()],
        ) {
            contents.define(result, place(location))?;
        }
        contents.copy(&self.moves(points.late, |from| !is_from_register(from)))?;
        self.store(points.late, contents)?;
        self.check(contents, points.late)
    }

    /// The moves at `point` whose source `chosen` accepts.
    fn moves(&self, point: Point, chosen: impl Fn(Location<R>) -> bool) -> Vec<Move<R>> {
        (self.allocation.transitions_at(point).iter())
            .filter(|transition| chosen(transition.from))
            .map(|transition| Move::between(place(transition.from), place(transition.to)))
            .collect()
    }

    fn store(&self, point: Point, contents: &mut Contents) -> Result<(), String> {
        for (reg, SpillSlot(slot)) in self.allocation.stores_at(point) {
            contents.copy(&[Move::between(
                Place::Register(reg),
                Place::Frame(FrameSlot::at(slot)),
            )])?;
        }
        Ok(())
    }

    /// Checks that each live value is where the scan recorded it.
    fn check(&self, contents: &mut Contents, point: Point) -> Result<(), String> {
        for (value, spot) in state(self.input, &self.scanned.states, point)?.values() {
            contents.expect(value, self.slots.place(value, spot), point)?;
        }
        Ok(())
    }
}
