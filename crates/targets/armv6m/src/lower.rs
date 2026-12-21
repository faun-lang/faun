//! Lowering of allocated operations to Thumb instructions.
//!
//! A frame holds, from its lowest address, the words its calls pass on the
//! stack, its locals, the allocator's slots and the saved registers. Nothing between a
//! comparison and its branch changes the flags: moves, loads and stores are
//! written with instructions that leave them alone.

use crate::assembler::{
    Access, Alu, Assembler, Cond, HIGH_SCRATCH, Inst, LINK, Literal, LowRegs, Reg, SCRATCH, STACK,
    Size, Sum,
};
use crate::select::{Operation, Selected, Terminator, owner_of};
use faun_machine::ir::{Direction, FrameLayout, FunctionId, Program, Width};
use faun_machine::targets::code::Label;
use faun_regalloc::layout;
use faun_regalloc::parallel_copy::{self, Copy as ParallelCopy, CopySource, Move, Place};
use faun_regalloc::registers::{
    self, BlockId, BlockPoints, InstPoints, Liveness, Location, Point, SpillSlot, VReg, place,
};
use faun_regalloc::selection::stack_argument_room;
use faun_regalloc::{FrameOrder, FrameSlot, FunctionId as Owner, RegSet};

type Allocation = registers::Allocation<Reg>;
type Transition = registers::Transition<Reg>;

const CALLEE_SAVED: [Reg; 3] = [Reg::low(4), Reg::low(5), Reg::low(6)];
const WORD_BYTES: u32 = 4;
const STACK_REACH: u32 = 1020;
const STACK_MOVE_REACH: u32 = 508;

/// The routines an image carries beside the program's own functions.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Routines {
    /// Ends the program with the status in r0.
    pub(crate) stop: Label,
    /// Divides r0 by r1, with the quotient in r0 and the remainder in r1.
    pub(crate) divide: Label,
}

#[derive(Debug)]
pub(crate) struct Lowered {
    pub(crate) entry: Label,
    pub(crate) divides: bool,
    pub(crate) stack: StackUse,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StackUse {
    AtMost(u32),
    /// A function can call itself, so only the running program knows.
    Unbounded,
}

#[derive(Clone, Debug, Default)]
struct Frame {
    outgoing: u32,
    /// Words.
    locals: u32,
    slots: u32,
    order: FrameOrder,
    saved: Vec<Reg>,
    links: bool,
    is_entry: bool,
}

impl Frame {
    const fn opened_bytes(&self) -> u32 {
        (self.outgoing + self.locals + self.slots) * WORD_BYTES
    }

    fn bytes(&self) -> u32 {
        let saved = self.saved.len() + usize::from(self.saves_link());
        self.opened_bytes() + u32::try_from(saved).expect("a few registers") * WORD_BYTES
    }

    /// The entry returns to nothing.
    const fn saves_link(&self) -> bool {
        self.links && !self.is_entry
    }
}

struct Lowering<'a> {
    asm: &'a mut Assembler,
    routines: Routines,
    selected: &'a Selected,
    liveness: &'a Liveness,
    allocation: &'a Allocation,
    frames: Vec<Frame>,
    blocks: Vec<Label>,
    functions: Vec<Option<Label>>,
    /// The flags hold this value's truth until the block's branch.
    flags: Option<(VReg, Cond)>,
}

/// # Errors
/// Reports code the allocator cannot place, which is a compiler bug.
pub(crate) fn lower(
    program: &Program,
    selected: &Selected,
    routines: Routines,
    asm: &mut Assembler,
) -> Result<Lowered, String> {
    let (liveness, allocation) = registers::allocate(&selected.code)?;
    let blocks: Vec<Label> = selected.code.blocks.iter().map(|_| asm.label()).collect();
    let mut functions = vec![None; program.functions().len()];
    for function in &selected.code.functions {
        functions[function.source.index()] = Some(blocks[function.entry.index()]);
    }
    let entry = functions[program.entry().index()].ok_or("the entry has no body")?;
    let frames = frames(program, selected, &liveness, &allocation);
    let stack = stack_use(program, &frames);
    let mut lowering = Lowering {
        asm,
        routines,
        selected,
        liveness: &liveness,
        allocation: &allocation,
        frames,
        blocks,
        functions,
        flags: None,
    };
    lowering.run()?;
    let divides = selected
        .instructions
        .iter()
        .any(|inst| matches!(inst.operation, Operation::Divide | Operation::Remainder));
    Ok(Lowered {
        entry,
        divides,
        stack,
    })
}

fn frames(
    program: &Program,
    selected: &Selected,
    liveness: &Liveness,
    allocation: &Allocation,
) -> Vec<Frame> {
    let count = program.functions().len();
    let mut frames = vec![Frame::default(); count];
    let mut occupied = vec![RegSet::EMPTY; count];
    for layout in &liveness.blocks {
        let block = selected.code.blocks[layout.block];
        let owner = block.owner.index();
        for at in layout.entry.index()..=layout.terminator.index() {
            let point = Point::at(at).expect("a point the allocator numbered");
            occupied[owner] = occupied[owner].union(allocation.occupied(point));
        }
        for &inst in &selected.code.order[block.instructions.range()] {
            let operation = selected.instructions[inst].operation;
            frames[owner].links |= operation.links();
            if let Operation::LoadOutgoing(slot) | Operation::StoreOutgoing(slot) = operation {
                frames[owner].outgoing = frames[owner].outgoing.max(slot + 1);
            }
        }
    }
    for (at, frame) in frames.iter_mut().enumerate() {
        frame.is_entry = at == program.entry().index();
        frame.locals = (program.functions()[at].body()).map_or(0, |body| {
            FrameLayout::of(program, body).bytes().div_ceil(WORD_BYTES)
        });
        frame.slots = allocation.spill_slots.get(at).copied().unwrap_or(0);
        frame.order = allocation.frame_order(Owner::at(at), 0, 0);
        if !frame.is_entry {
            frame.saved = CALLEE_SAVED
                .into_iter()
                .filter(|&reg| occupied[at].contains(reg))
                .collect();
        }
    }
    reserve_results(program, &mut frames);
    frames
}

/// A callee writes every stacked result, including any its caller ignores,
/// past the room for the stack arguments of any function it becomes.
fn reserve_results(program: &Program, frames: &mut [Frame]) {
    let room = stack_argument_room(program, crate::select::CALL_REGISTERS.len());
    for (at, function) in program.functions().iter().enumerate() {
        for id in callees(program, function.body()) {
            let callee = program.function(id);
            if callee.body().is_some() {
                let room = u32::try_from(room[id.index()]).expect("a few words");
                let words = room + stacked(callee.returns.classes().len());
                frames[at].outgoing = frames[at].outgoing.max(words);
            }
        }
    }
}

fn stacked(values: usize) -> u32 {
    let past = values.saturating_sub(crate::select::CALL_REGISTERS.len());
    u32::try_from(past).expect("a call passes fewer than four billion words")
}

fn callees(
    program: &Program,
    body: Option<faun_machine::ir::RegionId>,
) -> impl Iterator<Item = FunctionId> {
    body.into_iter()
        .flat_map(|body| program.every(body))
        .filter_map(|op| match *op {
            faun_machine::ir::Op::Call { function, .. } => Some(function),
            _ => None,
        })
}

fn stack_use(program: &Program, frames: &[Frame]) -> StackUse {
    let mut depths = vec![Depth::Unknown; frames.len()];
    deepest(program, frames, program.entry(), &mut depths)
        .map_or(StackUse::Unbounded, StackUse::AtMost)
}

#[derive(Clone, Copy)]
enum Depth {
    Unknown,
    /// A call reaching this function again is recursion.
    Open,
    Known(u32),
}

fn deepest(
    program: &Program,
    frames: &[Frame],
    function: FunctionId,
    depths: &mut [Depth],
) -> Option<u32> {
    match depths[function.index()] {
        Depth::Known(bytes) => return Some(bytes),
        Depth::Open => return None,
        Depth::Unknown => depths[function.index()] = Depth::Open,
    }
    let mut below = 0;
    let body = program.function(function).body();
    // A tail call leaves this frame first, so counting it as a call
    // overstates the depth, and never understates it.
    let tails = body
        .into_iter()
        .flat_map(|body| program.tail_calls_within(body));
    for callee in callees(program, body).chain(tails) {
        below = below.max(deepest(program, frames, callee, depths)?);
    }
    let bytes = frames[function.index()].bytes() + below;
    depths[function.index()] = Depth::Known(bytes);
    Some(bytes)
}

impl Lowering<'_> {
    fn run(&mut self) -> Result<(), String> {
        let mut starts = vec![None; self.selected.code.blocks.len()];
        for function in &self.selected.code.functions {
            starts[function.entry.index()] = Some(function.source);
        }
        let liveness = self.liveness;
        for block in layout::order(&self.selected.code) {
            let layout = &liveness.blocks[block.index()];
            self.asm.bind(self.blocks[layout.block.index()]);
            self.flags = None;
            if let Some(owner) = starts[layout.block.index()] {
                self.open_frame(owner);
            }
            let owner = self.selected.code.blocks[layout.block].owner;
            self.stores(layout.entry, owner);
            for points in &layout.instructions {
                self.instruction(layout.block, points, owner)?;
            }
            self.transitions(layout.terminator, owner, |_| true)?;
            self.terminator(layout, owner)?;
        }
        Ok(())
    }

    fn open_frame(&mut self, owner: Owner) {
        let frame = &self.frames[owner.index()];
        let regs = LowRegs::of(&frame.saved);
        let bytes = frame.opened_bytes();
        if frame.saves_link() {
            self.asm.push(Inst::Push { regs });
        } else if !regs.is_empty() {
            self.asm.push(Inst::PushWithoutLink { regs });
        }
        self.move_stack(Sum::Subtract, bytes);
    }

    fn close_frame(&mut self, owner: Owner) {
        let frame = &self.frames[owner.index()];
        let regs = LowRegs::of(&frame.saved);
        let saves_link = frame.saves_link();
        self.move_stack(Sum::Add, frame.opened_bytes());
        if saves_link {
            self.asm.push(Inst::PopReturn { regs });
            return;
        }
        if !regs.is_empty() {
            self.asm.push(Inst::Pop { regs });
        }
        self.asm.push(Inst::Return);
    }

    /// Close the frame and enter `target` with the link register as this
    /// function found it. The saved link is read through the scratch
    /// register, which nothing allocated holds, before the saved registers
    /// come back.
    fn close_frame_into(&mut self, owner: Owner, target: Label) {
        let frame = &self.frames[owner.index()];
        let regs = LowRegs::of(&frame.saved);
        let saved = u32::try_from(frame.saved.len()).expect("a few registers");
        let saves_link = frame.saves_link();
        self.move_stack(Sum::Add, frame.opened_bytes());
        if saves_link {
            self.stack_load(SCRATCH, saved * WORD_BYTES);
            self.asm.mov(LINK, SCRATCH);
        }
        if !regs.is_empty() {
            self.asm.push(Inst::Pop { regs });
        }
        if saves_link {
            self.move_stack(Sum::Add, WORD_BYTES);
        }
        self.asm.push(Inst::Jump { target });
    }

    fn move_stack(&mut self, op: Sum, bytes: u32) {
        if bytes == 0 {
            return;
        }
        if bytes <= STACK_MOVE_REACH {
            self.asm.push(Inst::MoveStack { op, bytes });
            return;
        }
        let by = match op {
            Sum::Add => bytes,
            Sum::Subtract => bytes.wrapping_neg(),
        };
        self.asm.literal(SCRATCH, Literal::Number(by));
        self.asm.push(Inst::AddAny {
            dst: STACK,
            src: SCRATCH,
        });
    }

    fn stack_load(&mut self, reg: Reg, offset: u32) {
        let access = Access::Load;
        if offset <= STACK_REACH {
            self.asm.push(Inst::StackMemory {
                access,
                reg,
                offset,
            });
            return;
        }
        self.stack_address(SCRATCH, offset);
        self.far_memory(access, reg, SCRATCH);
    }

    fn stack_store(&mut self, reg: Reg, offset: u32) {
        let access = Access::Store;
        if offset <= STACK_REACH {
            self.asm.push(Inst::StackMemory {
                access,
                reg,
                offset,
            });
        } else if reg == SCRATCH {
            let borrowed = Reg::low(0);
            self.asm.mov(HIGH_SCRATCH, borrowed);
            self.stack_address(borrowed, offset);
            self.far_memory(access, reg, borrowed);
            self.asm.mov(borrowed, HIGH_SCRATCH);
        } else {
            self.stack_address(SCRATCH, offset);
            self.far_memory(access, reg, SCRATCH);
        }
    }

    fn stack_address(&mut self, dst: Reg, offset: u32) {
        self.asm.literal(dst, Literal::Number(offset));
        self.asm.push(Inst::AddAny { dst, src: STACK });
    }

    fn far_memory(&mut self, access: Access, reg: Reg, base: Reg) {
        self.asm.push(Inst::Memory {
            access,
            size: Size::Word,
            reg,
            base,
            offset: 0,
        });
    }

    fn slot_offset(&self, owner: Owner, slot: u32) -> u32 {
        let frame = &self.frames[owner.index()];
        (frame.outgoing + frame.locals + frame.order.slot(FrameSlot::at(slot))) * WORD_BYTES
    }

    fn incoming_offset(&self, owner: Owner, slot: u32) -> u32 {
        self.frames[owner.index()].bytes() + slot * WORD_BYTES
    }

    fn stores(&mut self, point: Point, owner: Owner) {
        let stores: Vec<(Reg, SpillSlot)> = self.allocation.stores_at(point).collect();
        for (reg, SpillSlot(slot)) in stores {
            self.stack_store(reg, self.slot_offset(owner, slot));
        }
    }

    fn transitions(
        &mut self,
        point: Point,
        owner: Owner,
        chosen: impl Fn(&Transition) -> bool,
    ) -> Result<(), String> {
        let copies: Vec<_> = self
            .allocation
            .transitions_at(point)
            .iter()
            .filter(|transition| chosen(transition))
            .map(|transition| ParallelCopy::between(place(transition.from), place(transition.to)))
            .collect();
        self.copies(&copies, owner)
    }

    fn copies(&mut self, copies: &[ParallelCopy<Reg>], owner: Owner) -> Result<(), String> {
        let has_slot = self.frames[owner.index()].slots > 0;
        let temporary = match parallel_copy::temporary(copies, Some(SCRATCH)) {
            Place::Frame(_) if !has_slot => None,
            temporary => Some(temporary),
        };
        let plan = parallel_copy::plan(copies, temporary)?;
        self.moves(plan.moves(), owner);
        Ok(())
    }

    fn moves(&mut self, moves: &[Move<Reg>], owner: Owner) {
        for movement in moves {
            let CopySource::Place(source) = movement.source();
            match (source, movement.destination()) {
                (Place::Register(src), Place::Register(dst)) => self.asm.mov(dst, src),
                (Place::Frame(src), Place::Register(dst)) => {
                    self.stack_load(dst, self.slot_offset(owner, src.number()));
                }
                (Place::Register(src), Place::Frame(dst)) => {
                    self.stack_store(src, self.slot_offset(owner, dst.number()));
                }
                (Place::Frame(src), Place::Frame(dst)) if src == dst => {}
                (Place::Frame(src), Place::Frame(dst)) => {
                    self.stack_load(SCRATCH, self.slot_offset(owner, src.number()));
                    self.stack_store(SCRATCH, self.slot_offset(owner, dst.number()));
                }
            }
        }
    }

    fn instruction(
        &mut self,
        block: BlockId,
        points: &InstPoints,
        owner: Owner,
    ) -> Result<(), String> {
        let inst = self.selected.instructions[points.instruction];
        let mut copies: Vec<_> = self
            .allocation
            .transitions_at(points.early)
            .iter()
            .map(|transition| ParallelCopy::between(place(transition.from), place(transition.to)))
            .collect();
        for at in inst.operands.range() {
            let copy = ParallelCopy::between(
                place(self.allocation.sources[at]),
                place(self.allocation.operands[at]),
            );
            if !copies.contains(&copy) {
                copies.push(copy);
            }
        }
        self.copies(&copies, owner)?;
        self.transitions(points.late, owner, leaves_register)?;
        let operands = self.allocation.operands[inst.operands.range()]
            .iter()
            .map(|&location| register(location))
            .collect::<Result<Vec<_>, _>>()?;
        let result = self.allocation.results[points.instruction.index()]
            .map(register)
            .transpose()?;
        match inst.result {
            Some(value) if self.is_branch_comparison(block, points, value) => {
                let cond = self.compare(inst.operation, &operands)?;
                self.flags = Some((value, cond));
            }
            _ => self.operation(inst.operation, &operands, result, owner),
        }
        self.transitions(points.late, owner, |transition| {
            !leaves_register(transition)
        })?;
        if self.flags.is_none() {
            self.stores(points.late, owner);
        }
        Ok(())
    }

    fn is_branch_comparison(&self, block: BlockId, points: &InstPoints, value: VReg) -> bool {
        let block = self.selected.code.blocks[block];
        let is_last = self.selected.code.order[block.instructions.range()]
            .last()
            .is_some_and(|&last| last == points.instruction);
        let compares = matches!(
            self.selected.instructions[points.instruction].operation,
            Operation::Equal
                | Operation::Below
                | Operation::EqualNumber(_)
                | Operation::BelowNumber(_)
        );
        let branches =
            matches!(block.terminator, Terminator::Branch { condition, .. } if condition == value);
        is_last && compares && branches && self.selected.reads[value.index()] == 1
    }

    fn compare(&mut self, operation: Operation, operands: &[Reg]) -> Result<Cond, String> {
        let cond = match operation {
            Operation::Equal | Operation::EqualNumber(_) => Cond::Equal,
            Operation::Below | Operation::BelowNumber(_) => Cond::Below,
            other => return Err(format!("{other:?} does not compare")),
        };
        match operation {
            Operation::EqualNumber(number) | Operation::BelowNumber(number) => {
                let reg = operands[0];
                self.asm.push(Inst::CompareNumber { reg, number });
            }
            _ => self.asm.alu(Alu::Compare, operands[0], operands[1]),
        }
        Ok(cond)
    }

    #[expect(clippy::too_many_lines, reason = "one arm per operation")]
    fn operation(
        &mut self,
        operation: Operation,
        operands: &[Reg],
        result: Option<Reg>,
        owner: Owner,
    ) {
        match (operation, operands, result) {
            (Operation::Call(callee), _, _) => {
                let target = self.functions[callee.index()].expect("a called function has a body");
                self.asm.push(Inst::Call { target });
            }
            (Operation::Divide | Operation::Remainder, _, _) => {
                let target = self.routines.divide;
                self.asm.push(Inst::Call { target });
            }
            (Operation::Exit, _, _) => {
                let target = self.routines.stop;
                self.asm.push(Inst::Jump { target });
            }
            (Operation::CallResult(_), _, _) => {}
            (Operation::FrameAddress(offset), _, Some(dst)) => {
                let offset = self.frames[owner.index()].outgoing * WORD_BYTES + offset;
                if offset <= STACK_REACH && offset.is_multiple_of(WORD_BYTES) {
                    self.asm.push(Inst::StackAddress { dst, offset });
                } else {
                    self.stack_address(dst, offset);
                }
            }
            (Operation::WaitForInterrupt, _, _) => {
                // A store that arms an interrupt must land before the wait.
                self.asm.push(Inst::SyncBarrier);
                self.asm.push(Inst::WaitForInterrupt);
            }
            (Operation::StoreOutgoing(slot), &[value], _) => {
                self.stack_store(value, slot * WORD_BYTES);
            }
            (Operation::StoreIncoming(slot), &[value], _) => {
                self.stack_store(value, self.incoming_offset(owner, slot));
            }
            (Operation::LoadOutgoing(slot), _, Some(dst)) => {
                self.stack_load(dst, slot * WORD_BYTES);
            }
            (Operation::LoadIncoming(slot), _, Some(dst)) => {
                self.stack_load(dst, self.incoming_offset(owner, slot));
            }
            (Operation::Store { width, offset }, &[base, value], _) => {
                self.memory(Access::Store, width, value, base, offset);
            }
            (Operation::Load { width, offset }, &[base], result) => {
                // A register may change when it is read, so a load nothing
                // reads is still made.
                self.memory(Access::Load, width, result.unwrap_or(SCRATCH), base, offset);
            }
            (_, _, Some(dst)) => self.compute(operation, operands, dst),
            (_, _, None) => {}
        }
    }

    fn compute(&mut self, operation: Operation, operands: &[Reg], dst: Reg) {
        match (operation, operands) {
            (Operation::Constant(Literal::Number(number)), _) => self.asm.number(dst, number),
            (Operation::Constant(literal), _) => self.asm.literal(dst, literal),
            (Operation::Copy, &[src]) => self.asm.mov(dst, src),
            (Operation::AddNumber(number), &[left]) => self.add_number(dst, left, number),
            (Operation::ShiftBy { direction, by }, &[src]) => {
                self.shift_by(direction, by, dst, src);
            }
            (Operation::Narrow(bits), &[src]) => self.narrow(bits, dst, src),
            (Operation::EqualNumber(number), &[left]) => {
                self.asm.mov(SCRATCH, left);
                self.asm.push(Inst::SumNumber {
                    op: Sum::Subtract,
                    reg: SCRATCH,
                    number,
                });
                self.is_zero(dst, SCRATCH);
            }
            (Operation::BelowNumber(number), &[reg]) => {
                self.asm.push(Inst::CompareNumber { reg, number });
                self.borrowed(dst);
            }
            (_, &[left, right]) => self.combine(operation, dst, left, right),
            _ => unreachable!("{operation:?} reads other operands"),
        }
    }

    fn combine(&mut self, operation: Operation, dst: Reg, left: Reg, right: Reg) {
        let sum = |op, dst| Inst::Sum {
            op,
            dst,
            left,
            right,
        };
        match operation {
            Operation::Add => self.asm.push(sum(Sum::Add, dst)),
            Operation::Subtract => self.asm.push(sum(Sum::Subtract, dst)),
            Operation::Monus => {
                self.asm.push(sum(Sum::Subtract, dst));
                self.asm.alu(Alu::SubtractCarry, SCRATCH, SCRATCH);
                self.asm.alu(Alu::ClearBits, dst, SCRATCH);
            }
            Operation::Equal => {
                self.asm.push(sum(Sum::Subtract, SCRATCH));
                self.is_zero(dst, SCRATCH);
            }
            Operation::Below => {
                self.asm.alu(Alu::Compare, left, right);
                self.borrowed(dst);
            }
            Operation::Multiply => self.commute(Alu::Multiply, dst, left, right),
            Operation::And => self.commute(Alu::And, dst, left, right),
            Operation::Or => self.commute(Alu::Or, dst, left, right),
            Operation::Xor => self.commute(Alu::Xor, dst, left, right),
            Operation::ShiftUp => self.shift(Alu::ShiftUp, dst, left, right),
            Operation::ShiftDown => self.shift(Alu::ShiftDown, dst, left, right),
            other => unreachable!("{other:?} does not combine two registers"),
        }
    }

    fn commute(&mut self, op: Alu, dst: Reg, left: Reg, right: Reg) {
        if dst == right {
            self.asm.alu(op, dst, left);
        } else {
            self.asm.mov(dst, left);
            self.asm.alu(op, dst, right);
        }
    }

    fn shift(&mut self, op: Alu, dst: Reg, value: Reg, by: Reg) {
        let shifted = if dst == by { SCRATCH } else { dst };
        self.asm.mov(shifted, value);
        self.asm.alu(op, shifted, by);
        self.asm.mov(dst, shifted);
    }

    /// Writes one if `value` is zero. The negation borrows unless it is.
    fn is_zero(&mut self, dst: Reg, value: Reg) {
        self.asm.alu(Alu::Negate, dst, value);
        self.asm.alu(Alu::AddCarry, dst, value);
    }

    /// Writes one if the last comparison's left was below its right.
    fn borrowed(&mut self, dst: Reg) {
        self.asm.alu(Alu::SubtractCarry, dst, dst);
        self.asm.alu(Alu::Negate, dst, dst);
    }

    fn add_number(&mut self, dst: Reg, left: Reg, number: i16) {
        let op = if number < 0 { Sum::Subtract } else { Sum::Add };
        let number = u8::try_from(number.unsigned_abs()).expect("a number below 256");
        if number < 8 {
            self.asm.push(Inst::SumSmall {
                op,
                dst,
                left,
                number,
            });
            return;
        }
        self.asm.mov(dst, left);
        self.asm.push(Inst::SumNumber {
            op,
            reg: dst,
            number,
        });
    }

    fn shift_by(&mut self, direction: Direction, by: u8, dst: Reg, src: Reg) {
        match (direction, by) {
            (_, 0) => self.asm.mov(dst, src),
            (Direction::Up, 1..32) => self.asm.push(Inst::ShiftUp { dst, src, by }),
            (Direction::Down, 1..32) => self.asm.push(Inst::ShiftDown { dst, src, by }),
            _ => self.asm.number(dst, 0),
        }
    }

    fn narrow(&mut self, bits: u8, dst: Reg, src: Reg) {
        let size = match bits {
            0 => return self.asm.number(dst, 0),
            8 => Size::Byte,
            16 => Size::Half,
            _ => {
                let by = 32 - bits;
                self.asm.push(Inst::ShiftUp { dst, src, by });
                return self.asm.push(Inst::ShiftDown { dst, src: dst, by });
            }
        };
        self.asm.push(Inst::Extend { dst, src, size });
    }

    fn memory(&mut self, access: Access, width: Width, reg: Reg, base: Reg, offset: i32) {
        let size = match width {
            Width::Byte => Size::Byte,
            Width::Bits16 => Size::Half,
            Width::Bits32 | Width::Word => Size::Word,
            Width::Bits64 => unreachable!("nothing is held wider than a word"),
        };
        match u32::try_from(offset) {
            Ok(offset) if offset < 32 * size.bytes() && offset.is_multiple_of(size.bytes()) => {
                self.asm.push(Inst::Memory {
                    access,
                    size,
                    reg,
                    base,
                    offset,
                });
            }
            _ => {
                let number = Literal::Number(offset.cast_unsigned());
                self.asm.literal(SCRATCH, number);
                self.asm.push(Inst::MemoryIndexed {
                    access,
                    size,
                    reg,
                    base,
                    index: SCRATCH,
                });
            }
        }
    }

    fn terminator(&mut self, layout: &BlockPoints, owner: Owner) -> Result<(), String> {
        match self.selected.code.blocks[layout.block].terminator {
            Terminator::Jump { target, .. } => self.follow(layout.block, target, owner),
            Terminator::Branch {
                condition,
                then_target,
                else_target,
                ..
            } => {
                let cond = self.condition(layout.block, condition)?;
                let otherwise = self.asm.label();
                self.asm.push(Inst::JumpIf {
                    cond: cond.invert(),
                    target: otherwise,
                });
                self.follow(layout.block, then_target, owner)?;
                self.asm.bind(otherwise);
                self.follow(layout.block, else_target, owner)
            }
            Terminator::Return {
                values, becomes, ..
            } => {
                if let Some(function) = becomes {
                    let target =
                        self.functions[function.index()].expect("a tail callee has a body");
                    self.close_frame_into(owner, target);
                } else if owner == self.entry_owner() {
                    if values.is_empty() {
                        self.asm.number(Reg::low(0), 0);
                    }
                    let target = self.routines.stop;
                    self.asm.push(Inst::Jump { target });
                } else {
                    self.close_frame(owner);
                }
                Ok(())
            }
            Terminator::Halt => Ok(()),
        }
    }

    fn entry_owner(&self) -> Owner {
        let at = self.frames.iter().position(|frame| frame.is_entry);
        owner_of(FunctionId::at(at.expect("a program has an entry")))
    }

    fn condition(&mut self, block: BlockId, condition: VReg) -> Result<Cond, String> {
        if let Some((value, cond)) = self.flags.take()
            && value == condition
        {
            return Ok(cond);
        }
        let location = self.allocation.conditions[block.index()];
        let reg = register(location.ok_or("a branch has no condition")?)?;
        self.asm.push(Inst::CompareNumber { reg, number: 0 });
        Ok(Cond::NotEqual)
    }

    /// The assembler removes a jump to what follows it.
    fn follow(&mut self, from: BlockId, target: BlockId, owner: Owner) -> Result<(), String> {
        let moves = self.edge(from, target)?.to_vec();
        self.moves(&moves, owner);
        let target = self.blocks[target.index()];
        self.asm.push(Inst::Jump { target });
        Ok(())
    }

    fn edge(&self, from: BlockId, target: BlockId) -> Result<&[Move<Reg>], String> {
        let edges = &self.allocation.edge_moves;
        edges[edges.partition_point(|edge| edge.from < from)..]
            .iter()
            .take_while(|edge| edge.from == from)
            .find(|edge| edge.target == target)
            .map(|edge| edge.moves.as_slice())
            .ok_or_else(|| "an edge has no moves planned".to_owned())
    }
}

const fn leaves_register(transition: &Transition) -> bool {
    matches!(transition.from, Location::Register(_))
}

fn register(location: Location<Reg>) -> Result<Reg, String> {
    match location {
        Location::Register(reg) => Ok(reg),
        Location::Spill(_) => Err("an operand the instruction reads is in memory".to_owned()),
    }
}
