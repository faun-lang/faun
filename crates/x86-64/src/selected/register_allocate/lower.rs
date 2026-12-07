//! Lowering from verified split allocation to symbolic x86 instructions.
//!
//! This is the only producer of `machine::Allocated`. Every late pseudo
//! expansion is verified before encoding.

use super::{Allocation, BlockPoints, InstPoints, Liveness, Location, Point, Transition, place};
use crate::emitter::{Emitter, Known, materialize};
use crate::machine::{
    Address, Allocated, Alu, Condition, FrameSlot, IndexedAddress, Label, MemoryWidth, Reg,
    RegisterWidth, ScanDirection, ShiftDirection,
};
use crate::parallel_copy::{self, Copy as ParallelCopy, CopySource, Move as CopyMove, Place};
use crate::selected::{
    BlockId, FramePointers, Immediate, InstId, Opcode, Selected, Terminator, VReg,
};
use crate::{Operation, Options, ProgramUses, Start, System};
use barb::index::Range;
use faun_core::ir::{Direction, Offset, Width};
use faun_core::targets::Favour;
use faun_regalloc::FunctionId;
use faun_regalloc::registers::SpillSlot;

pub(super) const COPY_SCRATCH: Reg = Reg::R11;

/// Swapping a cycle of moves broken through [`COPY_SCRATCH`] takes one
/// instruction a register, where moving took one more, and two more for the
/// save.
fn exchanged_cycle(moves: &[CopyMove]) -> Option<Vec<Reg>> {
    let register = |place| match place {
        Place::Register(reg) if !reg.is_xmm() && reg != COPY_SCRATCH => Some(reg),
        _ => None,
    };
    let source = |movement: &CopyMove| {
        let CopySource::Place(place) = movement.source();
        place
    };
    let first = moves.first()?;
    if first.destination() != Place::Register(COPY_SCRATCH) {
        return None;
    }
    let mut cycle = vec![register(source(first))?];
    for movement in &moves[1..] {
        let last = *cycle.last()?;
        if movement.destination() != Place::Register(last) {
            return None;
        }
        if source(movement) == Place::Register(COPY_SCRATCH) {
            return (cycle.len() > 1).then_some(cycle);
        }
        let next = register(source(movement))?;
        if cycle.contains(&next) {
            return None;
        }
        cycle.push(next);
    }
    None
}
pub(crate) const CALLEE_SAVED: [Reg; 5] = [Reg::R12, Reg::R13, Reg::R14, Reg::R15, Reg::Rbp];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    Before,
    After,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Keeping {
    Save,
    Restore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Division {
    Quotient,
    Remainder,
}

#[derive(Clone, Copy, Debug)]
struct Operand {
    value: VReg,
    reg: Reg,
}

pub(super) fn lower(
    selected: &Selected,
    liveness: &Liveness,
    allocation: &Allocation,
    entry: FunctionId,
    options: Options,
    system: &mut dyn System,
) -> Result<Allocated, String> {
    let mut lowering = Lowering::new(selected, liveness, allocation, system);
    lowering.frame_pointers = options.frame_pointers;
    lowering.run(entry, options.favour)
}

struct Lowering<'a> {
    selected: &'a Selected,
    liveness: &'a Liveness,
    allocation: &'a Allocation,
    out: Emitter,
    system: &'a mut dyn System,
    block_labels: Vec<Label>,
    function_labels: Vec<Option<Label>>,
    argument_count_in_rbx: bool,
    /// Frame pointers let a profiler walk the stack. The entry pushes none:
    /// the system starts a program with `rbp` zero, which ends the chain, and
    /// the entry never holds anything else there.
    frame_pointers: FramePointers,
    /// These bytes lie above the entry's frame and below the argument count.
    start_stack_bytes: u32,
    pending_condition: Option<(VReg, Condition)>,
    exit_epilogue: Option<Label>,
    final_block: Option<BlockId>,
    uses: Uses,
    saved: Vec<Vec<Reg>>,
    frames: Vec<Frame>,
    opened: Vec<bool>,
}

/// The outgoing call area starts at rsp, followed by allocator spill slots
/// and saved registers. Incoming values lie above this frame and the return
/// address. No call area overlaps a live spill or its caller's incoming area.
#[derive(Clone, Copy, Default)]
struct Frame {
    outgoing: u32,
    words: u32,
    incoming: u32,
}

/// This is gathered once so that a query about one value does not cost as
/// much as the whole program.
struct Uses {
    definitions: Vec<Option<InstId>>,
    blocks: Vec<Option<BlockId>>,
    operands: Vec<u32>,
    branches: Vec<u32>,
}

impl Uses {
    fn new(selected: &Selected) -> Self {
        let mut uses = Self {
            definitions: vec![None; selected.widths.len()],
            blocks: vec![None; selected.instructions.len()],
            operands: vec![0; selected.widths.len()],
            branches: vec![0; selected.widths.len()],
        };
        for (at, instruction) in selected.instructions.iter().enumerate() {
            if let Some(result) = instruction.result {
                uses.definitions[result.index()].get_or_insert_with(|| InstId::at(at));
            }
        }
        // Selection rewrites operands by appending new ones, and the old ones
        // read nothing. Counting them would make a number with one reader look
        // shared, and would materialize a condition only a branch tests.
        let mut read = |range: Range| {
            for &operand in &selected.operands[range.range()] {
                uses.operands[operand.index()] += 1;
            }
        };
        for (id, block) in selected.blocks.iter_enumerated() {
            for &instruction in &selected.order[block.instructions.range()] {
                uses.blocks[instruction.index()].get_or_insert(id);
                read(selected.instructions[instruction].operands);
            }
            match block.terminator {
                Terminator::Jump { args, .. } => read(args),
                Terminator::Branch {
                    condition,
                    then_args,
                    else_args,
                    ..
                } => {
                    uses.branches[condition.index()] += 1;
                    read(then_args);
                    read(else_args);
                }
                Terminator::Return { values, .. } => read(values),
                Terminator::Halt => {}
            }
        }
        uses
    }
}

impl<'a> Lowering<'a> {
    fn new(
        selected: &'a Selected,
        liveness: &'a Liveness,
        allocation: &'a Allocation,
        system: &'a mut dyn System,
    ) -> Self {
        let mut out = Emitter::default();
        let block_labels: Vec<_> = (0..selected.blocks.len())
            .map(|_| out.asm.label())
            .collect();
        let function_slots = selected
            .functions
            .iter()
            .map(|function| function.source.index())
            .max()
            .map_or(0, |last| last + 1);
        let mut function_labels = vec![None; function_slots];
        for function in &selected.functions {
            function_labels[function.source.index()] = Some(block_labels[function.entry.index()]);
        }
        Self {
            selected,
            liveness,
            allocation,
            out,
            system,
            block_labels,
            function_labels,
            argument_count_in_rbx: false,
            frame_pointers: FramePointers::Omitted,
            start_stack_bytes: 0,
            pending_condition: None,
            exit_epilogue: None,
            final_block: None,
            uses: Uses::new(selected),
            saved: Vec::new(),
            opened: Vec::new(),
            frames: Vec::new(),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one ordered lowering walk over allocated blocks"
    )]
    fn run(mut self, entry: FunctionId, favour: Favour) -> Result<Allocated, String> {
        self.configure_program(entry);
        self.saved = self.kept_for_callers(entry);
        self.frames = self.layout_frames()?;
        // Favouring size, every function opens its frame where it starts.
        // Shrink-wrapping opens and closes it on each path into and out of the
        // blocks that need it, which is more code than opening it once.
        self.opened = match favour {
            Favour::Speed => self.open_blocks(entry),
            Favour::Size => vec![true; self.selected.blocks.len()],
        };
        let start = Start {
            uses: self.program_uses(),
            functions: &self.function_labels,
        };
        self.start_stack_bytes = self.system.start(&start, &mut self.out);
        let mut starts = vec![None; self.selected.blocks.len()];
        for function in self.selected.functions.iter().rev() {
            starts[function.entry.index()] = Some(*function);
        }
        for (at, layout) in self.liveness.blocks.iter().enumerate() {
            let block = self.selected.blocks[layout.block];
            let next = self.liveness.blocks.get(at + 1).map(|layout| layout.block);
            self.out.asm.bind(self.block_labels[layout.block.index()]);
            self.out.forget_all();
            self.pending_condition = None;
            if let Some(function) = starts[layout.block.index()] {
                let label = self.block_labels[layout.block.index()];
                self.out.asm.starts(
                    faun_core::ir::FunctionId::at(function.source.index()),
                    label,
                );
                self.enter_function(function.source, entry);
                if self.opened[layout.block.index()] {
                    self.open_frame(function.source);
                }
            }
            self.emit_stores(layout.entry);
            for points in &layout.instructions {
                self.emit_instruction_setup(points)?;
                self.emit_late_transitions(points, Side::Before)?;
                self.emit_instruction(points)?;
                self.emit_late_transitions(points, Side::After)?;
                self.emit_stores(points.late);
            }
            self.emit_transitions(layout.terminator)?;
            self.emit_terminator(layout, block.terminator, next, entry)?;
        }
        if let Some(epilogue) = self.exit_epilogue {
            self.out.asm.bind(epilogue);
            self.out.forget_all();
            self.system.exit(&mut self.out);
        }
        self.system.finish(&mut self.out);
        self.out.asm.finish()
    }

    fn program_uses(&self) -> ProgramUses {
        let uses = |opcodes: &[Opcode]| {
            self.liveness.blocks.iter().any(|layout| {
                layout.instructions.iter().any(|points| {
                    opcodes.contains(&self.selected.instructions[points.instruction].opcode)
                })
            })
        };
        ProgramUses {
            arguments: uses(&[Opcode::ArgumentCount, Opcode::ArgumentVector]),
            clock: uses(&[Opcode::Clock]),
            recursion: self.can_recurse(),
            writes: uses(&[Opcode::Write, Opcode::WriteFd]),
        }
    }

    /// Only recursion makes the depth of calls depend on the program's input.
    fn can_recurse(&self) -> bool {
        let count = self.function_labels.len();
        let mut calls = vec![0usize; count];
        let mut callers = vec![Vec::new(); count];
        for block in &self.selected.blocks {
            for &id in &self.selected.order[block.instructions.range()] {
                let inst = self.selected.instructions[id];
                if let (Opcode::Call, Immediate::Function(callee)) = (inst.opcode, inst.immediate) {
                    calls[block.owner.index()] += 1;
                    callers[callee.index()].push(block.owner.index());
                }
            }
        }
        let mut leaves: Vec<usize> = (0..count).filter(|&at| calls[at] == 0).collect();
        let mut removed = 0;
        while let Some(leaf) = leaves.pop() {
            removed += 1;
            for &caller in &callers[leaf] {
                calls[caller] -= 1;
                if calls[caller] == 0 {
                    leaves.push(caller);
                }
            }
        }
        removed < count
    }

    fn enter_function(&mut self, function: FunctionId, entry: FunctionId) {
        if function == entry && self.argument_count_in_rbx {
            self.out.asm.load_stack(Reg::Rbx, self.start_stack_bytes);
        }
        if self.frame_pointers == FramePointers::Kept && function != entry {
            self.out.asm.push_reg(Reg::Rbp);
            self.out
                .asm
                .mov_reg(Reg::Rbp, Reg::Rsp, RegisterWidth::Word);
        }
    }

    /// These are the return address, and the caller's `rbp` where frames are
    /// chained.
    const fn words_above_frame(&self) -> u32 {
        match self.frame_pointers {
            FramePointers::Kept => 2,
            FramePointers::Omitted => 1,
        }
    }

    fn configure_program(&mut self, entry: FunctionId) {
        self.argument_count_in_rbx = self.liveness.blocks.iter().any(|layout| {
            self.selected.blocks[layout.block].owner != entry
                && layout.instructions.iter().any(|points| {
                    self.selected.instructions[points.instruction].opcode == Opcode::ArgumentCount
                })
        });
        let exits = self
            .selected
            .instructions
            .iter()
            .filter(|instruction| instruction.opcode == Opcode::Exit)
            .count();
        let returns = self
            .selected
            .blocks
            .iter()
            .filter(|block| {
                block.owner == entry && matches!(block.terminator, Terminator::Return { .. })
            })
            .count();
        self.exit_epilogue = (exits + returns > 1).then(|| self.out.asm.label());
        self.final_block = self.liveness.blocks.last().map(|layout| layout.block);
    }

    fn emit_instruction_setup(&mut self, points: &InstPoints) -> Result<(), String> {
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
        let owner = self.owner_at(points.early);
        let plan = parallel_copy::plan(&copies, self.copy_temporary(owner, &copies))?;
        self.emit_moves(plan.moves(), owner);
        Ok(())
    }

    fn emit_late_transitions(&mut self, points: &InstPoints, side: Side) -> Result<(), String> {
        let transitions = self.allocation.transitions_at(points.late);
        if transitions.is_empty() {
            return Ok(());
        }
        let copies: Vec<_> = transitions
            .iter()
            .filter(|transition| {
                is_transition_before_instruction(**transition) == (side == Side::Before)
            })
            .map(|transition| ParallelCopy::between(place(transition.from), place(transition.to)))
            .collect();
        let owner = self.owner_at(points.late);
        let plan = parallel_copy::plan(&copies, self.copy_temporary(owner, &copies))?;
        self.emit_moves(plan.moves(), owner);
        Ok(())
    }

    fn emit_transitions(&mut self, point: Point) -> Result<(), String> {
        let transitions = self.allocation.transitions_at(point);
        if transitions.is_empty() {
            return Ok(());
        }
        let copies: Vec<_> = transitions
            .iter()
            .map(|transition| ParallelCopy::between(place(transition.from), place(transition.to)))
            .collect();
        let owner = self.owner_at(point);
        let plan = parallel_copy::plan(&copies, self.copy_temporary(owner, &copies))?;
        self.emit_moves(plan.moves(), owner);
        Ok(())
    }

    fn block_at(&self, point: Point) -> BlockId {
        self.liveness.block_at(point)
    }

    fn owner_at(&self, point: Point) -> FunctionId {
        self.selected.blocks[self.block_at(point)].owner
    }

    fn significant_bits(&self, value: VReg) -> u16 {
        let width = self.selected.widths[value.index()];
        let Some(definition) = self.uses.definitions[value.index()] else {
            return width;
        };
        let definition = self.selected.instructions[definition];
        match definition.immediate {
            Immediate::Rotate { bits, .. } => bits,
            Immediate::Shift {
                direction: Direction::Down,
                by,
                ..
            } => {
                let moved = self.selected.operands[definition.operands.range()][0];
                width.min(self.selected.widths[moved.index()].saturating_sub(u16::from(by)))
            }
            _ => width,
        }
    }

    fn is_only_zero(&self, value: VReg) -> bool {
        self.uses.definitions[value.index()].is_some_and(|definition| {
            self.selected.instructions[definition].immediate == Immediate::Integer(0)
        }) && self.uses.operands[value.index()] == 1
    }

    /// Folding a constant pays only where few other readers in its block need
    /// the same number, since otherwise a register holding it costs less.
    fn is_unique_constant(&self, value: VReg) -> bool {
        let Some(definition_id) = self.uses.definitions[value.index()] else {
            return false;
        };
        let Immediate::Integer(integer) = self.selected.instructions[definition_id].immediate
        else {
            return false;
        };
        if self.uses.operands[value.index()] != 1 {
            return false;
        }
        let Some(block) = self.uses.blocks[definition_id.index()] else {
            return false;
        };
        let block = self.selected.blocks[block];
        let same_constants = self.selected.order[block.instructions.range()]
            .iter()
            .filter(|&&instruction| {
                let instruction = self.selected.instructions[instruction];
                instruction.opcode == Opcode::Constant
                    && instruction.immediate == Immediate::Integer(integer)
            })
            .count();
        // An immediate byte costs one byte more than a register operand, and
        // writing the register costs three, so three readers or fewer fold it.
        let most = if i8::try_from(integer.cast_signed()).is_ok() {
            3
        } else {
            1
        };
        same_constants <= most
    }

    fn compare(&mut self, op: Opcode, left: Operand, right: Operand, bits: u16) -> Condition {
        let Operand {
            value: left_value,
            reg: left,
        } = left;
        let Operand {
            value: right,
            reg: right_reg,
        } = right;
        if op == Opcode::Below
            && self.is_only_zero(left_value)
            && self.out.asm.fold_zero_below(left, right_reg, bits)
        {
            self.out.forget(left);
            return Condition::NotEqual;
        }
        let unique = self.is_unique_constant(right);
        if unique && op == Opcode::Below && self.out.asm.fold_below_sign_bit(left, right_reg, bits)
        {
            self.out.forget(right_reg);
            return Condition::NotSign;
        }
        if (unique || self.is_only_zero(right))
            && self
                .out
                .asm
                .fold_alu_immediate(Alu::Compare, left, right_reg, bits)
        {
            self.out.forget(right_reg);
            // Comparing for equality with zero is a test, and the instruction
            // that wrote the register may already have set the flags.
            if op == Opcode::Equal {
                self.out.asm.drop_zero_test(left, bits);
            }
        } else {
            self.out.asm.alu(Alu::Compare, left, right_reg, bits);
        }
        if op == Opcode::Equal {
            Condition::Equal
        } else {
            Condition::Below
        }
    }

    fn is_branch_only_result(&self, points: &InstPoints, result: VReg) -> bool {
        let block = self.selected.blocks[self.block_at(points.late)];
        let is_last = self.selected.order[block.instructions.range()]
            .last()
            .is_some_and(|&instruction| instruction == points.instruction);
        let is_condition =
            matches!(block.terminator, Terminator::Branch { condition, .. } if condition == result);
        let uses = self.uses.operands[result.index()] + self.uses.branches[result.index()];
        is_last && is_condition && uses == 1
    }

    /// A caller reuses one outgoing area for all its calls, and recursion gets
    /// a separate area in each activation.
    fn layout_frames(&self) -> Result<Vec<Frame>, String> {
        let mut frames = vec![Frame::default(); self.allocation.spill_slots.len()];
        let mut incoming = vec![0u32; frames.len()];
        for block in &self.selected.blocks {
            for &id in &self.selected.order[block.instructions.range()] {
                let inst = self.selected.instructions[id];
                let Immediate::Slot(slot) = inst.immediate else {
                    continue;
                };
                let count = slot.checked_add(1).ok_or("x86 call area is too large")?;
                let area = match inst.opcode {
                    Opcode::LoadOutgoing | Opcode::StoreOutgoing => {
                        &mut frames[block.owner.index()].outgoing
                    }
                    Opcode::LoadIncoming | Opcode::StoreIncoming => {
                        &mut incoming[block.owner.index()]
                    }
                    _ => unreachable!("a verified stack access"),
                };
                *area = (*area).max(count);
            }
        }
        for (owner, frame) in frames.iter_mut().enumerate() {
            let words = u64::from(frame.outgoing)
                + u64::from(self.allocation.spill_slots[owner])
                + u64::try_from(self.saved[owner].len()).expect("a few registers");
            // The return address and a chained frame pointer sit above the
            // local frame. The incoming area must fit too, not just the sub
            // rsp immediate.
            if (words + u64::from(self.words_above_frame()) + u64::from(incoming[owner])) * 8
                > i32::MAX.cast_unsigned().into()
            {
                return Err("x86 stack frame is too large".to_owned());
            }
            frame.words = u32::try_from(words).expect("a checked frame");
            frame.incoming = incoming[owner];
        }
        Ok(frames)
    }

    fn frame(&self, owner: FunctionId) -> u32 {
        self.frames[owner.index()].words
    }

    /// A jump leaves the caller's caller's frame where the target expects its
    /// caller's, so the target must read no arguments from it.
    fn can_tail_call(&self, label: Label) -> bool {
        self.function_labels
            .iter()
            .position(|&start| start == Some(label))
            .is_some_and(|function| self.frames[function].incoming == 0)
    }

    fn local_slot(&self, owner: FunctionId, slot: FrameSlot) -> FrameSlot {
        FrameSlot::at(self.frames[owner.index()].outgoing + slot.number())
    }

    fn close_frame(&mut self, owner: FunctionId) {
        self.keep_for_caller(owner, Keeping::Restore);
        let frame = self.frame(owner);
        if frame > 0 {
            self.out.asm.close_frame(frame);
        }
    }

    fn open_frame(&mut self, owner: FunctionId) {
        let frame = self.frame(owner);
        if frame > 0 {
            self.out.asm.open_frame(frame);
        }
        self.keep_for_caller(owner, Keeping::Save);
    }

    /// Opening the frame only where needed lets an early return that touches
    /// nothing skip saving callee-saved registers and making room it never
    /// uses.
    fn open_blocks(&self, entry: FunctionId) -> Vec<bool> {
        let blocks = &self.liveness.blocks;
        let needs = self.needing_frame(entry);
        let mut free: Vec<bool> = needs.iter().map(|&needed| !needed).collect();
        let mut changed = true;
        while changed {
            changed = false;
            for layout in blocks.iter().rev() {
                let at = layout.block.index();
                if free[at]
                    && successors(self.selected.blocks[layout.block].terminator)
                        .into_iter()
                        .flatten()
                        .any(|target| !free[target.index()])
                {
                    free[at] = false;
                    changed = true;
                }
            }
        }
        let mut opened = needs;
        let mut pending: Vec<_> = (0..opened.len()).filter(|&at| opened[at]).collect();
        while let Some(at) = pending.pop() {
            for target in successors(self.selected.blocks[BlockId::at(at)].terminator)
                .into_iter()
                .flatten()
            {
                if !opened[target.index()] && !free[target.index()] {
                    opened[target.index()] = true;
                    pending.push(target.index());
                }
            }
        }
        opened
    }

    fn needing_frame(&self, entry: FunctionId) -> Vec<bool> {
        let touching = self.points_touching_frame();
        let mut needs = vec![false; self.selected.blocks.len()];
        for layout in &self.liveness.blocks {
            let block = self.selected.blocks[layout.block];
            let (first, last) = (layout.entry.index(), layout.terminator.index());
            needs[layout.block.index()] = block.owner == entry
                || self.frame(block.owner) == 0
                || touching[last + 1] > touching[first]
                || self.selected.order[block.instructions.range()]
                    .iter()
                    .any(|&id| self.selected.instructions[id].opcode.is_call_area_access())
                || successors(block.terminator)
                    .into_iter()
                    .flatten()
                    .any(|target| self.has_frame_moves(layout.block, target));
        }
        needs
    }

    fn points_touching_frame(&self) -> Vec<u32> {
        let points = self
            .liveness
            .blocks
            .last()
            .map_or(0, |layout| layout.terminator.index() + 1);
        let mut before = vec![0u32; points + 1];
        for at in 0..points {
            let point = Point::at(at).expect("a point");
            let occupied = self.allocation.occupied(point);
            let live = self.allocation.has_spill_at(point)
                || CALLEE_SAVED.iter().any(|&reg| occupied.contains(reg));
            let stored = self.allocation.stores_at(point).next().is_some();
            before[at + 1] = before[at] + u32::from(live || stored);
        }
        before
    }

    fn has_frame_moves(&self, from: BlockId, target: BlockId) -> bool {
        self.edge_moves(from, target).is_ok_and(|moves| {
            moves.iter().any(|movement| {
                let CopySource::Place(source) = movement.source();
                matches!(source, Place::Frame(_))
                    || matches!(movement.destination(), Place::Frame(_))
            })
        })
    }

    fn keep_for_caller(&mut self, owner: FunctionId, keeping: Keeping) {
        let first = self.spill_slots(owner);
        let saved = self.saved.get(owner.index()).cloned().unwrap_or_default();
        for (at, reg) in (first..).zip(saved) {
            match keeping {
                Keeping::Save => {
                    self.out
                        .asm
                        .store_slot(reg, self.local_slot(owner, FrameSlot::at(at)));
                }
                Keeping::Restore => {
                    self.out
                        .asm
                        .load_slot(reg, self.local_slot(owner, FrameSlot::at(at)));
                    self.out.forget(reg);
                }
            }
        }
    }

    /// The entry saves no registers because it never returns.
    fn kept_for_callers(&self, entry: FunctionId) -> Vec<Vec<Reg>> {
        let functions = self.allocation.spill_slots.len();
        let mut used = vec![faun_regalloc::RegSet::EMPTY; functions];
        for layout in &self.liveness.blocks {
            let owner = self.selected.blocks[layout.block].owner.index();
            for at in layout.entry.index()..=layout.terminator.index() {
                let point = Point::at(at).expect("a point");
                used[owner] = used[owner].union(self.allocation.occupied(point));
            }
        }
        (0..functions)
            .map(|owner| {
                if owner == entry.index() {
                    return Vec::new();
                }
                CALLEE_SAVED
                    .into_iter()
                    .filter(|&reg| used[owner].contains(reg))
                    .collect()
            })
            .collect()
    }

    fn spill_slots(&self, owner: FunctionId) -> u32 {
        self.allocation.spill_slots[owner.index()]
    }

    fn copy_temporary(&self, owner: FunctionId, copies: &[ParallelCopy]) -> Option<Place> {
        match parallel_copy::temporary(copies, Some(COPY_SCRATCH)) {
            Place::Frame(_) if self.spill_slots(owner) == 0 => None,
            temporary => Some(temporary),
        }
    }

    fn emit_stores(&mut self, point: Point) {
        let stores: Vec<_> = self.allocation.stores_at(point).collect();
        if stores.is_empty() {
            return;
        }
        let owner = self.owner_at(point);
        for (reg, SpillSlot(slot)) in stores {
            self.out
                .asm
                .store_slot(reg, self.local_slot(owner, FrameSlot::at(slot)));
        }
    }

    fn emit_moves(&mut self, moves: &[CopyMove], owner: FunctionId) {
        self.emit_moves_keeping(moves, owner);
    }

    /// The allocation keeps only the moves into memory that write something a
    /// slot does not already hold.
    fn emit_moves_keeping(&mut self, moves: &[CopyMove], owner: FunctionId) {
        let mut at = 0;
        while at < moves.len() {
            if let Some(swapped) = exchanged_cycle(&moves[at..]) {
                for pair in swapped.windows(2) {
                    self.out.asm.exchange(pair[0], pair[1]);
                    self.out.known.swap(pair[0].index(), pair[1].index());
                }
                self.out.forget(COPY_SCRATCH);
                at += swapped.len() + 1;
                continue;
            }
            let movement = &moves[at];
            at += 1;
            let CopySource::Place(source) = movement.source();
            match (source, movement.destination()) {
                (Place::Register(src), Place::Register(dst)) if src != dst => {
                    self.out.mov_reg(dst, src, RegisterWidth::Word);
                }
                (Place::Frame(src), Place::Register(dst)) => {
                    self.out.asm.load_slot(dst, self.local_slot(owner, src));
                    self.out.forget(dst);
                }
                (Place::Register(src), Place::Frame(dst)) => {
                    self.out.asm.store_slot(src, self.local_slot(owner, dst));
                }
                (Place::Frame(src), Place::Frame(dst)) if src != dst => {
                    self.out
                        .asm
                        .load_slot(COPY_SCRATCH, self.local_slot(owner, src));
                    self.out.forget(COPY_SCRATCH);
                    self.out
                        .asm
                        .store_slot(COPY_SCRATCH, self.local_slot(owner, dst));
                }
                _ => {}
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one verified expansion per selected x86 opcode"
    )]
    fn emit_instruction(&mut self, points: &InstPoints) -> Result<(), String> {
        let inst = self.selected.instructions[points.instruction];
        let uses = &self.allocation.operands[inst.operands.range()];
        let reg = |at: usize| match uses[at] {
            Location::Register(reg) => Ok(reg),
            Location::Spill(_) => Err("x86 allocated instruction operand is spilled".to_owned()),
        };
        let result_reg = self.allocation.results[points.instruction.index()]
            .map(|location| match location {
                Location::Register(reg) => Ok(reg),
                Location::Spill(_) => Err("x86 allocated instruction result is spilled".to_owned()),
            })
            .transpose()?;
        let result =
            || result_reg.ok_or_else(|| "x86 instruction has no result register".to_owned());
        if !matches!(inst.opcode, Opcode::Constant | Opcode::DataAddress)
            && let Some(reg) = result_reg
        {
            self.out.forget(reg);
        }
        match (inst.opcode, inst.immediate) {
            (Opcode::Constant, Immediate::Integer(value)) => {
                // A constant that its one reader may fold is written afresh,
                // so the reader can fold it back, rather than copied from a
                // register that already holds it.
                let alone = inst
                    .result
                    .is_some_and(|result| self.is_unique_constant(result));
                if alone {
                    let dst = result()?;
                    if self.out.known[dst.index()] != Some(Known::Integer(value)) {
                        materialize(&mut self.out.asm, dst, value);
                        self.out.known[dst.index()] = Some(Known::Integer(value));
                    }
                } else {
                    self.out.materialize(result()?, value);
                }
            }
            (Opcode::DataAddress, Immediate::Data(data)) => {
                self.out.load_data_address(result()?, data);
            }
            (Opcode::Add, Immediate::Bits(bits)) if bits > 32 => {
                let source = self.selected.operands[inst.operands.range()][1];
                let (left, right, dst) = (reg(0)?, reg(1)?, result()?);
                if dst == left {
                    if self.is_unique_constant(source)
                        && self.out.asm.fold_alu_immediate(Alu::Add, dst, right, 64)
                    {
                        self.out.forget(right);
                    } else {
                        self.out.asm.alu(Alu::Add, dst, right, 64);
                    }
                } else if self.is_unique_constant(source)
                    && self.out.asm.fold_add3(dst, left, right)
                {
                    // The folded constant displaces the other operand, even
                    // where the constant was written to the destination.
                    self.out.forget(right);
                } else if dst == right {
                    self.out.asm.alu(Alu::Add, dst, left, 64);
                } else {
                    self.out.asm.add3(dst, left, Some(right), 0);
                }
            }
            (
                Opcode::Add | Opcode::Subtract | Opcode::And | Opcode::Or | Opcode::Xor,
                Immediate::Bits(bits),
            ) => {
                let op = match inst.opcode {
                    Opcode::Add => Alu::Add,
                    Opcode::Subtract => Alu::Subtract,
                    Opcode::And => Alu::And,
                    Opcode::Or => Alu::Or,
                    _ => Alu::Xor,
                };
                let source = self.selected.operands[inst.operands.range()][1];
                let source_reg = reg(1)?;
                if self.is_unique_constant(source)
                    && self
                        .out
                        .asm
                        .fold_alu_immediate(op, result()?, source_reg, bits)
                {
                    self.out.forget(source_reg);
                } else {
                    self.out.asm.alu(op, result()?, source_reg, bits);
                }
            }
            (Opcode::Monus, Immediate::Bits(bits)) => {
                let source = self.selected.operands[inst.operands.range()][1];
                let source_reg = reg(1)?;
                if self.is_unique_constant(source)
                    && self
                        .out
                        .asm
                        .fold_alu_immediate(Alu::Subtract, result()?, source_reg, bits)
                {
                    self.out.forget(source_reg);
                } else {
                    self.out.asm.alu(Alu::Subtract, result()?, source_reg, bits);
                }
                // If nothing was borrowed, the difference is the result.
                let kept = self.out.asm.label();
                self.out.asm.jump_if(Condition::NotBelow, kept);
                self.out.asm.xor_self(result()?);
                self.out.asm.bind(kept);
            }
            (Opcode::CountBits, Immediate::Count(count)) => {
                self.count_bits(count, result()?, reg(0)?);
            }
            (Opcode::ShiftUp | Opcode::ShiftDown, Immediate::Bits(_)) => {
                let direction = if inst.opcode == Opcode::ShiftUp {
                    ShiftDirection::Left
                } else {
                    ShiftDirection::Right
                };
                self.out.asm.shift_by_count(direction, result()?);
            }
            (Opcode::RotateLeft, Immediate::Rotate { bits, by }) => {
                self.out.asm.rotate_left(result()?, bits, by);
            }
            (Opcode::Multiply, Immediate::Bits(bits)) => {
                let source = self.selected.operands[inst.operands.range()][1];
                let source_reg = reg(1)?;
                if self.is_unique_constant(source)
                    && self
                        .out
                        .asm
                        .fold_multiply_immediate(result()?, source_reg, bits)
                {
                    self.out.forget(source_reg);
                } else {
                    self.out.asm.multiply(result()?, source_reg);
                }
            }
            (Opcode::Float, Immediate::Float(float)) => {
                let right = if float.operation.arity() == 2 {
                    Some(reg(1)?)
                } else {
                    None
                };
                self.out.asm.float(float, result()?, reg(0)?, right);
            }
            // `mul rcx` reads its operands from `rax` and `rcx`, and the high
            // word, in `rdx`, is the result.
            (Opcode::MultiplyHigh, Immediate::Bits(_)) => {
                self.out.asm.multiply_wide();
                self.out.forget(Reg::Rax);
                self.out.forget(Reg::Rdx);
            }
            (Opcode::Divide | Opcode::Modulo, Immediate::Bits(_)) => {
                let operands = &self.selected.operands[inst.operands.range()];
                let division = if inst.opcode == Opcode::Modulo {
                    Division::Remainder
                } else {
                    Division::Quotient
                };
                self.emit_division(division, operands[0], operands[1]);
            }
            (Opcode::Equal | Opcode::Below | Opcode::FloatNotAbove, Immediate::Bits(bits)) => {
                let condition = if inst.opcode == Opcode::FloatNotAbove {
                    self.out.asm.float_compare(reg(0)?, reg(1)?, bits);
                    Condition::NotAbove
                } else {
                    let operands = &self.selected.operands[inst.operands.range()];
                    let compared = Operand {
                        value: operands[0],
                        reg: reg(0)?,
                    };
                    let source = Operand {
                        value: operands[1],
                        reg: reg(1)?,
                    };
                    self.compare(inst.opcode, compared, source, bits)
                };
                let result = result()?;
                if self.is_branch_only_result(points, inst.result.expect("a compared result")) {
                    self.pending_condition =
                        Some((inst.result.expect("a compared result"), condition));
                } else {
                    self.out.asm.set_if(condition, result);
                }
            }
            // A second operand is an index, and the address is the sum.
            (
                Opcode::Load,
                Immediate::Memory {
                    width,
                    offset,
                    scale,
                },
            ) if self.selected.operands[inst.operands.range()].len() == 2 => {
                self.out.asm.load_indexed(
                    memory_width(width),
                    result()?,
                    IndexedAddress {
                        base: reg(0)?,
                        index: reg(1)?,
                        scale,
                    },
                    displacement(offset)?,
                );
            }
            (Opcode::Load, Immediate::Memory { width, offset, .. }) => self.out.asm.load(
                memory_width(width),
                result()?,
                reg(0)?,
                displacement(offset)?,
            ),
            (
                Opcode::Store,
                Immediate::Memory {
                    width,
                    offset,
                    scale,
                },
            ) => {
                // A third operand is an index, and the address is the sum.
                let operands = &self.selected.operands[inst.operands.range()];
                let index = if operands.len() == 3 {
                    Some(reg(2)?)
                } else {
                    None
                };
                self.emit_store(
                    memory_width(width),
                    Operand {
                        value: operands[1],
                        reg: reg(1)?,
                    },
                    Address {
                        base: reg(0)?,
                        index,
                        scale,
                    },
                    displacement(offset)?,
                );
            }
            (
                Opcode::LoadIncoming
                | Opcode::LoadOutgoing
                | Opcode::StoreIncoming
                | Opcode::StoreOutgoing,
                Immediate::Slot(slot),
            ) => {
                let owner = self.owner_at(points.late);
                let incoming = matches!(inst.opcode, Opcode::LoadIncoming | Opcode::StoreIncoming);
                let slot = FrameSlot::at(
                    slot + if incoming {
                        self.frame(owner) + self.words_above_frame()
                    } else {
                        0
                    },
                );
                if matches!(inst.opcode, Opcode::LoadIncoming | Opcode::LoadOutgoing) {
                    self.out.asm.load_slot(result()?, slot);
                } else {
                    self.out.asm.store_slot(reg(0)?, slot);
                }
            }
            // A conversion that drops no bits, and a value a call left in a
            // register, are already where they are read.
            (Opcode::Convert, Immediate::None) | (Opcode::CallResult, Immediate::Integer(_)) => {}
            (Opcode::Convert, Immediate::Bits(bits)) => {
                let input = self.selected.operands[inst.operands.range()][0];
                if bits < self.significant_bits(input) {
                    self.out.asm.narrow(result()?, bits);
                }
            }
            (
                Opcode::Shift,
                Immediate::Shift {
                    direction,
                    by,
                    bits,
                },
            ) => self.out.asm.shift(
                match direction {
                    Direction::Up => ShiftDirection::Left,
                    Direction::Down => ShiftDirection::Right,
                },
                result()?,
                by,
                bits,
            ),
            (Opcode::Call, Immediate::Function(function)) => {
                let target = self
                    .function_labels
                    .get(function.index())
                    .and_then(|label| *label)
                    .ok_or_else(|| format!("x86 call has no body for {function:?}"))?;
                self.out.asm.call(target);
                self.out.forget_all();
            }
            (Opcode::Exit, Immediate::None) => {
                self.out.asm.omit_redundant_exit_narrow();
                if let Some(epilogue) = self.exit_epilogue {
                    if Some(self.block_at(points.late)) != self.final_block {
                        self.out.asm.jump(epilogue);
                    }
                } else {
                    self.system.exit(&mut self.out);
                    self.out.forget_all();
                }
            }
            (Opcode::Digits, Immediate::Run(run)) => {
                crate::runs::emit(&mut self.out.asm, run);
                self.out.forget_all();
            }
            (Opcode::ArgumentCount, Immediate::None) => {
                let dst = result()?;
                if self.argument_count_in_rbx {
                    self.out.mov_reg(dst, Reg::Rbx, RegisterWidth::Word);
                } else {
                    let owner = self.owner_at(points.late);
                    let displacement = self
                        .frame(owner)
                        .checked_mul(8)
                        .and_then(|bytes| bytes.checked_add(self.start_stack_bytes))
                        .ok_or_else(|| "x86 entry frame displacement overflows".to_owned())?;
                    self.out.asm.load_stack(dst, displacement);
                    self.out.forget(dst);
                }
            }
            (Opcode::ArgumentVector, Immediate::None) => {
                // The count lies just above the entry's frame and what the
                // start left, and the argument addresses lie just above it.
                let dst = result()?;
                let owner = self.owner_at(points.late);
                let displacement = self
                    .frame(owner)
                    .checked_mul(8)
                    .and_then(|bytes| bytes.checked_add(self.start_stack_bytes + 8))
                    .ok_or_else(|| "x86 entry frame displacement overflows".to_owned())?;
                self.out.mov_reg(dst, Reg::Rsp, RegisterWidth::Word);
                self.out.materialize(Reg::Rcx, u64::from(displacement));
                self.out.asm.alu(Alu::Add, dst, Reg::Rcx, 64);
                self.out.forget(dst);
            }
            (opcode, immediate) => {
                let operation = match (opcode, immediate) {
                    (Opcode::Write, Immediate::None) => Operation::Write,
                    (Opcode::WriteFd, Immediate::None) => Operation::WriteFd,
                    (Opcode::ReadFd, Immediate::None) => Operation::ReadFd,
                    (Opcode::CloseFd, Immediate::None) => Operation::CloseFd,
                    (Opcode::OpenAt, Immediate::None) => Operation::OpenAt {
                        length: reg(1)?,
                        flags: reg(2)?,
                        mode: reg(3)?,
                    },
                    (Opcode::Random, Immediate::None) => Operation::Random,
                    (Opcode::Clock, Immediate::None) => Operation::Clock,
                    (Opcode::Sleep, Immediate::None) => Operation::Sleep,
                    (Opcode::Grow, Immediate::None) => Operation::Grow,
                    (Opcode::ReadByte, Immediate::None) => Operation::ReadByte,
                    (Opcode::EpollWait, Immediate::None) => Operation::EpollWait,
                    (Opcode::Syscall, Immediate::Integer(number)) => Operation::Numbered(number),
                    _ => {
                        return Err("x86 selected opcode has an invalid late expansion".to_owned());
                    }
                };
                self.system.perform(operation, &mut self.out);
                if let Some(dst) = result_reg {
                    self.out.forget(dst);
                }
            }
        }
        Ok(())
    }

    /// Expects `src` to be zero above its width; `dst` may be `src`.
    ///
    /// A bit scan of zero sets the zero flag and leaves its destination
    /// undefined, so a jump skips the result for zero.
    fn count_bits(&mut self, count: barb::BitCount, dst: Reg, src: Reg) {
        let width = if count.bits > 32 {
            RegisterWidth::Word
        } else {
            RegisterWidth::Low32
        };
        let bits = u32::from(count.bits);
        match count.count {
            barb::Count::Ones => self.out.asm.pop_count(dst, src, width),
            barb::Count::TrailingZeros => {
                self.out
                    .asm
                    .bit_scan(ScanDirection::Forward, dst, src, width);
                let found = self.out.asm.label();
                self.out.asm.jump_if(Condition::NotEqual, found);
                self.out.asm.mov_imm32(dst, bits);
                self.out.asm.bind(found);
            }
            // The highest set bit's index is below the width, so subtracting
            // it from one less than the width flips its bits. For zero, the
            // code loads the value that the same flip maps to the width.
            barb::Count::LeadingZeros => {
                self.out
                    .asm
                    .bit_scan(ScanDirection::Reverse, dst, src, width);
                let found = self.out.asm.label();
                self.out.asm.jump_if(Condition::NotEqual, found);
                self.out.asm.mov_imm32(dst, 2 * bits - 1);
                self.out.asm.bind(found);
                self.out.asm.alu_immediate(
                    Alu::Xor,
                    dst,
                    i32::try_from(bits - 1).expect("a width below 2^31"),
                    32,
                );
            }
        }
    }

    fn emit_store(
        &mut self,
        width: MemoryWidth,
        value: Operand,
        address: Address,
        displacement: i32,
    ) {
        let Operand { value, reg: src } = value;
        if self.is_unique_constant(value)
            && self
                .out
                .asm
                .fold_store_immediate(width, src, address, displacement)
        {
            self.out.forget(src);
            return;
        }
        let Address { base, index, scale } = address;
        match index {
            Some(index) => self.out.asm.store_indexed(
                width,
                src,
                IndexedAddress { base, index, scale },
                displacement,
            ),
            None => self.out.asm.store(width, src, base, displacement),
        }
    }

    fn emit_division(&mut self, division: Division, dividend: VReg, divisor: VReg) {
        // DIV must see the full operands even if only a narrow result is used.
        let bits = self
            .significant_bits(dividend)
            .max(self.significant_bits(divisor));
        let width = if bits <= 32 {
            RegisterWidth::Low32
        } else {
            RegisterWidth::Word
        };
        let nonzero = self.uses.definitions[divisor.index()].is_some_and(|id| {
            matches!(self.selected.instructions[id].immediate, Immediate::Integer(n) if n != 0)
        });
        let guard = if nonzero {
            None
        } else {
            let zero = self.out.asm.label();
            let end = self.out.asm.label();
            self.out.asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, bits);
            self.out.asm.jump_if(Condition::Equal, zero);
            Some((zero, end))
        };
        self.out.asm.xor_self(Reg::Rdx);
        self.out.asm.divide(width);
        if division == Division::Remainder {
            self.out.asm.mov_reg(Reg::Rax, Reg::Rdx, width);
        }
        if let Some((zero, end)) = guard {
            self.out.asm.jump(end);
            self.out.asm.bind(zero);
            if division == Division::Quotient {
                self.out.asm.xor_self(Reg::Rax);
            }
            self.out.asm.bind(end);
        }
        self.out.forget(Reg::Rax);
        self.out.forget(Reg::Rdx);
    }

    #[expect(
        clippy::too_many_lines,
        reason = "each CFG exit form emits its edge transfers and control operation"
    )]
    fn emit_terminator(
        &mut self,
        layout: &BlockPoints,
        terminator: Terminator,
        next: Option<BlockId>,
        entry: FunctionId,
    ) -> Result<(), String> {
        match terminator {
            Terminator::Jump { target, .. } => {
                self.emit_edge(layout.block, target)?;
                if Some(target) != next {
                    self.out.asm.jump(self.block_labels[target.index()]);
                }
            }
            Terminator::Branch {
                condition,
                then_target,
                else_target,
                ..
            } => {
                let (when_true, when_false) = if let Some((pending, condition_code)) =
                    self.pending_condition.take()
                    && pending == condition
                {
                    (condition_code, condition_code.inverse())
                } else {
                    let condition = match self.allocation.conditions[layout.block.index()]
                        .ok_or_else(|| {
                            format!("x86 branch on v{} has no condition", condition.index())
                        })? {
                        Location::Register(reg) => reg,
                        Location::Spill(_) => {
                            return Err("x86 branch condition is spilled".to_owned());
                        }
                    };
                    if let Some(set) = self.out.asm.nonzero_by_flags(condition) {
                        (set, set.inverse())
                    } else {
                        self.out.asm.alu(Alu::Test, condition, condition, 64);
                        (Condition::NotEqual, Condition::Equal)
                    }
                };
                let edges_are_empty = self.edge_is_empty(layout.block, then_target)?
                    && self.edge_is_empty(layout.block, else_target)?;
                if Some(then_target) == next && edges_are_empty {
                    self.out
                        .asm
                        .jump_if(when_false, self.block_labels[else_target.index()]);
                } else if Some(else_target) == next && edges_are_empty {
                    self.out
                        .asm
                        .jump_if(when_true, self.block_labels[then_target.index()]);
                } else if Some(then_target) == next {
                    let then_path = self.out.asm.label();
                    self.out.asm.jump_if(when_true, then_path);
                    self.emit_edge(layout.block, else_target)?;
                    self.out.asm.jump(self.block_labels[else_target.index()]);
                    self.out.asm.bind(then_path);
                    self.emit_edge(layout.block, then_target)?;
                } else if Some(else_target) == next {
                    let else_path = self.out.asm.label();
                    self.out.asm.jump_if(when_false, else_path);
                    self.emit_edge(layout.block, then_target)?;
                    self.out.asm.jump(self.block_labels[then_target.index()]);
                    self.out.asm.bind(else_path);
                    self.emit_edge(layout.block, else_target)?;
                } else {
                    let otherwise = self.out.asm.label();
                    self.out.asm.jump_if(when_false, otherwise);
                    self.emit_edge(layout.block, then_target)?;
                    self.out.asm.jump(self.block_labels[then_target.index()]);
                    self.out.asm.bind(otherwise);
                    self.emit_edge(layout.block, else_target)?;
                    self.out.asm.jump(self.block_labels[else_target.index()]);
                }
            }
            Terminator::Return { values, .. } => {
                let owner = self.selected.blocks[layout.block].owner;
                if owner == entry {
                    if values.is_empty() {
                        self.out.materialize(Reg::Rdi, 0);
                    } else {
                        self.out.asm.omit_redundant_exit_narrow();
                    }
                    if let Some(epilogue) = self.exit_epilogue {
                        if Some(layout.block) != self.final_block {
                            self.out.asm.jump(epilogue);
                        }
                    } else {
                        self.system.exit(&mut self.out);
                    }
                } else {
                    // A last call whose result is the return value can be a
                    // jump once the frame is closed, because the callee then
                    // returns to this function's caller.
                    let tail = self
                        .out
                        .asm
                        .last_call()
                        .filter(|&callee| self.can_tail_call(callee));
                    if tail.is_some() {
                        self.out.asm.remove_last_call();
                    }
                    if self.opened[layout.block.index()] {
                        self.close_frame(owner);
                    }
                    if self.frame_pointers == FramePointers::Kept {
                        self.out.asm.pop(Reg::Rbp);
                    }
                    match tail {
                        Some(callee) => self.out.asm.jump(callee),
                        None => self.out.asm.ret(),
                    }
                }
            }
            Terminator::Halt => {}
        }
        Ok(())
    }

    fn edge_moves(&self, from: BlockId, target: BlockId) -> Result<&[CopyMove], String> {
        let edges = &self.allocation.edge_moves;
        edges[edges.partition_point(|edge| edge.from < from)..]
            .iter()
            .take_while(|edge| edge.from == from)
            .find(|edge| edge.target == target)
            .map(|edge| edge.moves.as_slice())
            .ok_or_else(|| {
                format!(
                    "x86 b{} has no move plan to b{}",
                    from.index(),
                    target.index()
                )
            })
    }

    fn edge_is_empty(&self, from: BlockId, target: BlockId) -> Result<bool, String> {
        Ok(self.edge_moves(from, target)?.is_empty()
            && self.opened[from.index()] == self.opened[target.index()])
    }

    fn is_frame_opening(&self, from: BlockId, target: BlockId) -> bool {
        !self.opened[from.index()] && self.opened[target.index()]
    }

    fn emit_edge(&mut self, from: BlockId, target: BlockId) -> Result<(), String> {
        if self.is_frame_opening(from, target) {
            self.open_frame(self.selected.blocks[from].owner);
        }
        let moves = self.edge_moves(from, target)?.to_vec();
        let owner = self.selected.blocks[from].owner;
        self.emit_moves_keeping(&moves, owner);
        if self.opened[from.index()] && !self.opened[target.index()] {
            self.close_frame(owner);
        }
        Ok(())
    }
}

const fn successors(terminator: Terminator) -> [Option<BlockId>; 2] {
    match terminator {
        Terminator::Jump { target, .. } => [Some(target), None],
        Terminator::Branch {
            then_target,
            else_target,
            ..
        } => [Some(then_target), Some(else_target)],
        Terminator::Return { .. } | Terminator::Halt => [None, None],
    }
}

/// A value moves out of a register before the instruction may write it.
///
/// A value comes back from memory only after the instruction.
const fn is_transition_before_instruction(transition: Transition) -> bool {
    matches!(transition.from, Location::Register(_))
}

const fn memory_width(width: Width) -> MemoryWidth {
    match width {
        Width::Byte => MemoryWidth::Byte,
        Width::Bits16 => MemoryWidth::Bits16,
        Width::Bits32 => MemoryWidth::Bits32,
        Width::Word => MemoryWidth::Word,
    }
}

fn displacement(offset: Offset) -> Result<i32, String> {
    match offset {
        Offset::Bytes(bytes) => Ok(bytes),
        Offset::Words(words) => words
            .checked_mul(8)
            .ok_or_else(|| "x86 memory displacement overflows 32 bits".to_owned()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn planned(copies: &[(Place, Place)]) -> Vec<CopyMove> {
        let copies: Vec<_> = copies
            .iter()
            .map(|&(from, to)| ParallelCopy::between(from, to))
            .collect();
        let temporary = parallel_copy::temporary(&copies, Some(COPY_SCRATCH));
        parallel_copy::plan(&copies, Some(temporary))
            .unwrap()
            .moves()
            .to_vec()
    }

    #[test]
    fn register_cycle_becomes_swaps() {
        let reg = Place::Register;
        let two = planned(&[
            (reg(Reg::Rax), reg(Reg::R14)),
            (reg(Reg::R14), reg(Reg::Rax)),
        ]);
        // Moving a cycle takes one more move than it has registers, through
        // the scratch register.
        assert_eq!(two.len(), 3);
        let swapped = exchanged_cycle(&two).unwrap();
        assert_eq!(swapped.len(), 2);
        assert!(swapped.contains(&Reg::Rax) && swapped.contains(&Reg::R14));
        let three = planned(&[
            (reg(Reg::Rax), reg(Reg::Rcx)),
            (reg(Reg::Rcx), reg(Reg::Rdx)),
            (reg(Reg::Rdx), reg(Reg::Rax)),
        ]);
        assert_eq!(exchanged_cycle(&three).map(|cycle| cycle.len()), Some(3));
        // Swapping each register with the next, from the first, leaves each
        // register with the value the cycle moves into it.
        let cycle = exchanged_cycle(&three).unwrap();
        let regs = [Reg::Rax, Reg::Rcx, Reg::Rdx];
        let at = |reg| regs.iter().position(|&listed| listed == reg).unwrap();
        let mut contents = regs;
        for pair in cycle.windows(2) {
            contents.swap(at(pair[0]), at(pair[1]));
        }
        assert_eq!(contents[at(Reg::Rcx)], Reg::Rax);
        assert_eq!(contents[at(Reg::Rdx)], Reg::Rcx);
        assert_eq!(contents[at(Reg::Rax)], Reg::Rdx);
        let chain = planned(&[(reg(Reg::Rax), reg(Reg::Rcx))]);
        assert_eq!(exchanged_cycle(&chain), None);
    }
}
