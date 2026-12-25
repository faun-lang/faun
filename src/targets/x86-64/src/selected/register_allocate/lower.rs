//! Lowering from verified split allocation to symbolic x86 instructions.
//!
//! This is the only producer of `machine::Allocated`. Every late pseudo
//! expansion is verified before encoding.

mod totals;

use super::{Allocation, BlockPoints, InstPoints, Liveness, Location, Point};
use crate::Options;
use crate::emitter::{Emitter, Known, Runs, materialize};
use crate::linux::child;
use crate::machine::{
    Address, Against, Allocated, Alu, Assembler, Condition, FrameSlot, IndexedAddress, Label,
    MemoryWidth, Packed, Reg, RegisterWidth, ScanDirection, ShiftDirection, Words,
};
use crate::selected::{
    BlockId, Extra, FramePointers, Immediate, Opcode, Selected, Terminator, VReg, X86, lanes,
};
use crate::system::ProgramUses;
use crate::system::{FMA, Raw, System};
use faun_machine::ir::byte_lanes::{Chunk, Goal, Step};
use faun_machine::ir::{Direction, Line, Offset, Program, Width};
use faun_regalloc::lowering::{Assigned, Side, Uses};
use faun_regalloc::parallel_copy::{self, MovePlan};
use faun_regalloc::registers::SpillSlot;
use faun_regalloc::selection::{Lends, Machine as _};
use faun_regalloc::{FrameOrder, FunctionId};

type Place = parallel_copy::Place<Reg>;
type Move = parallel_copy::Move<Reg>;

pub(super) const COPY_SCRATCH: Reg = Reg::R11;

/// Swapping a cycle of moves broken through [`COPY_SCRATCH`] takes one
/// instruction a register, where moving took one more, and two more for the
/// save.
fn exchanged_cycle(moves: &[Move]) -> Option<Vec<Reg>> {
    let register = |place| match place {
        Place::Register(reg) if !reg.is_xmm() && reg != COPY_SCRATCH => Some(reg),
        _ => None,
    };
    let first = moves.first()?;
    if first.destination != Place::Register(COPY_SCRATCH) {
        return None;
    }
    let mut cycle = vec![register(first.source)?];
    for movement in &moves[1..] {
        let last = *cycle.last()?;
        if movement.destination != Place::Register(last) {
            return None;
        }
        if movement.source == Place::Register(COPY_SCRATCH) {
            return (cycle.len() > 1).then_some(cycle);
        }
        let next = register(movement.source)?;
        if cycle.contains(&next) {
            return None;
        }
        cycle.push(next);
    }
    None
}
const EXIT: Opcode = Opcode::Target(Extra::Raw(Raw::Exit));

/// A function of Windows may use the 32 bytes above its return address.
const WINDOWS_SHADOW: i32 = 32;

pub(crate) const CALLEE_SAVED: [Reg; 6] =
    [Reg::Rbx, Reg::R12, Reg::R13, Reg::R14, Reg::R15, Reg::Rbp];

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

/// An operand of a comparison.
#[derive(Clone, Copy, Debug)]
struct Compared {
    value: VReg,
    reg: Reg,
    /// Whether nothing reads the register after the comparison.
    last: bool,
}

/// Selected code, its allocation, and the order its blocks are written in.
#[derive(Clone, Copy)]
pub(super) struct Assignment<'a> {
    pub(super) chunks: &'a [Chunk],
    pub(super) source: &'a Program,
    /// Whether each division of the source divides by a number that cannot
    /// be zero there, indexed by the value it writes.
    pub(super) nonzero_divisors: &'a [bool],
    pub(super) selected: &'a Selected,
    pub(super) liveness: &'a Liveness,
    pub(super) allocation: &'a Allocation,
    pub(super) order: &'a [BlockId],
}

pub(super) fn lower(
    assignment: Assignment<'_>,
    entry: FunctionId,
    options: Options,
    system: &mut dyn System,
) -> Result<Allocated, String> {
    let mut lowering = Lowering::new(assignment, entry, system);
    lowering.frame_pointers = options.frame_pointers;
    lowering.level = options.level;
    lowering.run(entry)
}

struct Lowering<'a> {
    chunks: &'a [Chunk],
    nonzero_divisors: &'a [bool],
    source: &'a Program,
    entry: FunctionId,
    selected: &'a Selected,
    liveness: &'a Liveness,
    allocation: &'a Allocation,
    order: &'a [BlockId],
    code: Assigned<'a, Extra, Reg>,
    out: Emitter,
    system: &'a mut dyn System,
    block_labels: Vec<Label>,
    function_labels: Vec<Option<Label>>,
    /// Frame pointers let a profiler walk the stack. The entry pushes none:
    /// the system starts a program with `rbp` zero, which ends the chain, and
    /// the entry never holds anything else there.
    frame_pointers: FramePointers,
    level: crate::features::Level,
    pending_condition: Option<(VReg, Condition)>,
    exit_epilogue: Option<Label>,
    final_block: Option<BlockId>,
    saved: Vec<Vec<Reg>>,
    frames: Vec<Frame>,
    opened: Vec<bool>,
    /// Whether the last call emitted passes the address of a local, so that
    /// it stays a call.
    lends_frame: bool,
}

/// The outgoing call area starts at rsp, followed by allocator spill slots
/// and saved registers in their order, then the locals, so that the slots a
/// function touches most stay within a byte's reach of rsp. Incoming values
/// lie above this frame and the return address. No call area overlaps a
/// live spill or its caller's incoming area.
#[derive(Clone, Copy, Default)]
struct Frame {
    outgoing: u32,
    order: FrameOrder,
    words: u32,
    incoming: u32,
}

impl<'a> Lowering<'a> {
    fn new(assignment: Assignment<'a>, entry: FunctionId, system: &'a mut dyn System) -> Self {
        let selected = assignment.selected;
        let mut out = Emitter::default();
        let block_labels: Vec<_> = (0..selected.blocks.len())
            .map(|_| out.asm.label())
            .collect();
        let function_labels = function_labels(selected, &block_labels);
        Self {
            selected,
            chunks: assignment.chunks,
            nonzero_divisors: assignment.nonzero_divisors,
            source: assignment.source,
            entry,
            liveness: assignment.liveness,
            allocation: assignment.allocation,
            order: assignment.order,
            code: Assigned {
                target: X86::NAME,
                selected,
                liveness: assignment.liveness,
                allocation: assignment.allocation,
                uses: Uses::of(selected),
                copy_scratch: COPY_SCRATCH,
                callee_saved: &CALLEE_SAVED,
            },
            out,
            system,
            block_labels,
            function_labels,
            frame_pointers: FramePointers::Omitted,
            level: crate::features::Level::DEFAULT,
            pending_condition: None,
            exit_epilogue: None,
            final_block: None,
            saved: Vec::new(),
            opened: Vec::new(),
            frames: Vec::new(),
            lends_frame: false,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one ordered lowering walk over allocated blocks"
    )]
    fn run(mut self, entry: FunctionId) -> Result<Allocated, String> {
        self.configure_program(entry);
        self.saved = self.code.kept_for_callers(entry);
        self.frames = self.layout_frames()?;
        self.opened = self.code.open_blocks(entry, |layout| {
            self.frame(self.selected.blocks[layout.block].owner) == 0
        });
        let uses = ProgramUses {
            recursion: self.code.can_recurse(),
        };
        if self.selects(Raw::Kept(FMA)) {
            crate::features::detect_fma(&mut self.out, self.system.kept(FMA));
        }
        self.system.start(uses, &mut self.out);
        let mut starts = vec![None; self.selected.blocks.len()];
        for function in self.selected.functions.iter().rev() {
            starts[function.entry.index()] = Some(*function);
        }
        for (at, &id) in self.order.iter().enumerate() {
            let layout = &self.liveness.blocks[id.index()];
            let block = self.selected.blocks[layout.block];
            let looped = self.selected.loop_preheaders.get(layout.block.index());
            self.out.runs = if block.owner == entry && looped.is_none_or(Option::is_none) {
                Runs::Once
            } else {
                Runs::Repeatedly
            };
            let next = self.order.get(at + 1).copied();
            self.out.asm.write_at(Line::default());
            self.out.asm.bind(self.block_labels[layout.block.index()]);
            self.out.forget_all();
            self.pending_condition = None;
            if let Some(function) = starts[layout.block.index()] {
                let label = self.block_labels[layout.block.index()];
                self.out.asm.starts(
                    faun_machine::ir::FunctionId::at(function.source.index()),
                    label,
                );
                self.enter_function(function.source, entry);
                if self.opened[layout.block.index()] {
                    self.open_frame(function.source);
                }
            }
            self.emit_stores(layout.entry);
            for points in &layout.instructions {
                // An instruction a later step wrote, such as a constant
                // loaded again, is at the line of the one before it.
                let line = self.selected.instructions[points.instruction].at;
                if line.is_some() {
                    self.out.asm.write_at(line);
                }
                self.emit_plan(&self.code.setup_moves(points)?, points.early);
                self.emit_plan(&self.code.late_moves(points, Side::Before)?, points.late);
                self.emit_instruction(points)?;
                self.emit_plan(&self.code.late_moves(points, Side::After)?, points.late);
                self.emit_stores(points.late);
            }
            self.emit_plan(&self.code.moves_at(layout.terminator)?, layout.terminator);
            self.emit_terminator(layout, block.terminator, next, entry)?;
        }
        if let Some(epilogue) = self.exit_epilogue {
            self.out.asm.write_at(Line::default());
            self.out.asm.bind(epilogue);
            self.out.runs = Runs::Once;
            self.out.forget_all();
            self.system.exit(&mut self.out);
        }
        self.out.asm.finish()
    }

    /// Whether a block written selects `raw`.
    fn selects(&self, raw: Raw) -> bool {
        let opcode = Opcode::Target(Extra::Raw(raw));
        self.liveness.blocks.iter().any(|layout| {
            layout
                .instructions
                .iter()
                .any(|points| self.selected.instructions[points.instruction].opcode == opcode)
        })
    }

    fn enter_function(&mut self, function: FunctionId, entry: FunctionId) {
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
        let exits = self
            .selected
            .instructions
            .iter()
            .filter(|instruction| instruction.opcode == EXIT)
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
        self.final_block = self.order.last().copied();
    }

    fn significant_bits(&self, value: VReg) -> u16 {
        let width = self.selected.widths[value.index()];
        let Some(definition) = self.code.uses.definition(value) else {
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

    /// The left operand, where the allocator wrote the result of a
    /// commutative instruction over its right one, `right`, instead.
    fn commuted(&self, points: &InstPoints, left: Reg, right: Reg) -> Option<Reg> {
        let result = self.allocation.results[points.instruction.index()];
        (result == Some(Location::Register(right)) && left != right).then_some(left)
    }

    /// The number `value` is, where a constant writes it. A call's later
    /// results carry an integer immediate too: their place, not their value.
    fn constant(&self, value: VReg) -> Option<u64> {
        let definition = self.selected.instructions[self.code.uses.definition(value)?];
        match (definition.opcode, definition.immediate) {
            (Opcode::Constant, Immediate::Integer(number)) => Some(number),
            _ => None,
        }
    }

    /// The number `value` is, where a float constant loaded it into `reg`
    /// for this reader alone, which then reads it from memory.
    fn fold_float_constant(&mut self, value: VReg, reg: Reg) -> Option<u64> {
        let definition = self.selected.instructions[self.code.uses.definition(value)?];
        if definition.opcode != Opcode::Target(Extra::FloatConstant)
            || self.code.uses.operand_reads(value) != 1
        {
            return None;
        }
        let folded = self.out.asm.fold_float_constant(reg)?;
        self.out.forget(reg);
        Some(folded)
    }

    /// Whether a load writes `value` for one reader.
    fn is_loaded_once(&self, value: VReg) -> bool {
        self.code.uses.reads(value) == 1
            && self
                .code
                .uses
                .definition(value)
                .is_some_and(|at| self.selected.instructions[at].opcode == Opcode::Load)
    }

    /// Where the load that wrote `operand` for this reader alone read it,
    /// once the reader is to read the memory itself.
    fn fold_float_load(&mut self, operand: Operand, bits: u16) -> Option<(Address, i32)> {
        if !self.is_loaded_once(operand.value) {
            return None;
        }
        self.out.asm.fold_float_load(operand.reg, bits)
    }

    /// A scalar operation, which reads from memory an operand a load wrote
    /// for it alone. A sum or a product may read either operand so, where
    /// its result is `untied` or already takes the other's register.
    fn float(
        &mut self,
        float: barb::float::Float,
        untied: bool,
        dst: Reg,
        left: Operand,
        right: Option<Operand>,
    ) {
        use barb::float::Operation;
        let bits = float.format.bits();
        let Some(right) = right else {
            let folded = (float.operation == Operation::Sqrt)
                .then(|| self.fold_float_load(left, bits))
                .flatten();
            match folded {
                Some((address, displacement)) => {
                    self.out
                        .asm
                        .float_load(float, dst, dst, address, displacement);
                }
                None => self.out.asm.float(float, dst, left.reg, None),
            }
            return;
        };
        let commutes = matches!(float.operation, Operation::Add | Operation::Mul);
        let binary = commutes || matches!(float.operation, Operation::Sub | Operation::Div);
        if binary && let Some((address, displacement)) = self.fold_float_load(right, bits) {
            self.out
                .asm
                .float_load(float, dst, left.reg, address, displacement);
        } else if commutes
            && (untied || dst == right.reg)
            && let Some((address, displacement)) = self.fold_float_load(left, bits)
        {
            self.out
                .asm
                .float_load(float, dst, right.reg, address, displacement);
        } else {
            self.out.asm.float(float, dst, left.reg, Some(right.reg));
        }
    }

    fn is_only_zero(&self, value: VReg) -> bool {
        self.constant(value) == Some(0) && self.code.uses.operand_reads(value) == 1
    }

    /// A constant read once can be folded into its reader: the register is
    /// written for that reader alone.
    fn is_unique_constant(&self, value: VReg) -> bool {
        self.constant(value).is_some() && self.code.uses.operand_reads(value) == 1
    }

    /// Whether `left` is below `right` as the flags say, written already or
    /// by a test cheaper than a comparison.
    fn below_in_flags(
        &mut self,
        left_value: VReg,
        left: Reg,
        right: Reg,
        bits: u16,
    ) -> Option<Condition> {
        if self.is_only_zero(left_value) && self.out.asm.fold_zero_below(left, right, bits) {
            self.out.forget(left);
            return Some(Condition::NotEqual);
        }
        self.out
            .asm
            .is_carry_of_sum(left, right, bits)
            .then_some(Condition::Below)
    }

    fn compare(&mut self, op: Opcode, left: Compared, right: Compared, bits: u16) -> Condition {
        if op == Opcode::Below
            && let Some(condition) = self.below_in_flags(left.value, left.reg, right.reg, bits)
        {
            return condition;
        }
        let unique = self.is_unique_constant(right.value);
        if unique
            && op == Opcode::Below
            && self.out.asm.fold_below_sign_bit(left.reg, right.reg, bits)
        {
            self.out.forget(right.reg);
            return Condition::NotSign;
        }
        if (unique || self.is_only_zero(right.value))
            && self
                .out
                .asm
                .fold_alu_immediate(Alu::Compare, left.reg, right.reg, bits)
        {
            self.out.forget(right.reg);
            return self.compared_immediate(op, left, bits);
        }
        if !self.compared_in_memory(left, right, bits) {
            self.out.asm.alu(Alu::Compare, left.reg, right.reg, bits);
        }
        if op == Opcode::Equal {
            Condition::Equal
        } else {
            Condition::Below
        }
    }

    /// Compare an operand in memory, where a load or a reload wrote its
    /// register for the comparison alone.
    fn compared_in_memory(&mut self, left: Compared, right: Compared, bits: u16) -> bool {
        if left.reg == right.reg {
            return false;
        }
        [
            (right, Against::Left(left.reg)),
            (left, Against::Right(right.reg)),
        ]
        .into_iter()
        .any(|(loaded, against)| {
            let folded = loaded.last && self.out.asm.fold_compared_load(loaded.reg, against, bits);
            if folded {
                self.out.forget(loaded.reg);
            }
            folded
        })
    }

    fn compared_immediate(&mut self, op: Opcode, left: Compared, bits: u16) -> Condition {
        let Compared { value, reg, last } = left;
        if op == Opcode::Equal
            && self.code.uses.reads(value) == 1
            && let Some(condition) = self.out.asm.fold_test_of_condition(reg)
        {
            self.out.forget(reg);
            return condition;
        }
        if last && self.out.asm.fold_compared_immediate(reg) {
            self.out.forget(reg);
        }
        if op == Opcode::Equal {
            self.out.asm.drop_zero_test(reg, bits);
            Condition::Equal
        } else {
            Condition::Below
        }
    }

    /// A caller reuses one outgoing area for all its calls, and recursion gets
    /// a separate area in each activation.
    fn layout_frames(&self) -> Result<Vec<Frame>, String> {
        let areas = self.code.call_areas()?;
        let orders = self.code.frame_orders(&self.saved);
        let locals = self.code.locals();
        areas
            .iter()
            .zip(orders)
            .zip(locals)
            .map(|((area, order), locals)| {
                let locals = locals.div_ceil(8);
                let words = u64::from(area.outgoing) + u64::from(locals) + u64::from(order.words());
                // The return address and a chained frame pointer sit above
                // the local frame. The incoming area must fit too, not just
                // the sub rsp immediate.
                if (words + u64::from(self.words_above_frame()) + u64::from(area.incoming)) * 8
                    > i32::MAX.cast_unsigned().into()
                {
                    return Err("x86 stack frame is too large".to_owned());
                }
                Ok(Frame {
                    outgoing: area.outgoing,
                    order,
                    words: u32::try_from(words).expect("a checked frame"),
                    incoming: area.incoming,
                })
            })
            .collect()
    }

    fn frame(&self, owner: FunctionId) -> u32 {
        self.frames[owner.index()].words
    }

    /// A jump leaves the caller's caller's frame where the target expects its
    /// caller's, so the target must read no arguments from it.
    fn can_tail_call(&self, label: Label) -> bool {
        if self.lends_frame {
            return false;
        }
        self.function_labels
            .iter()
            .position(|&start| start == Some(label))
            .is_some_and(|function| self.frames[function].incoming == 0)
    }

    fn local_slot(&self, owner: FunctionId, slot: FrameSlot) -> FrameSlot {
        let frame = self.frames[owner.index()];
        FrameSlot::at(frame.outgoing + frame.order.slot(slot))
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

    fn keep_for_caller(&mut self, owner: FunctionId, keeping: Keeping) {
        let frame = self.frames[owner.index()];
        let saved = self.saved.get(owner.index()).cloned().unwrap_or_default();
        for (at, reg) in (0..).zip(saved) {
            let slot = FrameSlot::at(frame.outgoing + frame.order.saved(at));
            match keeping {
                Keeping::Save => self.out.asm.store_slot(reg, slot),
                Keeping::Restore => {
                    self.out.asm.load_slot(reg, slot);
                    self.out.forget(reg);
                }
            }
        }
    }

    fn emit_stores(&mut self, point: Point) {
        let stores: Vec<_> = self.allocation.stores_at(point).collect();
        if stores.is_empty() {
            return;
        }
        let owner = self.code.owner_at(point);
        for (reg, SpillSlot(slot)) in stores {
            self.out
                .asm
                .store_slot(reg, self.local_slot(owner, FrameSlot::at(slot)));
        }
    }

    fn emit_plan(&mut self, plan: &MovePlan<Reg>, at: Point) {
        if !plan.moves().is_empty() {
            self.emit_moves_keeping(plan.moves(), self.code.owner_at(at));
        }
    }

    /// The allocation keeps only the moves into memory that write something a
    /// slot does not already hold.
    fn emit_moves_keeping(&mut self, moves: &[Move], owner: FunctionId) {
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
            match (movement.source, movement.destination) {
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
    #[expect(
        clippy::cognitive_complexity,
        reason = "predates the complexity limit and is still to split"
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
            (Opcode::Target(Extra::ByteMap(lanes)), Immediate::None) => {
                let args = (0..uses.len()).map(reg).collect::<Result<Vec<_>, _>>()?;
                self.byte_map(&self.chunks[lanes.chunk], &args)?;
            }
            // Flags a select is about to read outlast a move, and not the
            // exclusive or that otherwise writes a zero.
            (Opcode::Constant, Immediate::Integer(0)) if self.pending_condition.is_some() => {
                let dst = result()?;
                if self.out.known[dst.index()] != Some(Known::Integer(0)) {
                    self.out.asm.mov_imm32(dst, 0);
                    self.out.known[dst.index()] = Some(Known::Integer(0));
                }
            }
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
                        materialize(&mut self.out.asm, dst, value, self.out.runs);
                        self.out.known[dst.index()] = Some(Known::Integer(value));
                    }
                } else {
                    self.out.materialize(result()?, value);
                }
            }
            (Opcode::Target(Extra::KeptConstant), Immediate::Integer(value)) => {
                self.out.materialize(result()?, value);
            }
            (Opcode::DataAddress, Immediate::Data(data)) => {
                let dst = result()?;
                match self.system.own_to_thread(self.source, data) {
                    Some(offset) => self.out.load_thread_data_address(dst, data, offset),
                    None => self.out.load_data_address(dst, data),
                }
            }
            (Opcode::Target(Extra::FloatConstant), Immediate::Integer(value)) => {
                self.out.asm.float_constant(result()?, value);
            }
            (Opcode::Target(Extra::FloatBits(op) | Extra::VexBits(op)), Immediate::Bits(_)) => {
                self.out.asm.float_bits(op, result()?, reg(0)?, reg(1)?);
            }
            (Opcode::Target(Extra::FloatMask(test)), Immediate::Bits(bits)) => {
                self.out
                    .asm
                    .float_mask(test, result()?, [reg(0)?, reg(1)?], bits);
            }
            (Opcode::Target(Extra::FloatBlend), Immediate::Bits(bits)) => {
                self.out
                    .asm
                    .float_blend(result()?, reg(0)?, [reg(1)?, reg(2)?], bits);
            }
            (Opcode::Target(Extra::FloatOfWhole), Immediate::Bits(bits)) => {
                self.out.asm.float_of_whole(bits, result()?, reg(0)?);
            }
            (Opcode::Select, Immediate::None) => {
                let (condition, then, otherwise) = (reg(0)?, reg(1)?, reg(2)?);
                let dst = result()?;
                // The flags are read first: `dst` may be the condition's
                // register. Where the condition was just set from them, they
                // still say it.
                let pending = self.pending_condition.take();
                let operand = self.selected.operands[inst.operands.range()][0];
                let flags = match pending {
                    Some((compared, set)) if compared == operand => Some(set),
                    _ => self.out.asm.nonzero_by_flags(condition, 64),
                };
                let chosen = flags.unwrap_or_else(|| {
                    self.out.asm.alu(Alu::Test, condition, condition, 64);
                    Condition::NotEqual
                });
                if dst == then {
                    self.out.asm.move_if(chosen.inverse(), dst, otherwise);
                } else {
                    if dst != otherwise {
                        self.out.asm.mov_reg(dst, otherwise, RegisterWidth::Word);
                    }
                    self.out.asm.move_if(chosen, dst, then);
                }
            }
            (Opcode::FrameAddress, Immediate::Integer(offset)) => {
                let owner = self.code.owner_at(points.late);
                let frame = self.frames[owner.index()];
                let plus = u64::from(frame.outgoing + frame.order.words()) * 8 + offset;
                let plus = i32::try_from(plus).map_err(|_| "x86 local is out of reach")?;
                self.out.asm.add3(result()?, Reg::Rsp, None, plus);
            }
            (Opcode::Target(Extra::ScaledAdd), Immediate::Sum { scale, plus, bits }) => {
                let address = IndexedAddress {
                    base: reg(0)?,
                    index: reg(1)?,
                    scale,
                };
                let width = RegisterWidth::of(bits);
                self.out.asm.scaled_add(result()?, address, plus, width);
            }
            (Opcode::Add, Immediate::Bits(bits)) => {
                let source = self.selected.operands[inst.operands.range()][1];
                let (left, right, dst) = (reg(0)?, reg(1)?, result()?);
                let bits = if bits > 32 { 64 } else { bits };
                if dst == left {
                    if self.is_unique_constant(source)
                        && self.out.asm.fold_alu_immediate(Alu::Add, dst, right, bits)
                    {
                        self.out.forget(right);
                    } else {
                        self.out.asm.alu(Alu::Add, dst, right, bits);
                    }
                } else if self.is_unique_constant(source)
                    && self.out.asm.fold_add3(dst, left, right, bits)
                {
                    // The folded constant displaces the other operand, even
                    // where the constant was written to the destination.
                    self.out.forget(right);
                } else if dst == right {
                    self.out.asm.alu(Alu::Add, dst, left, bits);
                } else {
                    self.out.asm.sum(dst, left, Some(right), 0, bits);
                }
            }
            (Opcode::Subtract | Opcode::And | Opcode::Or | Opcode::Xor, Immediate::Bits(bits)) => {
                let op = match inst.opcode {
                    Opcode::Subtract => Alu::Subtract,
                    Opcode::And => Alu::And,
                    Opcode::Or => Alu::Or,
                    _ => Alu::Xor,
                };
                let source = self.selected.operands[inst.operands.range()][1];
                let source_reg = reg(1)?;
                if let Some(left) = self.commuted(points, reg(0)?, source_reg) {
                    self.out.asm.alu(op, source_reg, left, bits);
                } else if self.is_unique_constant(source)
                    && self
                        .out
                        .asm
                        .fold_alu_immediate(op, result()?, source_reg, bits)
                {
                    self.out.forget(source_reg);
                    if op == Alu::Subtract {
                        self.out.asm.subtract_from_copied(result()?);
                    }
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
            (Opcode::Target(Extra::ShiftAnywhere(direction)), Immediate::Bits(_)) => {
                self.out
                    .asm
                    .shift_anywhere(direction, result()?, reg(0)?, reg(1)?);
            }
            (
                Opcode::RotateLeft | Opcode::Target(Extra::RotateImmediate),
                Immediate::Rotate { bits, by },
            ) => {
                self.out.asm.rotate_left(result()?, reg(0)?, bits, by);
            }
            // `bswap` has no form of 16 bits.
            (Opcode::SwapBytes, Immediate::Bits(16)) => {
                self.out.asm.rotate_left(result()?, reg(0)?, 16, Some(8));
            }
            (Opcode::SwapBytes, Immediate::Bits(bits)) => {
                self.out.asm.swap_bytes(result()?, RegisterWidth::of(bits));
            }
            (Opcode::Multiply, Immediate::Bits(bits)) => {
                let source = self.selected.operands[inst.operands.range()][1];
                let source_reg = reg(1)?;
                if let Some(left) = self.commuted(points, reg(0)?, source_reg) {
                    self.out.asm.multiply(source_reg, left);
                } else if self.is_unique_constant(source)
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
            (Opcode::Float | Opcode::Target(Extra::FloatBinary), Immediate::Float(float)) => {
                let operands = &self.selected.operands[inst.operands.range()];
                let left = Operand {
                    value: operands[0],
                    reg: reg(0)?,
                };
                let right = if float.operation.arity() >= 2 {
                    Some(Operand {
                        value: operands[1],
                        reg: reg(1)?,
                    })
                } else {
                    None
                };
                let folded = match right {
                    Some(right) if float.operation.arity() == 2 && !float.operation.is_fused() => {
                        self.fold_float_constant(right.value, right.reg)
                    }
                    _ => None,
                };
                if let Some(value) = folded {
                    self.out
                        .asm
                        .float_with_constant(float, result()?, left.reg, value);
                } else {
                    let untied = inst.opcode == Opcode::Target(Extra::FloatBinary);
                    self.float(float, untied, result()?, left, right);
                }
            }
            (Opcode::Truncate, Immediate::Bits(bits)) => {
                self.out.asm.truncate(bits, result()?, reg(0)?);
            }
            // `mul rcx` reads its operands from `rax` and `rcx`, and the high
            // word, in `rdx`, is the result.
            (Opcode::MultiplyHigh, Immediate::Bits(_)) => {
                self.out.asm.multiply_wide();
                self.out.forget(Reg::Rax);
                self.out.forget(Reg::Rdx);
            }
            (Opcode::Target(Extra::HighProduct), Immediate::Bits(_)) => {
                self.out.asm.high_product(result()?, reg(1)?);
            }
            (Opcode::Divide | Opcode::Modulo, Immediate::Bits(_)) => {
                let operands = &self.selected.operands[inst.operands.range()];
                let division = if inst.opcode == Opcode::Modulo {
                    Division::Remainder
                } else {
                    Division::Quotient
                };
                let nonzero = inst.result.is_some_and(|result| {
                    self.nonzero_divisors
                        .get(result.index())
                        .is_some_and(|&nonzero| nonzero)
                });
                self.emit_division(division, operands[0], operands[1], reg(1)?, nonzero);
            }
            (Opcode::Equal | Opcode::Below | Opcode::FloatNotAbove, Immediate::Bits(bits)) => {
                let after = self.allocation.occupied(points.late);
                let last = |reg| !after.contains(reg) || result_reg == Some(reg);
                let condition = if inst.opcode == Opcode::FloatNotAbove {
                    let right = Operand {
                        value: self.selected.operands[inst.operands.range()][1],
                        reg: reg(1)?,
                    };
                    if let Some(value) = self.fold_float_constant(right.value, right.reg) {
                        self.out.asm.float_compare_constant(reg(0)?, value, bits);
                    } else if let Some((address, displacement)) = self.fold_float_load(right, bits)
                    {
                        self.out
                            .asm
                            .float_compare_load(reg(0)?, address, displacement, bits);
                    } else {
                        self.out.asm.float_compare(reg(0)?, right.reg, bits);
                    }
                    Condition::NotAbove
                } else {
                    let operands = &self.selected.operands[inst.operands.range()];
                    let compared = Compared {
                        value: operands[0],
                        reg: reg(0)?,
                        last: last(reg(0)?),
                    };
                    let source = Compared {
                        value: operands[1],
                        reg: reg(1)?,
                        last: last(reg(1)?),
                    };
                    self.compare(inst.opcode, compared, source, bits)
                };
                let result = result()?;
                let compared = inst.result.expect("a compared result");
                if self.code.is_branch_only_result(points, compared)
                    || self.code.is_select_only_result(points, compared)
                {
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
                let owner = self.code.owner_at(points.late);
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
                    let narrowed = inst.result.expect("a converted result");
                    if self.code.is_branch_only_result(points, narrowed)
                        && self.out.asm.test_low_bits_of_copied(result()?, bits)
                    {
                        self.pending_condition = Some((narrowed, Condition::NotEqual));
                    } else {
                        self.out.asm.narrow(result()?, bits);
                    }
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
            (Opcode::Call, Immediate::Function(callee)) => {
                let target = self
                    .function_labels
                    .get(callee.function.index())
                    .and_then(|label| *label)
                    .ok_or_else(|| format!("x86 call has no body for {callee:?}"))?;
                self.out.asm.call(target);
                self.lends_frame = callee.lends == Lends::Frame;
                self.out.forget_all();
            }
            (Opcode::Digits, Immediate::Run(run)) => {
                crate::runs::emit(&mut self.out.asm, run);
                self.out.forget_all();
            }
            (Opcode::Block, Immediate::Block(block)) => {
                crate::blocks::emit(&mut self.out.asm, block, self.level);
                self.out.forget_all();
            }
            (Opcode::Target(Extra::Raw(raw)), Immediate::None) => {
                let operands = (0..uses.len()).map(reg).collect::<Result<Vec<_>, _>>()?;
                self.emit_raw(raw, &operands, result_reg, points)?;
            }
            (opcode, _) => {
                return Err(format!(
                    "x86 selected {opcode:?} has an invalid late expansion"
                ));
            }
        }
        Ok(())
    }

    /// Writes what only a system routine is built with, each as the
    /// instructions [`Raw`] says, with its operands where it reads them.
    fn emit_raw(
        &mut self,
        raw: Raw,
        operands: &[Reg],
        result: Option<Reg>,
        points: &InstPoints,
    ) -> Result<(), String> {
        let result = || result.ok_or_else(|| "x86 raw instruction has no result".to_owned());
        match raw {
            Raw::SystemCall(number) => {
                self.out.materialize(Reg::Rax, number.into());
                self.out.asm.syscall();
                for clobbered in [Reg::Rax, Reg::Rcx, Reg::R11] {
                    self.out.forget(clobbered);
                }
            }
            Raw::Child => {
                self.out.materialize(Reg::Rax, child::SYS_CLONE);
                self.out.asm.syscall();
                child::make_child_calls(&mut self.out);
            }
            Raw::Import { slot } => self.emit_import(slot, operands)?,
            Raw::Call => self.emit_c_call(),
            Raw::Kept(id) => self.out.load_data_address(result()?, self.system.kept(id)),
            Raw::Thread(_)
            | Raw::LoadShared
            | Raw::Exchange
            | Raw::Clone
            | Raw::RestartThread
            | Raw::EndThread => self.emit_for_thread(raw, operands, result())?,
            Raw::Exit => {
                self.out.asm.omit_redundant_exit_narrow();
                if let Some(epilogue) = self.exit_epilogue {
                    if Some(self.liveness.block_at(points.late)) != self.final_block {
                        self.out.asm.jump(epilogue);
                    }
                } else {
                    self.system.exit(&mut self.out);
                    self.out.forget_all();
                }
            }
        }
        Ok(())
    }

    /// Writes what only a program with threads is built with.
    fn emit_for_thread(
        &mut self,
        raw: Raw,
        operands: &[Reg],
        result: Result<Reg, String>,
    ) -> Result<(), String> {
        match raw {
            Raw::Clone => {
                let entry = self.entry_label()?;
                crate::linux::clone_thread(&mut self.out, entry);
            }
            Raw::RestartThread => {
                let entry = self.entry_label()?;
                crate::linux::restart_thread(&mut self.out, entry);
            }
            Raw::EndThread => crate::linux::end_thread(&mut self.out),
            _ => {
                let dst = result?;
                match raw {
                    Raw::Thread(offset) => self.out.asm.load_thread(dst, offset.into()),
                    Raw::LoadShared => self.out.asm.load_shared(dst, operands[0]),
                    _ => self.out.asm.exchange_memory(Reg::Rdi, Reg::Rax),
                }
                self.out.forget(dst);
            }
        }
        Ok(())
    }

    /// Where a thread starts the program's entry.
    fn entry_label(&self) -> Result<Label, String> {
        self.function_labels[self.entry.index()].ok_or_else(|| "the entry has no body".to_owned())
    }

    /// Calls the system's function at `slot` in the table of imports under
    /// Windows's convention, its first four operands already in place.
    fn emit_import(&mut self, slot: u16, operands: &[Reg]) -> Result<(), String> {
        let stacked = &operands[operands.len().min(4)..];
        let words = i32::try_from(stacked.len().next_multiple_of(2))
            .map_err(|_| "x86 import has too many operands")?;
        self.align_stack();
        self.out
            .asm
            .alu_immediate(Alu::Subtract, Reg::Rsp, WINDOWS_SHADOW + words * 8, 64);
        for (at, &operand) in (0..).zip(stacked) {
            self.out.asm.store(
                MemoryWidth::Word,
                operand,
                Reg::Rsp,
                WINDOWS_SHADOW + at * 8,
            );
        }
        self.out
            .asm
            .load_data_address(Reg::Rax, self.system.imports());
        self.out
            .asm
            .load(MemoryWidth::Word, Reg::Rax, Reg::Rax, i32::from(slot));
        self.call_aligned();
        Ok(())
    }

    /// Calls the address in `rax` under the C convention of System V.
    fn emit_c_call(&mut self) {
        self.align_stack();
        self.call_aligned();
    }

    /// Aligns the stack, as a call out of the program needs and a frame may
    /// not be. `rbp`, saved, holds where it was until [`Self::call_aligned`].
    fn align_stack(&mut self) {
        self.out.asm.push_reg(Reg::Rbp);
        self.out
            .asm
            .mov_reg(Reg::Rbp, Reg::Rsp, RegisterWidth::Word);
        self.out.asm.alu_immediate(Alu::And, Reg::Rsp, -16, 64);
    }

    /// Calls the address in `rax`, which keeps `rbp`, and puts the stack back
    /// as [`Self::align_stack`] found it.
    fn call_aligned(&mut self) {
        self.out.asm.call_register(Reg::Rax);
        self.out
            .asm
            .mov_reg(Reg::Rsp, Reg::Rbp, RegisterWidth::Word);
        self.out.asm.pop(Reg::Rbp);
        self.out.forget_all();
    }

    fn byte_map(&mut self, chunk: &Chunk, args: &[Reg]) -> Result<(), String> {
        self.out.forget_all();
        let asm = &mut self.out.asm;
        let disp = displacement(chunk.offset)?;
        let stored = match &chunk.goal {
            Goal::Map { stored, .. } => *stored,
            Goal::Totals(run) => {
                totals::emit(asm, chunk, run, args, disp);
                return Ok(());
            }
        };
        let zero = lanes::ZERO;
        let wide = chunk.batch == faun_machine::ir::byte_lanes::Batch::Sixteen;
        if !wide {
            asm.packed(Packed::Zero, zero, zero);
        }
        let addr = |base| IndexedAddress {
            base,
            index: args[0],
            scale: chunk
                .format
                .map_or(0, |f| if f.bits() == 64 { 3 } else { 2 }),
        };
        let regs = lanes::registers(chunk, stored).expect("selection found registers");
        steps(asm, chunk, &regs, &args[2..], disp, addr, |_| true);
        let out = regs[stored];
        if chunk.format.is_some() {
            let mut dest = addr(args[1]);
            dest.scale -= u8::from(chunk.paired);
            asm.packed(Packed::StoreFloats(dest, disp), out, out);
        } else if wide {
            asm.packed(Packed::StoreWide(addr(args[1]), disp), out, out);
        } else {
            asm.packed(Packed::Pack, out, out);
            asm.store_indexed(MemoryWidth::Word, out, addr(args[1]), disp);
        }
        Ok(())
    }

    /// Expects `src` to be zero above its width; `dst` may be `src`.
    ///
    /// A bit scan of zero sets the zero flag and leaves its destination
    /// undefined, so a jump skips the result for zero.
    fn count_bits(&mut self, count: barb::BitCount, dst: Reg, src: Reg) {
        let width = RegisterWidth::of(count.bits);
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

    /// Divides `rax` by `divisor`, leaving the quotient in `rax` or the
    /// remainder in `rdx`, where `div` writes each. A quotient by zero is
    /// zero and a remainder the dividend, which `div` would fault on, so a
    /// divisor that may be zero is tested first.
    fn emit_division(
        &mut self,
        division: Division,
        dividend: VReg,
        divisor: VReg,
        by: Reg,
        nonzero: bool,
    ) {
        // DIV must see the full operands even if only a narrow result is used.
        let bits = self
            .significant_bits(dividend)
            .max(self.significant_bits(divisor));
        let width = RegisterWidth::of(bits);
        let may_be_zero = !nonzero && self.constant(divisor).is_none_or(|number| number == 0);
        match division {
            Division::Quotient if may_be_zero => {
                let zero = self.out.asm.label();
                let end = self.out.asm.label();
                self.out.asm.alu(Alu::Test, by, by, bits);
                self.out.asm.jump_if(Condition::Equal, zero);
                self.out.asm.xor_self(Reg::Rdx);
                self.out.asm.divide(by, width);
                self.out.asm.jump(end);
                self.out.asm.bind(zero);
                self.out.asm.xor_self(Reg::Rax);
                self.out.asm.bind(end);
            }
            Division::Remainder if may_be_zero => {
                let end = self.out.asm.label();
                self.out.asm.mov_reg(Reg::Rdx, Reg::Rax, width);
                self.out.asm.alu(Alu::Test, by, by, bits);
                self.out.asm.jump_if(Condition::Equal, end);
                self.out.asm.xor_self(Reg::Rdx);
                self.out.asm.divide(by, width);
                self.out.asm.bind(end);
            }
            Division::Quotient | Division::Remainder => {
                self.out.asm.xor_self(Reg::Rdx);
                self.out.asm.divide(by, width);
            }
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
                    let tested = condition;
                    let condition = match self.allocation.conditions[layout.block.index()]
                        .ok_or_else(|| {
                            format!("x86 branch on v{} has no condition", condition.index())
                        })? {
                        Location::Register(reg) => reg,
                        Location::Spill(_) => {
                            return Err("x86 branch condition is spilled".to_owned());
                        }
                    };
                    if let Some(set) = self.out.asm.nonzero_by_flags(condition, 64) {
                        (set, set.inverse())
                    } else {
                        self.out.asm.alu(Alu::Test, condition, condition, 64);
                        if self.is_loaded_once(tested)
                            && self.out.asm.fold_compared_immediate(condition)
                        {
                            self.out.forget(condition);
                        }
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
            Terminator::Return {
                values, becomes, ..
            } => {
                let owner = self.selected.blocks[layout.block].owner;
                if let Some(function) = becomes {
                    let target = self.function_labels[function.index()]
                        .ok_or_else(|| format!("x86 tail call has no body for {function:?}"))?;
                    self.leave_frame(layout.block, owner);
                    self.out.asm.jump(target);
                } else if owner == entry {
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
                    self.leave_frame(layout.block, owner);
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

    /// Close the frame, if `block` has it open, and give back the caller's
    /// `rbp`, so that the return address is on top.
    fn leave_frame(&mut self, block: BlockId, owner: FunctionId) {
        if self.opened[block.index()] {
            self.close_frame(owner);
        }
        if self.frame_pointers == FramePointers::Kept {
            self.out.asm.pop(Reg::Rbp);
        }
    }

    fn edge_is_empty(&self, from: BlockId, target: BlockId) -> Result<bool, String> {
        Ok(self.code.edge_moves(from, target)?.is_empty()
            && self.opened[from.index()] == self.opened[target.index()])
    }

    fn is_frame_opening(&self, from: BlockId, target: BlockId) -> bool {
        !self.opened[from.index()] && self.opened[target.index()]
    }

    fn emit_edge(&mut self, from: BlockId, target: BlockId) -> Result<(), String> {
        if self.is_frame_opening(from, target) {
            self.open_frame(self.selected.blocks[from].owner);
        }
        let moves = self.code.edge_moves(from, target)?;
        let owner = self.selected.blocks[from].owner;
        self.emit_moves_keeping(moves, owner);
        if self.opened[from.index()] && !self.opened[target.index()] {
            self.close_frame(owner);
        }
        Ok(())
    }
}

/// Each function's label, by its number.
fn function_labels(selected: &Selected, block_labels: &[Label]) -> Vec<Option<Label>> {
    let slots = selected
        .functions
        .iter()
        .map(|function| function.source.index())
        .max()
        .map_or(0, |last| last + 1);
    let mut labels = vec![None; slots];
    for function in &selected.functions {
        labels[function.source.index()] = Some(block_labels[function.entry.index()]);
    }
    labels
}

const fn memory_width(width: Width) -> MemoryWidth {
    match width {
        Width::Byte => MemoryWidth::Byte,
        Width::Bits16 => MemoryWidth::Bits16,
        Width::Bits32 => MemoryWidth::Bits32,
        Width::Bits64 | Width::Word => MemoryWidth::Word,
    }
}

fn load_lanes(
    asm: &mut Assembler,
    chunk: &Chunk,
    step: Step,
    r: Reg,
    addr: IndexedAddress,
    disp: i32,
) {
    if let Step::Expand(_, pattern) = step {
        let mut at = addr;
        at.scale -= 1;
        asm.packed(Packed::Expand(pattern, at, disp), r, r);
    } else if let Some(format) = chunk.format {
        asm.packed(Packed::LoadFloats(addr, disp), r, r);
        if chunk.paired {
            // Overlap the loads by one element so the high load
            // ends exactly at the last requested pixel.
            let shift = if format.bits() == 64 { 24 } else { 28 };
            asm.packed(Packed::EvenFloats(format, addr, disp + shift), r, r);
        }
    } else if chunk.batch == faun_machine::ir::byte_lanes::Batch::Sixteen {
        asm.packed(Packed::LoadWide(addr, disp), r, r);
    } else {
        asm.load_indexed(MemoryWidth::Word, r, addr, disp);
        asm.packed(Packed::Extend, r, lanes::ZERO);
    }
}

/// Works out each step of `chunk` that is `wanted` into its register in
/// `regs`, where `inputs` has a register for each address and number that all
/// of the steps read.
fn steps(
    asm: &mut Assembler,
    chunk: &Chunk,
    regs: &[Reg],
    inputs: &[Reg],
    disp: i32,
    addr: impl Fn(Reg) -> IndexedAddress,
    wanted: impl Fn(&Step) -> bool,
) {
    let wide = chunk.batch == faun_machine::ir::byte_lanes::Batch::Sixteen;
    let mut inputs = inputs.iter();
    let mut input = || *inputs.next().expect("one register per input");
    let mut steps = chunk.steps.iter().zip(regs).enumerate().peekable();
    while let Some((at, (&step, &dst))) = steps.next() {
        if !wanted(&step) {
            if matches!(step, Step::Load(_) | Step::Expand(..) | Step::Broadcast(_)) {
                input();
            }
            continue;
        }
        match step {
            Step::Load(_) | Step::Expand(..) => {
                let from = addr(input());
                // A sum that replaces its right operand is the only one
                // to read it, so may read it from memory.
                if let Some(&(_, (&Step::Float(float, left, right), &sum))) = steps.peek()
                    && matches!(step, Step::Load(_))
                    && !chunk.paired
                    && right == at
                    && left != at
                    && sum == dst
                {
                    steps.next();
                    asm.packed(Packed::FloatMemory(float, from, disp), dst, regs[left]);
                } else {
                    load_lanes(asm, chunk, step, dst, from, disp);
                }
            }
            Step::Broadcast(_) => {
                let op = (chunk.format).map_or(Packed::BroadcastWords { wide }, Packed::Broadcast);
                asm.packed(op, dst, input());
            }
            Step::Constant(value) => {
                asm.mov_imm32(COPY_SCRATCH, u32::from(value));
                asm.packed(Packed::BroadcastWords { wide }, dst, COPY_SCRATCH);
            }
            _ => compute_lanes(asm, chunk, step, dst, regs),
        }
    }
}

/// Works a step out into `dst` from the steps before it, in `regs`.
fn compute_lanes(asm: &mut Assembler, chunk: &Chunk, step: Step, dst: Reg, regs: &[Reg]) {
    match step {
        Step::Float(float, left, right) => {
            asm.packed(Packed::Float(float, regs[left]), dst, regs[right]);
        }
        Step::Positive(_) => {
            let format = chunk.format.expect("a step of floats");
            asm.packed(Packed::Positive(format), dst, dst);
        }
        _ => {
            let wide = chunk.batch == faun_machine::ir::byte_lanes::Batch::Sixteen;
            let lanes::Operands { left, right } = lanes::operands(step);
            let mut other = right.map(|right| regs[right]);
            if other == Some(dst) && regs[left] != dst {
                other = Some(regs[left]);
            } else if regs[left] != dst {
                let copy = Packed::Words {
                    op: Words::Copy,
                    wide,
                };
                asm.packed(copy, dst, regs[left]);
            }
            asm.packed(lanes::operation(step, wide), dst, other.unwrap_or(dst));
        }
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

    fn planned(copies: &[(Place, Place)]) -> Vec<Move> {
        let copies: Vec<_> = copies
            .iter()
            .map(|&(from, to)| Move::between(from, to))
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
