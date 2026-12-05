//! Lowering an allocation to `AArch64` instructions.
//!
//! Each function's frame holds its outgoing call area, the allocator's
//! slots, and the registers it keeps for its caller, the link register
//! among them where it calls; it is opened only on the ways through the
//! function that need it, as on x86-64. The kernel is asked with `svc`,
//! which answers an error by setting the carry and leaving the error's
//! number, which is made `-errno` as Linux answers.

use super::{Allocation, BlockPoints, InstPoints, Liveness, Location, Point, Transition, place};
use crate::machine::{
    ADDRESS_SCRATCH, AddImmediate, Address, Alu, Builder, COPY, Cond, FloatOp, Inst, Label,
    MemWidth, Reg, ShiftKind, add_immediate, logical_immediate,
};
use crate::select::{BlockId, Immediate, InstId, Opcode, Selected, Terminator, VReg};
use barb::index::Range;
use faun_core::ir::{Offset, Width};
use faun_core::targets::Favour;
use faun_regalloc::FrameSlot;
use faun_regalloc::FunctionId;
use faun_regalloc::parallel_copy::{
    self, Copy as ParallelCopy, CopySource, Move as CopyMove, Place,
};
use faun_regalloc::registers::SpillSlot;

type CopyPlace = Place<Reg>;
type PlannedMove = CopyMove<Reg>;

const SYS_EXIT: u64 = 1;
const SYS_READ: u64 = 3;
const SYS_WRITE: u64 = 4;
const SYS_CLOSE: u64 = 6;
const SYS_SIGACTION: u64 = 46;
const SYS_SIGALTSTACK: u64 = 53;
const SYS_MMAP: u64 = 197;
const SYS_OPENAT: u64 = 463;
const SYS_SELECT: u64 = 93;
const SYS_KEVENT: u64 = 363;
/// A `struct kevent` is 32 bytes, two to the fifth.
const KEVENT_SHIFT: u8 = 5;
const SYS_GETTIMEOFDAY: u64 = 116;
const NANOS_PER_SECOND: u64 = 1_000_000_000;
const SYS_GETENTROPY: u64 = 500;
const PROT_READ_WRITE: u64 = 3;
const MAP_PRIVATE_ANONYMOUS: u64 = 0x1002;
const SIGPIPE: u64 = 13;
const SIGSEGV: u64 = 11;
const SIGBUS: u64 = 10;
const SIG_IGN: u64 = 1;
/// Darwin names the directory a program runs in by this descriptor.
const AT_FDCWD: u64 = (-2i64).cast_unsigned();
/// The most bytes `getentropy` hands over at once.
const ENTROPY_MAX_BYTES: u64 = 256;
const STACK_OVERFLOW_MESSAGE: &[u8] = b"stack overflow\n";
const STACK_OVERFLOW_STATUS: u64 = 3;
const SIGNAL_STACK_BYTES: u64 = 32 * 1024;
/// `sa_flags`: run the handler on the stack `sigaltstack` names, let the
/// signal through while it runs, and hand it where the fault was.
const SA_ONSTACK_SIGINFO: u64 = 0x1 | 0x10 | 0x40;
/// Where `siginfo_t` holds the address that faulted, where `ucontext_t`
/// points at its machine context, and where that holds the stack pointer.
const SIGINFO_ADDRESS: i64 = 24;
const UCONTEXT_MCONTEXT: i64 = 48;
const MCONTEXT_SP: i64 = 16 + 31 * 8;
/// How far above the stack pointer a fault may lie and still be the stack
/// running out, as a power of two.
const STACK_FAULT_REACH_BITS: u8 = 16;
const SYS_GETPID: u64 = 20;
const SYS_KILL: u64 = 37;

/// What a function keeps for whatever called it.
const CALLEE_SAVED: [Reg; 10] = [
    Reg::x(19),
    Reg::x(20),
    Reg::x(21),
    Reg::x(22),
    Reg::x(23),
    Reg::x(24),
    Reg::x(25),
    Reg::x(26),
    Reg::x(27),
    Reg::x(28),
];

pub(super) fn lower(
    selected: &Selected,
    liveness: &Liveness,
    allocation: &Allocation,
    entry: FunctionId,
    favour: Favour,
) -> Result<crate::machine::Allocated, String> {
    Lowering::new(selected, liveness, allocation).run(entry, favour)
}

/// Which side of an instruction a transition is emitted on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    Before,
    After,
}

/// Whether [`Lowering::keep_for_caller`] puts the registers in the frame or
/// takes them back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Keeping {
    Save,
    Restore,
}

#[derive(Clone, Copy, Default)]
struct Frame {
    /// Words of the outgoing call area, at the bottom.
    outgoing: u32,
    /// Bytes the whole frame takes, a multiple of sixteen.
    bytes: u32,
    /// Words of arguments it reads from its caller's frame.
    incoming: u32,
}

/// Where each value is defined and how often it is read.
struct Uses {
    definitions: Vec<Option<InstId>>,
    operands: Vec<u32>,
}

impl Uses {
    fn new(selected: &Selected) -> Self {
        let mut uses = Self {
            definitions: vec![None; selected.widths.len()],
            operands: vec![0; selected.widths.len()],
        };
        for (at, instruction) in selected.instructions.iter().enumerate() {
            if let Some(result) = instruction.result {
                uses.definitions[result.index()].get_or_insert_with(|| InstId::at(at));
            }
        }
        let mut conditions = Vec::new();
        let mut read = |range: Range| {
            for &operand in &selected.operands[range.range()] {
                uses.operands[operand.index()] += 1;
            }
        };
        for block in &selected.blocks {
            for &instruction in &selected.order[block.instructions.range()] {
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
                    read(then_args);
                    read(else_args);
                    conditions.push(condition);
                }
                Terminator::Return { values, .. } => read(values),
                Terminator::Halt => {}
            }
        }
        for condition in conditions {
            uses.operands[condition.index()] += 1;
        }
        uses
    }
}

#[derive(Clone, Copy, Debug)]
struct ExtractedBit {
    length: usize,
    value: VReg,
    source: Reg,
    bit: u8,
}

struct Lowering<'a> {
    selected: &'a Selected,
    liveness: &'a Liveness,
    allocation: &'a Allocation,
    asm: Builder,
    block_labels: Vec<Label>,
    function_labels: Vec<Option<Label>>,
    uses: Uses,
    /// Constants their one reader takes into its instruction, so none is
    /// written: by value.
    folded: Vec<bool>,
    /// The comparison a branch reads from the flags, where the comparison
    /// was the last thing its block did.
    pending_comparison: Option<(VReg, Cond)>,
    /// The last instruction written, where it took one bit of a register
    /// out: how much code there was after it, the value it made, the
    /// register and the bit.
    extracted_bit: Option<ExtractedBit>,
    saved: Vec<Vec<Reg>>,
    frames: Vec<Frame>,
    opened: Vec<bool>,
    /// Whether each block ends calling what answers for it.
    tail_calls: Vec<bool>,
    /// Whether each function calls anything, so must keep the link
    /// register.
    calls: Vec<bool>,
}

impl<'a> Lowering<'a> {
    fn new(selected: &'a Selected, liveness: &'a Liveness, allocation: &'a Allocation) -> Self {
        let mut asm = Builder::default();
        let block_labels: Vec<_> = (0..selected.blocks.len()).map(|_| asm.label()).collect();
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
        let uses = Uses::new(selected);
        Self {
            selected,
            liveness,
            allocation,
            asm,
            block_labels,
            function_labels,
            folded: Vec::new(),
            uses,
            pending_comparison: None,
            extracted_bit: None,
            saved: Vec::new(),
            frames: Vec::new(),
            opened: Vec::new(),
            tail_calls: Vec::new(),
            calls: Vec::new(),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one ordered walk over the allocated blocks"
    )]
    fn run(
        mut self,
        entry: FunctionId,
        favour: Favour,
    ) -> Result<crate::machine::Allocated, String> {
        self.folded = self.foldable_constants();
        self.tail_calls = self.tail_blocks();
        self.calls = self.calling_functions();
        self.saved = self.kept_for_callers(entry);
        self.frames = self.layout_frames()?;
        self.opened = match favour {
            Favour::Speed => self.open_blocks(entry),
            Favour::Size => vec![true; self.selected.blocks.len()],
        };
        if let Some(slot) = self.selected.arguments {
            // What the program is handed, for whatever asks.
            self.asm.data_address(ADDRESS_SCRATCH, slot);
            self.asm.store(MemWidth::B64, Reg::x(0), ADDRESS_SCRATCH, 0);
            self.asm.store(MemWidth::B64, Reg::x(1), ADDRESS_SCRATCH, 8);
        }
        self.report_stack_overflow();
        self.ignore_broken_pipes();
        let mut starts = vec![None; self.selected.blocks.len()];
        for function in self.selected.functions.iter().rev() {
            starts[function.entry.index()] = Some(function.source);
        }
        for (at, layout) in self.liveness.blocks.iter().enumerate() {
            let block = self.selected.blocks[layout.block];
            let next = self.liveness.blocks.get(at + 1).map(|layout| layout.block);
            self.asm.bind(self.block_labels[layout.block.index()]);
            self.pending_comparison = None;
            if let Some(function) = starts[layout.block.index()] {
                let label = self.block_labels[layout.block.index()];
                self.asm
                    .starts(faun_core::ir::FunctionId::at(function.index()), label);
                if self.opened[layout.block.index()] {
                    self.open_frame(function);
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
        self.asm.finish()
    }

    /// Whether some function can call itself, directly or through others.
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
        let mut taken = 0;
        while let Some(leaf) = leaves.pop() {
            taken += 1;
            for &caller in &callers[leaf] {
                calls[caller] -= 1;
                if calls[caller] == 0 {
                    leaves.push(caller);
                }
            }
        }
        taken < count
    }

    fn has_any_opcode(&self, opcodes: &[Opcode]) -> bool {
        self.selected
            .instructions
            .iter()
            .any(|inst| opcodes.contains(&inst.opcode))
    }

    /// Before anything else runs in a program that writes, ignore
    /// `SIGPIPE`, so a write to a pipe nobody reads answers `EPIPE`.
    /// Darwin's `sigaction` reads a handler, a trampoline, a mask and flags.
    fn ignore_broken_pipes(&mut self) {
        if !self.has_any_opcode(&[Opcode::Write, Opcode::WriteFd]) {
            return;
        }
        self.asm.add_imm(Reg::SP, Reg::SP, -32, true);
        self.asm.mov_imm(Reg::x(2), SIG_IGN);
        self.asm.store(MemWidth::B64, Reg::x(2), Reg::SP, 0);
        self.asm.store(MemWidth::B64, Reg::ZR, Reg::SP, 8);
        self.asm.store(MemWidth::B64, Reg::ZR, Reg::SP, 16);
        self.asm.mov_imm(Reg::x(0), SIGPIPE);
        self.asm.mov(Reg::x(1), Reg::SP);
        self.asm.mov_imm(Reg::x(2), 0);
        self.syscall(SYS_SIGACTION);
        self.asm.add_imm(Reg::SP, Reg::SP, 32, true);
    }

    /// Before anything else runs in a program whose calls can go round,
    /// have a fault at the end of the stack say `stack overflow` on
    /// standard error and end the program with status 3. The fault is
    /// handled on a stack of its own, at the top of the program's, which
    /// calls going deep reach last; Darwin reports it as `SIGSEGV` or
    /// `SIGBUS`. The kernel enters the handler through the trampoline
    /// `sigaction` names, which here is the handler itself, never returning.
    #[expect(
        clippy::too_many_lines,
        reason = "the handler's stack, its action, then the handler"
    )]
    fn report_stack_overflow(&mut self) {
        if !self.can_recurse() {
            return;
        }
        let handler = self.asm.label();
        let start = self.asm.label();
        // The handler's stack, then the `stack_t` naming it: where it
        // starts, its size, and flags.
        let stack = i64::try_from(SIGNAL_STACK_BYTES).expect("small");
        self.asm.add_imm(Reg::SP, Reg::SP, -stack, true);
        self.asm.add_imm(Reg::x(0), Reg::SP, 32, true);
        self.asm.store(MemWidth::B64, Reg::x(0), Reg::SP, 0);
        self.asm.mov_imm(Reg::x(0), SIGNAL_STACK_BYTES - 32);
        self.asm.store(MemWidth::B64, Reg::x(0), Reg::SP, 8);
        self.asm.store(MemWidth::B64, Reg::ZR, Reg::SP, 16);
        self.asm.mov(Reg::x(0), Reg::SP);
        self.asm.mov_imm(Reg::x(1), 0);
        self.syscall(SYS_SIGALTSTACK);
        // `struct __sigaction`: the handler, the trampoline, the mask and
        // the flags, laid over the `stack_t`, which the kernel has read.
        self.asm.push(Inst::Adr {
            dst: Reg::x(0),
            target: handler,
        });
        self.asm.store(MemWidth::B64, Reg::x(0), Reg::SP, 0);
        self.asm.store(MemWidth::B64, Reg::x(0), Reg::SP, 8);
        self.asm.mov_imm(Reg::x(0), SA_ONSTACK_SIGINFO << 32);
        self.asm.store(MemWidth::B64, Reg::x(0), Reg::SP, 16);
        for signal in [SIGSEGV, SIGBUS] {
            self.asm.mov_imm(Reg::x(0), signal);
            self.asm.mov(Reg::x(1), Reg::SP);
            self.asm.mov_imm(Reg::x(2), 0);
            self.syscall(SYS_SIGACTION);
        }
        self.asm.jump(start);
        // The trampoline is handed the handler, the style, the signal, the
        // `siginfo` and the context: whatever faulted ends the program,
        // saying so where it was the stack.
        self.asm.bind(handler);
        // The address that faulted, in the `siginfo`, less the stack
        // pointer it faulted at, in the context's thread state: a fault
        // within reach above the stack pointer is the stack running out.
        let other = self.asm.label();
        self.asm
            .load(MemWidth::B64, Reg::x(5), Reg::x(3), SIGINFO_ADDRESS);
        self.asm
            .load(MemWidth::B64, Reg::x(6), Reg::x(4), UCONTEXT_MCONTEXT);
        self.asm
            .load(MemWidth::B64, Reg::x(7), Reg::x(6), MCONTEXT_SP);
        self.asm
            .alu(Alu::Sub, Reg::x(5), Reg::x(5), Reg::x(7), true);
        self.asm.add_imm(Reg::x(5), Reg::x(5), 256, true);
        self.asm.shift(
            ShiftKind::Lsr,
            Reg::x(5),
            Reg::x(5),
            STACK_FAULT_REACH_BITS,
            true,
        );
        self.asm.push(Inst::JumpZero {
            reg: Reg::x(5),
            nonzero: true,
            wide: true,
            target: other,
        });
        self.asm.add_imm(Reg::SP, Reg::SP, -32, true);
        let message = STACK_OVERFLOW_MESSAGE;
        let (first, second) = message.split_at(8);
        let mut tail = [0u8; 8];
        tail[..second.len()].copy_from_slice(second);
        self.asm.mov_imm(
            Reg::x(0),
            u64::from_le_bytes(first.try_into().expect("eight bytes")),
        );
        self.asm.store(MemWidth::B64, Reg::x(0), Reg::SP, 0);
        self.asm.mov_imm(Reg::x(0), u64::from_le_bytes(tail));
        self.asm.store(MemWidth::B64, Reg::x(0), Reg::SP, 8);
        self.asm.mov_imm(Reg::x(0), 2);
        self.asm.mov(Reg::x(1), Reg::SP);
        self.asm
            .mov_imm(Reg::x(2), u64::try_from(message.len()).expect("short"));
        self.syscall(SYS_WRITE);
        self.asm.mov_imm(Reg::x(0), STACK_OVERFLOW_STATUS);
        self.syscall(SYS_EXIT);
        // Anything else faulting ends the program as it would have: the
        // signal's own action put back, and the signal raised again, which
        // the action asked for, not deferring it, lets through at once.
        self.asm.bind(other);
        self.asm.mov(Reg::x(19), Reg::x(2));
        self.asm.add_imm(Reg::SP, Reg::SP, -32, true);
        for offset in [0, 8, 16] {
            self.asm.store(MemWidth::B64, Reg::ZR, Reg::SP, offset);
        }
        for signal in [SIGSEGV, SIGBUS] {
            self.asm.mov_imm(Reg::x(0), signal);
            self.asm.mov(Reg::x(1), Reg::SP);
            self.asm.mov_imm(Reg::x(2), 0);
            self.syscall(SYS_SIGACTION);
        }
        self.syscall(SYS_GETPID);
        self.asm.mov(Reg::x(1), Reg::x(19));
        self.syscall(SYS_KILL);
        self.asm.bind(start);
    }

    /// `svc` with the call's number in x16.
    fn syscall(&mut self, number: u64) {
        self.asm.mov_imm(COPY, number);
        self.asm.svc();
    }

    /// `svc`, then `-errno` where the carry says the call failed.
    fn syscall_with_errno(&mut self, number: u64) {
        self.syscall(number);
        // csneg x0, x0, x0, cc
        self.asm.push(Inst::Raw(0xDA80_3400));
    }

    /// Constants read only by an instruction that takes them in as a
    /// number of its own.
    #[expect(
        clippy::too_many_lines,
        reason = "one test per instruction taking a number"
    )]
    fn foldable_constants(&self) -> Vec<bool> {
        let mut folded = vec![false; self.selected.widths.len()];
        for block in &self.selected.blocks {
            for &id in &self.selected.order[block.instructions.range()] {
                let inst = self.selected.instructions[id];
                let operands = &self.selected.operands[inst.operands.range()];
                let candidate = match (inst.opcode, inst.immediate) {
                    (Opcode::Monus, Immediate::Bits(bits)) => {
                        operands.get(1).copied().filter(|&value| {
                            self.constant(value).is_some_and(|number| {
                                add_immediate(number & crate::machine::mask(bits > 32)).is_some()
                            })
                        })
                    }
                    (
                        Opcode::Add | Opcode::Subtract | Opcode::Equal | Opcode::Below,
                        Immediate::Bits(bits),
                    ) => operands.get(1).copied().filter(|&value| {
                        self.constant(value).is_some_and(|number| {
                            let mask = crate::machine::mask(bits > 32);
                            let number = number & mask;
                            add_immediate(number).is_some()
                                || add_immediate(number.wrapping_neg() & mask).is_some()
                                || (inst.opcode == Opcode::Below && number.is_power_of_two())
                        })
                    }),
                    (Opcode::And | Opcode::Or | Opcode::Xor, Immediate::Bits(bits)) => {
                        operands.get(1).copied().filter(|&value| {
                            self.constant(value).is_some_and(|number| {
                                logical_immediate(number, bits > 32).is_some()
                            })
                        })
                    }
                    (Opcode::Multiply, _) => operands
                        .get(1)
                        .copied()
                        .filter(|&value| self.constant(value).and_then(multiplier).is_some()),
                    (Opcode::ShiftUp | Opcode::ShiftDown, _) => operands
                        .get(1)
                        .copied()
                        .filter(|&value| self.constant(value).is_some_and(|number| number < 64)),
                    (Opcode::Store, _) => operands
                        .get(1)
                        .copied()
                        .filter(|&value| self.constant(value) == Some(0)),
                    _ => None,
                };
                if let Some(value) = candidate
                    && self.uses.operands[value.index()] == 1
                {
                    folded[value.index()] = true;
                }
            }
        }
        folded
    }

    /// The number a value is, where a constant defines it.
    fn constant(&self, value: VReg) -> Option<u64> {
        let definition = self.uses.definitions[value.index()]?;
        let inst = self.selected.instructions[definition];
        match (inst.opcode, inst.immediate) {
            (Opcode::Constant, Immediate::Integer(number)) => Some(number),
            _ => None,
        }
    }

    /// Which blocks end with a call whose answers are the function's, to a
    /// function reading nothing from its caller's frame: the call is a
    /// jump, and needs no link register kept.
    #[expect(clippy::too_many_lines, reason = "each condition a tail call keeps")]
    fn tail_blocks(&self) -> Vec<bool> {
        let mut incoming = vec![false; self.function_labels.len()];
        let mut results = vec![false; self.function_labels.len()];
        for block in &self.selected.blocks {
            for &id in &self.selected.order[block.instructions.range()] {
                match self.selected.instructions[id].opcode {
                    Opcode::LoadIncoming => incoming[block.owner.index()] = true,
                    Opcode::StoreIncoming => results[block.owner.index()] = true,
                    _ => {}
                }
            }
        }
        self.selected
            .blocks
            .iter()
            .map(|block| {
                let Terminator::Return { values, registers } = block.terminator else {
                    return false;
                };
                if registers.len() == 1 || results[block.owner.index()] {
                    // The entry's return leaves the program.
                    return false;
                }
                let order = &self.selected.order[block.instructions.range()];
                let Some(call_at) = order
                    .iter()
                    .rposition(|&id| self.selected.instructions[id].opcode == Opcode::Call)
                else {
                    return false;
                };
                let call = self.selected.instructions[order[call_at]];
                let Immediate::Function(callee) = call.immediate else {
                    return false;
                };
                if incoming[callee.index()] {
                    return false;
                }
                let mut call_results: Vec<VReg> = call.result.into_iter().collect();
                for &id in &order[call_at + 1..] {
                    let inst = self.selected.instructions[id];
                    if inst.opcode != Opcode::CallResult {
                        return false;
                    }
                    call_results.extend(inst.result);
                }
                self.selected.operands[values.range()] == call_results[..]
            })
            .collect()
    }

    fn calling_functions(&self) -> Vec<bool> {
        let mut calls = vec![false; self.function_labels.len()];
        for (id, block) in self.selected.blocks.iter_enumerated() {
            let order = &self.selected.order[block.instructions.range()];
            let mut count = order
                .iter()
                .filter(|&&inst| self.selected.instructions[inst].opcode == Opcode::Call)
                .count();
            if self.tail_calls[id.index()] {
                count -= 1;
            }
            if count > 0 {
                calls[block.owner.index()] = true;
            }
        }
        calls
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

    /// How many bits `value` can take: what its class says, or fewer
    /// where what made it says so.
    fn significant_bits(&self, value: VReg) -> u16 {
        self.significant_bits_within(value, 8)
    }

    fn significant_bits_within(&self, value: VReg, depth: u8) -> u16 {
        let width = self.selected.widths[value.index()];
        let Some(definition) = self.uses.definitions[value.index()] else {
            return width;
        };
        if depth == 0 {
            return width;
        }
        let inst = self.selected.instructions[definition];
        let operands = &self.selected.operands[inst.operands.range()];
        let operand_bits = |at: usize| self.significant_bits_within(operands[at], depth - 1);
        let found = match (inst.opcode, inst.immediate) {
            (Opcode::Constant, Immediate::Integer(number)) => {
                u16::try_from(64 - number.leading_zeros()).expect("a few bits")
            }
            (Opcode::Load, Immediate::Memory { width, .. }) => match width {
                Width::Byte => 8,
                Width::Bits16 => 16,
                Width::Bits32 => 32,
                Width::Word => 64,
            },
            (Opcode::And | Opcode::Modulo, _) => operand_bits(0).min(operand_bits(1)),
            (Opcode::Or | Opcode::Xor, _) => operand_bits(0).max(operand_bits(1)),
            (Opcode::Convert, Immediate::Bits(bits)) => operand_bits(0).min(bits),
            (Opcode::Convert, Immediate::None) | (Opcode::Monus | Opcode::Divide, _) => {
                operand_bits(0)
            }
            (Opcode::Shift, Immediate::Shift { up: false, by, .. }) => {
                operand_bits(0).saturating_sub(u16::from(by))
            }
            (Opcode::Shift, Immediate::Shift { up: true, by, .. }) => {
                operand_bits(0).saturating_add(u16::from(by))
            }
            (_, Immediate::Rotate { bits, .. }) => bits,
            (Opcode::Equal | Opcode::Below, _) => 1,
            (Opcode::CountBits, _) => 7,
            _ => width,
        };
        found.min(width)
    }

    fn is_branch_only_result(&self, points: &InstPoints, result: VReg) -> bool {
        let block = self.selected.blocks[self.block_at(points.late)];
        let is_last = self.selected.order[block.instructions.range()]
            .last()
            .is_some_and(|&instruction| instruction == points.instruction);
        let is_condition =
            matches!(block.terminator, Terminator::Branch { condition, .. } if condition == result);
        is_last && is_condition && self.uses.operands[result.index()] == 1
    }

    fn layout_frames(&self) -> Result<Vec<Frame>, String> {
        let mut frames = vec![Frame::default(); self.allocation.spill_slots.len()];
        let mut incoming = vec![0u32; frames.len()];
        for block in &self.selected.blocks {
            for &id in &self.selected.order[block.instructions.range()] {
                let inst = self.selected.instructions[id];
                let Immediate::Slot(slot) = inst.immediate else {
                    continue;
                };
                let count = slot
                    .checked_add(1)
                    .ok_or("aarch64 call area is too large")?;
                let area = match inst.opcode {
                    Opcode::LoadOutgoing | Opcode::StoreOutgoing => {
                        &mut frames[block.owner.index()].outgoing
                    }
                    _ => &mut incoming[block.owner.index()],
                };
                *area = (*area).max(count);
            }
        }
        for (owner, frame) in frames.iter_mut().enumerate() {
            let words = u64::from(frame.outgoing)
                + u64::from(self.allocation.spill_slots[owner])
                + u64::try_from(self.saved[owner].len()).expect("a few registers");
            let bytes = (words * 8).div_ceil(16) * 16;
            if bytes >= 1 << 24 {
                return Err("aarch64 stack frame is too large".to_owned());
            }
            frame.bytes = u32::try_from(bytes).expect("a checked frame");
            frame.incoming = incoming[owner];
        }
        Ok(frames)
    }

    fn frame_bytes(&self, owner: FunctionId) -> u32 {
        self.frames[owner.index()].bytes
    }

    fn can_tail_call(&self, label: Label) -> bool {
        self.function_labels
            .iter()
            .position(|&start| start == Some(label))
            .is_some_and(|function| self.frames[function].incoming == 0)
    }

    /// Where slot `slot` of `owner`'s own lies from the stack pointer.
    fn slot_offset(&self, owner: FunctionId, slot: u32) -> i64 {
        i64::from(self.frames[owner.index()].outgoing + slot) * 8
    }

    fn open_frame(&mut self, owner: FunctionId) {
        let bytes = self.frame_bytes(owner);
        if bytes > 0 {
            self.asm.add_imm(Reg::SP, Reg::SP, -i64::from(bytes), true);
        }
        self.keep_for_caller(owner, Keeping::Save);
    }

    fn close_frame(&mut self, owner: FunctionId) {
        self.keep_for_caller(owner, Keeping::Restore);
        let bytes = self.frame_bytes(owner);
        if bytes > 0 {
            self.asm.add_imm(Reg::SP, Reg::SP, i64::from(bytes), true);
        }
    }

    /// Put what `owner` keeps for its caller in its frame, two at a time
    /// where they can be, or back.
    fn keep_for_caller(&mut self, owner: FunctionId, keeping: Keeping) {
        let first = self.spill_slots(owner);
        let saved = self.saved.get(owner.index()).cloned().unwrap_or_default();
        let mut at = 0;
        while at < saved.len() {
            let offset = self.slot_offset(owner, first + u32::try_from(at).expect("few"));
            if at + 1 < saved.len() && offset % 8 == 0 && (-512..504).contains(&offset) {
                let offset = i32::try_from(offset).expect("small");
                let (first, second) = (saved[at], saved[at + 1]);
                self.asm.push(match keeping {
                    Keeping::Save => Inst::StorePair {
                        first,
                        second,
                        offset,
                    },
                    Keeping::Restore => Inst::LoadPair {
                        first,
                        second,
                        offset,
                    },
                });
                at += 2;
            } else {
                match keeping {
                    Keeping::Save => self.asm.store(MemWidth::B64, saved[at], Reg::SP, offset),
                    Keeping::Restore => self.asm.load(MemWidth::B64, saved[at], Reg::SP, offset),
                }
                at += 1;
            }
        }
    }

    /// For each function but the entry, the registers a call leaves alone
    /// that it puts anything in, and the link register where it calls.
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
                let mut kept: Vec<Reg> = CALLEE_SAVED
                    .into_iter()
                    .filter(|&reg| used[owner].contains(reg))
                    .collect();
                if self.calls.get(owner).copied().unwrap_or(false) {
                    kept.push(Reg::LR);
                }
                kept
            })
            .collect()
    }

    /// Which blocks run with their function's frame open; see the x86-64
    /// backend, whose rule this is, with a call also needing the frame,
    /// where the link register is kept.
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
            let order = &self.selected.order[block.instructions.range()];
            let calls = order
                .iter()
                .filter(|&&id| self.selected.instructions[id].opcode == Opcode::Call)
                .count()
                > usize::from(self.tail_calls[layout.block.index()]);
            needs[layout.block.index()] = block.owner == entry
                || self.frame_bytes(block.owner) == 0
                || calls
                || touching[last + 1] > touching[first]
                || order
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

    fn spill_slots(&self, owner: FunctionId) -> u32 {
        self.allocation.spill_slots[owner.index()]
    }

    fn copy_temporary(&self, owner: FunctionId, copies: &[ParallelCopy<Reg>]) -> Option<CopyPlace> {
        match parallel_copy::temporary(copies, Some(COPY)) {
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
            let offset = self.slot_offset(owner, slot);
            self.asm.store(MemWidth::B64, reg, Reg::SP, offset);
        }
    }

    fn frame_offset(&self, owner: FunctionId, slot: FrameSlot) -> i64 {
        self.slot_offset(owner, slot.number())
    }

    fn emit_moves(&mut self, moves: &[PlannedMove], owner: FunctionId) {
        for movement in moves {
            let CopySource::Place(source) = movement.source();
            match (source, movement.destination()) {
                (Place::Register(src), Place::Register(dst)) => self.asm.mov(dst, src),
                (Place::Frame(src), Place::Register(dst)) => {
                    let offset = self.frame_offset(owner, src);
                    self.asm.load(MemWidth::B64, dst, Reg::SP, offset);
                }
                (Place::Register(src), Place::Frame(dst)) => {
                    let offset = self.frame_offset(owner, dst);
                    self.asm.store(MemWidth::B64, src, Reg::SP, offset);
                }
                (Place::Frame(src), Place::Frame(dst)) if src != dst => {
                    let from = self.frame_offset(owner, src);
                    let to = self.frame_offset(owner, dst);
                    self.asm.load(MemWidth::B64, COPY, Reg::SP, from);
                    self.asm.store(MemWidth::B64, COPY, Reg::SP, to);
                }
                _ => {}
            }
        }
    }

    #[expect(clippy::too_many_lines, reason = "one expansion per selected opcode")]
    fn emit_instruction(&mut self, points: &InstPoints) -> Result<(), String> {
        let inst = self.selected.instructions[points.instruction];
        let operands = &self.selected.operands[inst.operands.range()];
        let uses = &self.allocation.operands[inst.operands.range()];
        let reg = |at: usize| match uses[at] {
            Location::Register(reg) => Ok(reg),
            Location::Spill(_) => Err("aarch64 instruction operand is spilled".to_owned()),
        };
        let result_reg = self.allocation.results[points.instruction.index()]
            .map(|location| match location {
                Location::Register(reg) => Ok(reg),
                Location::Spill(_) => Err("aarch64 instruction result is spilled".to_owned()),
            })
            .transpose()?;
        let result = || result_reg.ok_or_else(|| "aarch64 instruction has no result".to_owned());
        // A number its reader takes in as its own, or as the zero register.
        let right = |at: usize| -> Result<Result<Reg, u64>, String> {
            let value = operands[at];
            if self.folded[value.index()] {
                Ok(Err(self.constant(value).expect("a folded constant")))
            } else {
                reg(at).map(Ok)
            }
        };
        match (inst.opcode, inst.immediate) {
            (Opcode::Constant, Immediate::Integer(value)) => {
                if !inst
                    .result
                    .is_some_and(|result| self.folded[result.index()])
                {
                    self.asm.mov_imm(result()?, value);
                }
            }
            (Opcode::AddOffset, Immediate::Integer(value)) => {
                self.asm
                    .add_imm(result()?, reg(0)?, value.cast_signed(), true);
            }
            (Opcode::FloatConstant, Immediate::Integer(value)) => {
                self.asm.mov_imm(result()?, value);
            }
            (Opcode::DataAddress, Immediate::Data(data)) => self.asm.data_address(result()?, data),
            (Opcode::Add | Opcode::Subtract, Immediate::Bits(bits)) => {
                let wide = bits > 32;
                let sub = inst.opcode == Opcode::Subtract;
                match right(1)? {
                    Ok(source) => self.asm.alu(
                        if sub { Alu::Sub } else { Alu::Add },
                        result()?,
                        reg(0)?,
                        source,
                        wide,
                    ),
                    Err(number) => {
                        let number = (number & crate::machine::mask(wide)).cast_signed();
                        let number = if wide {
                            number
                        } else {
                            i64::from(u32::try_from(number & 0xFFFF_FFFF).expect("32 bits"))
                        };
                        self.asm.add_imm(
                            result()?,
                            reg(0)?,
                            if sub { -number } else { number },
                            wide,
                        );
                    }
                }
            }
            (Opcode::And | Opcode::Or | Opcode::Xor, Immediate::Bits(bits)) => {
                let wide = bits > 32;
                let op = match inst.opcode {
                    Opcode::And => Alu::And,
                    Opcode::Or => Alu::Orr,
                    _ => Alu::Eor,
                };
                match right(1)? {
                    Ok(source) => self.asm.alu(op, result()?, reg(0)?, source, wide),
                    Err(number) => self.asm.logic_imm(op, result()?, reg(0)?, number, wide),
                }
            }
            (Opcode::Monus, Immediate::Bits(bits)) => {
                let wide = bits > 32;
                let dst = result()?;
                match right(1)? {
                    Ok(source) => self.asm.alu(Alu::Subs, dst, reg(0)?, source, wide),
                    Err(number) => {
                        let AddImmediate { imm, high } =
                            add_immediate(number & crate::machine::mask(wide))
                                .expect("a folded number fits");
                        self.asm.push(Inst::AddImm {
                            dst,
                            left: reg(0)?,
                            imm,
                            high,
                            sub: true,
                            flags: true,
                            wide,
                        });
                    }
                }
                // Nothing borrowed, carry set, means the difference stands.
                self.asm.push(Inst::Select {
                    dst,
                    left: dst,
                    right: Reg::ZR,
                    cond: Cond::Hs,
                    increment: false,
                    wide,
                });
            }
            (Opcode::Multiply, Immediate::Bits(bits)) => {
                let wide = bits > 32;
                match right(1)? {
                    Ok(source) => self.asm.push(Inst::MulAdd {
                        dst: result()?,
                        left: reg(0)?,
                        right: source,
                        add: Reg::ZR,
                        sub: false,
                        wide,
                    }),
                    Err(number) => {
                        let shape = multiplier(number).expect("a folded multiplier");
                        self.multiply_by(result()?, reg(0)?, shape, wide);
                    }
                }
            }
            (Opcode::MultiplyHigh, _) => self.asm.push(Inst::UMulHigh {
                dst: result()?,
                left: reg(0)?,
                right: reg(1)?,
            }),
            (Opcode::Divide | Opcode::Modulo, _) => {
                let wide = self
                    .significant_bits(operands[0])
                    .max(self.significant_bits(operands[1]))
                    > 32;
                let (dividend, divisor) = (reg(0)?, reg(1)?);
                if inst.opcode == Opcode::Divide {
                    self.asm.push(Inst::UDiv {
                        dst: result()?,
                        left: dividend,
                        right: divisor,
                        wide,
                    });
                } else {
                    // A remainder by nought is the dividend, as `udiv`
                    // answers nought.
                    self.asm.push(Inst::UDiv {
                        dst: ADDRESS_SCRATCH,
                        left: dividend,
                        right: divisor,
                        wide,
                    });
                    self.asm.push(Inst::MulAdd {
                        dst: result()?,
                        left: ADDRESS_SCRATCH,
                        right: divisor,
                        add: dividend,
                        sub: true,
                        wide,
                    });
                }
            }
            (Opcode::ShiftUp | Opcode::ShiftDown, _) => {
                let kind = if inst.opcode == Opcode::ShiftUp {
                    ShiftKind::Lsl
                } else {
                    ShiftKind::Lsr
                };
                match right(1)? {
                    Ok(by) => self.asm.push(Inst::ShiftReg {
                        kind,
                        dst: result()?,
                        src: reg(0)?,
                        by,
                        wide: true,
                    }),
                    Err(by) => {
                        self.asm.shift(
                            kind,
                            result()?,
                            reg(0)?,
                            u8::try_from(by).expect("below 64"),
                            true,
                        );
                    }
                }
            }
            (Opcode::RotateLeft, Immediate::Rotate { bits, by }) => {
                self.rotate(
                    result()?,
                    reg(0)?,
                    bits,
                    by.map_or_else(|| reg(1).map(Err), |by| Ok(Ok(by)))?,
                );
            }
            (Opcode::CountBits, Immediate::Count(count)) => {
                self.count_bits(count, result()?, reg(0)?);
            }
            (Opcode::Equal | Opcode::Below | Opcode::FloatNotAbove, Immediate::Bits(bits)) => {
                let mut below_by_bits = false;
                let cond = if inst.opcode == Opcode::FloatNotAbove {
                    self.asm.push(Inst::FloatCompare {
                        double: bits > 32,
                        left: reg(0)?,
                        right: reg(1)?,
                    });
                    Cond::Le
                } else {
                    let wide = bits > 32;
                    match right(1)? {
                        Ok(source) => self.asm.compare(reg(0)?, source, wide),
                        Err(number)
                            if inst.opcode == Opcode::Below
                                && number.is_power_of_two()
                                && number > 1 =>
                        {
                            // Below a power of two is no bit set from its
                            // own up: one `tst`.
                            let mask = !(number - 1) & crate::machine::mask(wide);
                            self.asm.push(Inst::LogicImm {
                                op: Alu::Ands,
                                dst: Reg::ZR,
                                left: reg(0)?,
                                imm: mask,
                                wide,
                            });
                            below_by_bits = true;
                        }
                        Err(number) => {
                            self.asm.compare_imm(
                                reg(0)?,
                                number & crate::machine::mask(wide),
                                wide,
                            );
                        }
                    }
                    if inst.opcode == Opcode::Equal || below_by_bits {
                        Cond::Eq
                    } else {
                        Cond::Lo
                    }
                };
                let value = inst.result.expect("a compared result");
                if self.is_branch_only_result(points, value) {
                    self.pending_comparison = Some((value, cond));
                } else {
                    self.asm.set_if(cond, result()?);
                }
            }
            (
                Opcode::Load,
                Immediate::Memory {
                    width,
                    offset,
                    scale,
                },
            ) => {
                let index = if operands.len() == 2 {
                    Some(reg(1)?)
                } else {
                    None
                };
                let address = self.address(width, reg(0)?, index, scale, offset);
                self.asm.push(Inst::Load {
                    width: memory_width(width),
                    dst: result()?,
                    address,
                });
            }
            (
                Opcode::Store,
                Immediate::Memory {
                    width,
                    offset,
                    scale,
                },
            ) => {
                let index = if operands.len() == 3 {
                    Some(reg(2)?)
                } else {
                    None
                };
                let src = right(1)?.unwrap_or(Reg::ZR);
                let address = self.address(width, reg(0)?, index, scale, offset);
                self.asm.push(Inst::Store {
                    width: memory_width(width),
                    src,
                    address,
                });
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
                let offset = i64::from(slot) * 8
                    + if incoming {
                        i64::from(self.frame_bytes(owner))
                    } else {
                        0
                    };
                if matches!(inst.opcode, Opcode::LoadIncoming | Opcode::LoadOutgoing) {
                    self.asm.load(MemWidth::B64, result()?, Reg::SP, offset);
                } else {
                    self.asm.store(MemWidth::B64, reg(0)?, Reg::SP, offset);
                }
            }
            (Opcode::CallResult, _) => {}
            (Opcode::Convert, Immediate::None) => self.asm.mov(result()?, reg(0)?),
            (Opcode::Convert, Immediate::Bits(bits)) => {
                let (dst, src) = (result()?, reg(0)?);
                if bits < self.significant_bits(operands[0]) && !dst.is_vector() && !src.is_vector()
                {
                    self.asm.narrow(dst, src, bits);
                } else {
                    self.asm.mov(dst, src);
                }
            }
            (Opcode::Shift, Immediate::Shift { up, by, bits }) => {
                let (dst, src) = (result()?, reg(0)?);
                let wide = bits.max(self.significant_bits(operands[0])) > 32;
                if by == 0 {
                    self.asm.mov(dst, src);
                } else if by >= 64 {
                    self.asm.mov(dst, Reg::ZR);
                } else {
                    self.asm.shift(
                        if up { ShiftKind::Lsl } else { ShiftKind::Lsr },
                        dst,
                        src,
                        by,
                        wide || by >= 32,
                    );
                }
            }
            (Opcode::Float, Immediate::Float(float)) => {
                use barb::float::{Format, Operation};
                let op = match float.operation {
                    Operation::Add => FloatOp::Add,
                    Operation::Sub => FloatOp::Sub,
                    Operation::Mul => FloatOp::Mul,
                    Operation::Div => FloatOp::Div,
                    Operation::Sqrt => FloatOp::Sqrt,
                };
                let left = reg(0)?;
                let right = if float.operation.arity() == 2 {
                    reg(1)?
                } else {
                    left
                };
                self.asm.push(Inst::Float {
                    op,
                    double: float.format == Format::Binary64,
                    dst: result()?,
                    left,
                    right,
                });
            }
            (Opcode::Call, Immediate::Function(function)) => {
                let target = self
                    .function_labels
                    .get(function.index())
                    .and_then(|label| *label)
                    .ok_or_else(|| format!("aarch64 call has no body for {function:?}"))?;
                self.asm.push(Inst::Call { target });
            }
            (Opcode::Write, _) => {
                self.asm.mov_imm(Reg::x(0), 1);
                self.syscall(SYS_WRITE);
            }
            (Opcode::WriteFd | Opcode::ReadFd | Opcode::CloseFd, _) => {
                let number = match inst.opcode {
                    Opcode::WriteFd => SYS_WRITE,
                    Opcode::ReadFd => SYS_READ,
                    _ => SYS_CLOSE,
                };
                self.syscall_with_errno(number);
            }
            (Opcode::Random, _) => {
                // `getentropy` fills at most 256 bytes and answers nought:
                // as many as asked, up to that, are answered as filled.
                self.asm.compare_imm(Reg::x(1), ENTROPY_MAX_BYTES, true);
                self.asm.mov_imm(Reg::x(2), ENTROPY_MAX_BYTES);
                self.asm.push(Inst::Select {
                    dst: Reg::x(1),
                    left: Reg::x(1),
                    right: Reg::x(2),
                    cond: Cond::Ls,
                    increment: false,
                    wide: true,
                });
                self.asm.mov(Reg::x(3), Reg::x(1));
                self.syscall_with_errno(SYS_GETENTROPY);
                self.asm.compare_imm(Reg::x(0), 0, true);
                // Nought, or `-errno`: the count where it is nought.
                self.asm.push(Inst::Select {
                    dst: Reg::x(0),
                    left: Reg::x(3),
                    right: Reg::x(0),
                    cond: Cond::Eq,
                    increment: false,
                    wide: true,
                });
            }
            (Opcode::OpenAt, _) => {
                // The name, its length, how it is opened, and who may read
                // or write what it makes.
                self.asm.mov(Reg::x(1), Reg::x(0));
                self.asm.mov_imm(Reg::x(0), AT_FDCWD);
                self.syscall_with_errno(SYS_OPENAT);
            }
            (Opcode::Digits, Immediate::Run(run)) => crate::runs::emit(&mut self.asm, run),
            (Opcode::Syscall, Immediate::Integer(number)) => self.syscall_with_errno(number),
            (Opcode::PollerChange, _) => {
                // The poller, an operation and a descriptor Linux's call
                // reads, which the changes say here, and the changes:
                // kevent(kq, changes, changes / 32, NULL, 0, NULL).
                self.asm.mov(Reg::x(1), Reg::x(3));
                self.asm
                    .shift(ShiftKind::Lsr, Reg::x(2), Reg::x(4), KEVENT_SHIFT, true);
                for n in 3..6 {
                    self.asm.mov_imm(Reg::x(n), 0);
                }
                self.syscall_with_errno(SYS_KEVENT);
            }
            (Opcode::PollerWait, _) => self.poller_wait(),
            (Opcode::Exit, _) => self.syscall(SYS_EXIT),
            (Opcode::Clock, _) => self.clock_named(),
            (Opcode::Sleep, _) => self.sleep(),
            (Opcode::Grow, _) => {
                self.asm.mov_imm(Reg::x(0), 0);
                self.asm.mov_imm(Reg::x(2), PROT_READ_WRITE);
                self.asm.mov_imm(Reg::x(3), MAP_PRIVATE_ANONYMOUS);
                self.asm.mov_imm(Reg::x(4), u64::MAX);
                self.asm.mov_imm(Reg::x(5), 0);
                self.syscall_with_errno(SYS_MMAP);
            }
            (Opcode::ArgumentCount | Opcode::ArgumentVector, Immediate::Data(slot)) => {
                let dst = result()?;
                self.asm.data_address(dst, slot);
                let offset = if inst.opcode == Opcode::ArgumentCount {
                    0
                } else {
                    8
                };
                self.asm.load(MemWidth::B64, dst, dst, offset);
            }
            (Opcode::ReadByte, _) => {
                self.asm.add_imm(Reg::SP, Reg::SP, -16, true);
                self.asm.store(MemWidth::B64, Reg::ZR, Reg::SP, 0);
                self.asm.mov_imm(Reg::x(0), 0);
                self.asm.mov(Reg::x(1), Reg::SP);
                self.asm.mov_imm(Reg::x(2), 1);
                self.syscall_with_errno(SYS_READ);
                self.asm.load(MemWidth::B8, Reg::x(1), Reg::SP, 0);
                self.asm.add_imm(Reg::x(1), Reg::x(1), 1, false);
                self.asm.compare_imm(Reg::x(0), 1, true);
                self.asm.push(Inst::Select {
                    dst: Reg::x(0),
                    left: Reg::x(1),
                    right: Reg::ZR,
                    cond: Cond::Eq,
                    increment: false,
                    wide: true,
                });
                self.asm.add_imm(Reg::SP, Reg::SP, 16, true);
            }
            (opcode, immediate) => {
                return Err(format!(
                    "aarch64 has no expansion of {opcode:?} with {immediate:?}"
                ));
            }
        }
        // A single bit taken out of a register, which a branch may test
        // where it is instead: see [`Lowering::emit_terminator`].
        self.extracted_bit = inst.result.zip(result_reg).and_then(|(value, dst)| {
            let (source, bit) = match self.asm.last()? {
                Inst::LogicImm {
                    op: Alu::And,
                    dst: written,
                    left,
                    imm,
                    ..
                } if written == dst && imm.is_power_of_two() => (left, imm.trailing_zeros()),
                Inst::Bitfield {
                    signed: false,
                    dst: written,
                    src,
                    immr,
                    imms,
                    ..
                } if written == dst && immr == imms => (src, u32::from(immr)),
                _ => return None,
            };
            Some(ExtractedBit {
                length: self.asm.code.insts().len(),
                value,
                source,
                bit: u8::try_from(bit).ok()?,
            })
        });
        Ok(())
    }

    /// `src` times a number of [`Multiplier`]'s shape, by shifts and sums.
    fn multiply_by(&mut self, dst: Reg, src: Reg, shape: Multiplier, wide: bool) {
        let sum = |asm: &mut Builder, op, left, by| {
            asm.push(Inst::Alu {
                op,
                dst,
                left,
                right: src,
                shift: ShiftKind::Lsl,
                by,
                wide,
            });
        };
        match shape {
            Multiplier::Zero => self.asm.mov(dst, Reg::ZR),
            Multiplier::Power(0) => self.asm.mov(dst, src),
            Multiplier::Power(by) => self.asm.shift(ShiftKind::Lsl, dst, src, by, wide),
            Multiplier::PowerPlusOne { by, then } => {
                sum(&mut self.asm, Alu::Add, src, by);
                if then > 0 {
                    self.asm.shift(ShiftKind::Lsl, dst, dst, then, wide);
                }
            }
            Multiplier::PowerLessOne { by, then } => {
                // x * (2^k - 1) is x less x shifted up, negated.
                sum(&mut self.asm, Alu::Sub, src, by);
                self.asm.alu(Alu::Sub, dst, Reg::ZR, dst, wide);
                if then > 0 {
                    self.asm.shift(ShiftKind::Lsl, dst, dst, then, wide);
                }
            }
        }
    }

    /// `kevent` waiting on the poller in x0 for no longer than the
    /// milliseconds in x1, writing as many events as the buffer at x2 of
    /// x3 bytes holds: how many bytes they fill, or `-errno`. The timeout
    /// is a `timespec` on the stack.
    #[expect(clippy::too_many_lines, reason = "one step per instruction")]
    fn poller_wait(&mut self) {
        let (timeout, seconds, rest) = (Reg::x(1), Reg::x(6), Reg::x(7));
        self.asm.mov_imm(rest, 1000);
        self.asm.push(Inst::UDiv {
            dst: seconds,
            left: timeout,
            right: rest,
            wide: true,
        });
        self.asm.push(Inst::MulAdd {
            dst: rest,
            left: seconds,
            right: rest,
            add: timeout,
            sub: true,
            wide: true,
        });
        self.asm.mov_imm(Reg::x(5), 1_000_000);
        self.asm.push(Inst::MulAdd {
            dst: rest,
            left: rest,
            right: Reg::x(5),
            add: Reg::ZR,
            sub: false,
            wide: true,
        });
        self.asm.add_imm(Reg::SP, Reg::SP, -16, true);
        self.asm.store(MemWidth::B64, seconds, Reg::SP, 0);
        self.asm.store(MemWidth::B64, rest, Reg::SP, 8);
        // kevent(kq, NULL, 0, buffer, bytes / 32, &timeout)
        self.asm
            .shift(ShiftKind::Lsr, Reg::x(4), Reg::x(3), KEVENT_SHIFT, true);
        self.asm.mov(Reg::x(3), Reg::x(2));
        self.asm.mov_imm(Reg::x(1), 0);
        self.asm.mov_imm(Reg::x(2), 0);
        self.asm.mov(Reg::x(5), Reg::SP);
        self.syscall_with_errno(SYS_KEVENT);
        self.asm.add_imm(Reg::SP, Reg::SP, 16, true);
        // A count of events, as the bytes they fill; `-errno` stays.
        let done = self.asm.label();
        self.asm.push(Inst::TestBit {
            reg: Reg::x(0),
            bit: 63,
            set: true,
            target: done,
        });
        self.asm
            .shift(ShiftKind::Lsl, Reg::x(0), Reg::x(0), KEVENT_SHIFT, true);
        self.asm.bind(done);
    }

    /// The monotonic clock in x0, in nanoseconds: the system counter over
    /// its frequency, whole seconds and the rest apart so that nothing
    /// overflows. Writes x1 to x4.
    #[expect(clippy::too_many_lines, reason = "one step per instruction")]
    fn clock(&mut self) {
        self.asm.push(Inst::Raw(0xD53B_E040)); // mrs x0, cntvct_el0
        self.asm.push(Inst::Raw(0xD53B_E001)); // mrs x1, cntfrq_el0
        let (ticks, frequency, seconds, rest, billion) =
            (Reg::x(0), Reg::x(1), Reg::x(2), Reg::x(3), Reg::x(4));
        self.asm.push(Inst::UDiv {
            dst: seconds,
            left: ticks,
            right: frequency,
            wide: true,
        });
        self.asm.push(Inst::MulAdd {
            dst: rest,
            left: seconds,
            right: frequency,
            add: ticks,
            sub: true,
            wide: true,
        });
        self.asm.mov_imm(billion, NANOS_PER_SECOND);
        self.asm.push(Inst::MulAdd {
            dst: rest,
            left: rest,
            right: billion,
            add: Reg::ZR,
            sub: false,
            wide: true,
        });
        self.asm.push(Inst::UDiv {
            dst: rest,
            left: rest,
            right: frequency,
            wide: true,
        });
        self.asm.push(Inst::MulAdd {
            dst: Reg::x(0),
            left: seconds,
            right: billion,
            add: rest,
            sub: false,
            wide: true,
        });
    }

    /// The clock x0 names, in x0, in nanoseconds: 0 is the wall clock,
    /// nanoseconds after the Unix epoch, and any other the monotonic one.
    fn clock_named(&mut self) {
        let monotonic = self.asm.label();
        let done = self.asm.label();
        self.asm.compare_imm(Reg::x(0), 0, true);
        self.asm.jump_if(Cond::Ne, monotonic);
        self.wall_clock();
        self.asm.jump(done);
        self.asm.bind(monotonic);
        self.clock();
        self.asm.bind(done);
    }

    /// The wall clock in x0, in nanoseconds after the Unix epoch:
    /// `gettimeofday` writing a `timeval` on the stack, its seconds and
    /// microseconds, which is all the precision Darwin's realtime clock
    /// has. Writes x1 to x2.
    fn wall_clock(&mut self) {
        self.asm.add_imm(Reg::SP, Reg::SP, -16, true);
        self.asm.mov(Reg::x(0), Reg::SP);
        self.asm.mov_imm(Reg::x(1), 0);
        self.asm.mov_imm(Reg::x(2), 0);
        self.syscall(SYS_GETTIMEOFDAY);
        self.asm.load(MemWidth::B64, Reg::x(0), Reg::SP, 0);
        self.asm.load(MemWidth::B32, Reg::x(1), Reg::SP, 8);
        self.asm.add_imm(Reg::SP, Reg::SP, 16, true);
        self.asm.mov_imm(Reg::x(2), NANOS_PER_SECOND);
        self.asm.push(Inst::MulAdd {
            dst: Reg::x(0),
            left: Reg::x(0),
            right: Reg::x(2),
            add: Reg::ZR,
            sub: false,
            wide: true,
        });
        self.asm.mov_imm(Reg::x(2), 1000);
        self.asm.push(Inst::MulAdd {
            dst: Reg::x(0),
            left: Reg::x(1),
            right: Reg::x(2),
            add: Reg::x(0),
            sub: false,
            wide: true,
        });
    }

    /// Sleep until the monotonic clock reads the deadline in x1: `select`
    /// waiting on nothing for what is left, a microsecond more so as never
    /// to wake early, until it is past.
    #[expect(clippy::too_many_lines, reason = "one step per instruction")]
    fn sleep(&mut self) {
        let deadline = Reg::x(5);
        self.asm.mov(deadline, Reg::x(1));
        let again = self.asm.label();
        let done = self.asm.label();
        self.asm.bind(again);
        self.clock();
        self.asm
            .alu(Alu::Subs, Reg::x(0), deadline, Reg::x(0), true);
        self.asm.jump_if(Cond::Ls, done);
        self.asm.mov_imm(Reg::x(1), NANOS_PER_SECOND);
        self.asm.push(Inst::UDiv {
            dst: Reg::x(2),
            left: Reg::x(0),
            right: Reg::x(1),
            wide: true,
        });
        self.asm.push(Inst::MulAdd {
            dst: Reg::x(3),
            left: Reg::x(2),
            right: Reg::x(1),
            add: Reg::x(0),
            sub: true,
            wide: true,
        });
        self.asm.mov_imm(Reg::x(1), 1000);
        self.asm.push(Inst::UDiv {
            dst: Reg::x(3),
            left: Reg::x(3),
            right: Reg::x(1),
            wide: true,
        });
        self.asm.add_imm(Reg::x(3), Reg::x(3), 1, true);
        self.asm.add_imm(Reg::SP, Reg::SP, -16, true);
        self.asm.store(MemWidth::B64, Reg::x(2), Reg::SP, 0);
        self.asm.store(MemWidth::B64, Reg::x(3), Reg::SP, 8);
        for n in 0..4 {
            self.asm.mov_imm(Reg::x(n), 0);
        }
        self.asm.mov(Reg::x(4), Reg::SP);
        self.syscall(SYS_SELECT);
        self.asm.add_imm(Reg::SP, Reg::SP, 16, true);
        self.asm.jump(again);
        self.asm.bind(done);
        self.asm.mov_imm(Reg::x(0), 0);
    }

    /// The address a load or store of `width` reads: a base, an index
    /// scaled up by `scale`, and an offset. One instruction reaches a base
    /// and an offset, or a base and an index scaled by the access's size or
    /// not at all; anything else is worked out in x17 first.
    fn address(
        &mut self,
        width: Width,
        base: Reg,
        index: Option<Reg>,
        scale: u8,
        offset: Offset,
    ) -> Address {
        let width = memory_width(width);
        let offset = match offset {
            Offset::Bytes(bytes) => i64::from(bytes),
            Offset::Words(words) => i64::from(words) * 8,
        };
        let Some(index) = index else {
            if crate::machine::is_offset_reachable(width, offset) {
                return Address::Offset(base, offset);
            }
            self.asm.mov_imm(ADDRESS_SCRATCH, offset.cast_unsigned());
            return Address::Indexed {
                base,
                index: ADDRESS_SCRATCH,
                scaled: false,
            };
        };
        let scaled = scale == width.log2();
        if offset == 0 && (scale == 0 || scaled) {
            return Address::Indexed {
                base,
                index,
                scaled: scale != 0,
            };
        }
        // x17 = base + index << scale, then the offset from there.
        self.asm.push(Inst::Alu {
            op: Alu::Add,
            dst: ADDRESS_SCRATCH,
            left: base,
            right: index,
            shift: ShiftKind::Lsl,
            by: scale,
            wide: true,
        });
        if crate::machine::is_offset_reachable(width, offset) {
            return Address::Offset(ADDRESS_SCRATCH, offset);
        }
        self.asm
            .add_imm(ADDRESS_SCRATCH, ADDRESS_SCRATCH, offset, true);
        Address::Offset(ADDRESS_SCRATCH, 0)
    }

    /// `src` rotated left within `bits` by a number of places, or by what
    /// a register holds, below `bits`.
    #[expect(clippy::too_many_lines, reason = "one sequence per width and count")]
    fn rotate(&mut self, dst: Reg, src: Reg, bits: u16, by: Result<u8, Reg>) {
        let wide = bits > 32;
        match (bits, by) {
            (32 | 64, Ok(by)) => {
                let size = u8::try_from(bits).expect("a width");
                self.asm
                    .shift(ShiftKind::Ror, dst, src, (size - by % size) % size, wide);
            }
            (32 | 64, Err(count)) => {
                // Left by n is right by the width less n, which `rorv`
                // takes modulo the width.
                self.asm
                    .alu(Alu::Sub, ADDRESS_SCRATCH, Reg::ZR, count, wide);
                self.asm.push(Inst::ShiftReg {
                    kind: ShiftKind::Ror,
                    dst,
                    src,
                    by: ADDRESS_SCRATCH,
                    wide,
                });
            }
            (_, Ok(by)) => {
                // Within a byte or a half: repeated beside itself, the
                // width taken from where the rotation puts its start.
                let size = u8::try_from(bits).expect("a width");
                let by = by % size;
                self.asm.push(Inst::Alu {
                    op: Alu::Orr,
                    dst: ADDRESS_SCRATCH,
                    left: src,
                    right: src,
                    shift: ShiftKind::Lsl,
                    by: size,
                    wide: false,
                });
                self.asm.push(Inst::Bitfield {
                    signed: false,
                    dst,
                    src: ADDRESS_SCRATCH,
                    immr: size - by,
                    imms: 2 * size - by - 1,
                    wide: false,
                });
            }
            (_, Err(count)) => {
                // Repeated across a word, rotated right by the width less
                // the count, then the low bits taken.
                let size = u8::try_from(bits).expect("a width");
                self.asm.push(Inst::Alu {
                    op: Alu::Orr,
                    dst: ADDRESS_SCRATCH,
                    left: src,
                    right: src,
                    shift: ShiftKind::Lsl,
                    by: size,
                    wide: false,
                });
                if bits == 8 {
                    self.asm.push(Inst::Alu {
                        op: Alu::Orr,
                        dst: ADDRESS_SCRATCH,
                        left: ADDRESS_SCRATCH,
                        right: ADDRESS_SCRATCH,
                        shift: ShiftKind::Lsl,
                        by: 16,
                        wide: false,
                    });
                }
                self.asm.alu(Alu::Sub, COPY, Reg::ZR, count, false);
                self.asm.push(Inst::ShiftReg {
                    kind: ShiftKind::Ror,
                    dst,
                    src: ADDRESS_SCRATCH,
                    by: COPY,
                    wide: false,
                });
                self.asm.narrow(dst, dst, bits);
            }
        }
    }

    /// `count` of the bits of `src`, nought above its width, in `dst`.
    fn count_bits(&mut self, count: barb::BitCount, dst: Reg, src: Reg) {
        let bits = count.bits;
        let wide = bits > 32;
        let size = if wide { 64 } else { 32 };
        match count.count {
            barb::Count::Ones => self.asm.push(Inst::PopCount {
                dst,
                src,
                scratch: Reg::v(31),
                wide,
            }),
            barb::Count::TrailingZeros => {
                // A bit just past the width stops a count of nought there.
                let from = if bits == size {
                    src
                } else {
                    self.asm
                        .logic_imm(Alu::Orr, ADDRESS_SCRATCH, src, 1 << bits, wide);
                    ADDRESS_SCRATCH
                };
                self.asm.push(Inst::Rbit {
                    dst,
                    src: from,
                    wide,
                });
                self.asm.push(Inst::Clz {
                    dst,
                    src: dst,
                    wide,
                });
            }
            barb::Count::LeadingZeros => {
                self.asm.push(Inst::Clz { dst, src, wide });
                if bits != size {
                    self.asm.add_imm(dst, dst, -i64::from(size - bits), false);
                }
            }
        }
    }

    #[expect(clippy::too_many_lines, reason = "each way a block ends")]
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
                    self.asm.jump(self.block_labels[target.index()]);
                }
            }
            Terminator::Branch {
                condition,
                then_target,
                else_target,
                ..
            } => {
                let pending = self
                    .pending_comparison
                    .take()
                    .filter(|&(value, _)| value == condition);
                let register = match self.allocation.conditions[layout.block.index()] {
                    Some(Location::Register(reg)) => reg,
                    Some(Location::Spill(_)) => {
                        return Err("aarch64 branch condition is spilled".to_owned());
                    }
                    None => return Err("aarch64 branch has no condition".to_owned()),
                };
                // A comparison with nought only a branch reads is `cbz` or
                // `cbnz` on what was compared.
                let pending = match (pending, self.asm.last()) {
                    (
                        Some((value, cond @ (Cond::Eq | Cond::Ne))),
                        Some(Inst::AddImm {
                            dst: Reg::ZR,
                            left,
                            imm: 0,
                            flags: true,
                            wide,
                            ..
                        }),
                    ) => {
                        let at = self.asm.code.insts().len() - 1;
                        self.asm.code.remove(at);
                        let _ = value;
                        BranchTest::Zero {
                            reg: left,
                            wide,
                            nonzero: cond == Cond::Ne,
                        }
                    }
                    (Some((_, cond)), _) => BranchTest::Flags(cond),
                    (None, _) => BranchTest::Zero {
                        reg: register,
                        wide: true,
                        nonzero: true,
                    },
                };
                // Whether one bit of a register is nought, where the bit was
                // just taken out for this alone, is `tbz` or `tbnz` on it.
                let pending = match (pending, self.extracted_bit) {
                    (
                        BranchTest::Zero { reg, nonzero, .. },
                        Some(ExtractedBit {
                            length,
                            value,
                            source,
                            bit,
                        }),
                    ) if length == self.asm.code.insts().len()
                        && self.uses.operands[value.index()] == 1
                        && matches!(
                            self.asm.last(),
                            Some(Inst::LogicImm { dst, .. } | Inst::Bitfield { dst, .. })
                                if dst == reg
                        ) =>
                    {
                        let at = self.asm.code.insts().len() - 1;
                        self.asm.code.remove(at);
                        BranchTest::Bit {
                            reg: source,
                            bit,
                            set: nonzero,
                        }
                    }
                    (pending, _) => pending,
                };
                let jump = |way: Way, target: Label| {
                    let cond_true = way == Way::True;
                    match pending {
                        BranchTest::Bit { reg, bit, set } => Inst::TestBit {
                            reg,
                            bit,
                            set: set == cond_true,
                            target,
                        },
                        BranchTest::Zero { reg, wide, nonzero } => Inst::JumpZero {
                            reg,
                            nonzero: nonzero == cond_true,
                            wide,
                            target,
                        },
                        BranchTest::Flags(cond) => Inst::JumpIf {
                            cond: if cond_true { cond } else { cond.invert() },
                            target,
                        },
                    }
                };
                let edges_are_empty = self.edge_is_empty(layout.block, then_target)?
                    && self.edge_is_empty(layout.block, else_target)?;
                let then_label = self.block_labels[then_target.index()];
                let else_label = self.block_labels[else_target.index()];
                if Some(then_target) == next && edges_are_empty {
                    self.asm.push(jump(Way::False, else_label));
                } else if Some(else_target) == next && edges_are_empty {
                    self.asm.push(jump(Way::True, then_label));
                } else if Some(then_target) == next {
                    let then_path = self.asm.label();
                    self.asm.push(jump(Way::True, then_path));
                    self.emit_edge(layout.block, else_target)?;
                    self.asm.jump(else_label);
                    self.asm.bind(then_path);
                    self.emit_edge(layout.block, then_target)?;
                } else {
                    let otherwise = self.asm.label();
                    self.asm.push(jump(Way::False, otherwise));
                    self.emit_edge(layout.block, then_target)?;
                    self.asm.jump(then_label);
                    self.asm.bind(otherwise);
                    self.emit_edge(layout.block, else_target)?;
                    if Some(else_target) != next {
                        self.asm.jump(else_label);
                    }
                }
            }
            Terminator::Return { values, .. } => {
                let owner = self.selected.blocks[layout.block].owner;
                if owner == entry {
                    if values.is_empty() {
                        self.asm.mov_imm(Reg::x(0), 0);
                    }
                    self.syscall(SYS_EXIT);
                } else {
                    let tail = if self.tail_calls[layout.block.index()] {
                        match self.asm.last() {
                            Some(Inst::Call { target }) if self.can_tail_call(target) => {
                                let at = self.asm.code.insts().len() - 1;
                                self.asm.code.remove(at);
                                Some(target)
                            }
                            _ => {
                                return Err(
                                    "aarch64 tail call is not the last thing written".to_owned()
                                );
                            }
                        }
                    } else {
                        None
                    };
                    if self.opened[layout.block.index()] {
                        self.close_frame(owner);
                    }
                    match tail {
                        Some(callee) => self.asm.jump(callee),
                        None => self.asm.push(Inst::Return),
                    }
                }
            }
            Terminator::Halt => {}
        }
        Ok(())
    }

    fn edge_moves(&self, from: BlockId, target: BlockId) -> Result<&[PlannedMove], String> {
        let edges = &self.allocation.edge_moves;
        edges[edges.partition_point(|edge| edge.from < from)..]
            .iter()
            .take_while(|edge| edge.from == from)
            .find(|edge| edge.target == target)
            .map(|edge| edge.moves.as_slice())
            .ok_or_else(|| {
                format!(
                    "aarch64 b{} has no move plan to b{}",
                    from.index(),
                    target.index()
                )
            })
    }

    fn edge_is_empty(&self, from: BlockId, target: BlockId) -> Result<bool, String> {
        Ok(self.edge_moves(from, target)?.is_empty()
            && self.opened[from.index()] == self.opened[target.index()])
    }

    fn emit_edge(&mut self, from: BlockId, target: BlockId) -> Result<(), String> {
        let owner = self.selected.blocks[from].owner;
        if !self.opened[from.index()] && self.opened[target.index()] {
            self.open_frame(owner);
        }
        let moves = self.edge_moves(from, target)?.to_vec();
        self.emit_moves(&moves, owner);
        if self.opened[from.index()] && !self.opened[target.index()] {
            self.close_frame(owner);
        }
        Ok(())
    }
}

/// A number a multiplication by is shifts and sums: nought, a power of
/// two, or a power of two times one more or one less than another.
#[derive(Clone, Copy)]
enum Multiplier {
    Zero,
    Power(u8),
    /// `2^then * (2^by + 1)`.
    PowerPlusOne {
        by: u8,
        then: u8,
    },
    /// `2^then * (2^by - 1)`.
    PowerLessOne {
        by: u8,
        then: u8,
    },
}

fn multiplier(number: u64) -> Option<Multiplier> {
    if number == 0 {
        return Some(Multiplier::Zero);
    }
    let then = u8::try_from(number.trailing_zeros()).ok()?;
    let odd = number >> then;
    if odd == 1 {
        return Some(Multiplier::Power(then));
    }
    if (odd - 1).is_power_of_two() {
        let by = u8::try_from((odd - 1).trailing_zeros()).ok()?;
        return Some(Multiplier::PowerPlusOne { by, then });
    }
    // Three instructions would be one more than writing the number and
    // multiplying by it.
    if then == 0 && odd.checked_add(1).is_some_and(u64::is_power_of_two) {
        let by = u8::try_from((odd + 1).trailing_zeros()).ok()?;
        return Some(Multiplier::PowerLessOne { by, then });
    }
    None
}

/// How a branch decides: on flags a comparison set, or on whether a
/// register is nought, where `nonzero` is what takes the true way.
#[derive(Clone, Copy)]
enum BranchTest {
    Flags(Cond),
    Zero {
        reg: Reg,
        wide: bool,
        nonzero: bool,
    },
    /// One bit of a register, where `set` is what takes the true way.
    Bit {
        reg: Reg,
        bit: u8,
        set: bool,
    },
}

/// Which way of a branch a jump takes: where its test holds, or where not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Way {
    True,
    False,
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

/// A value leaves a register before the instruction may write it; one
/// comes back from memory only after.
const fn is_transition_before_instruction(transition: Transition) -> bool {
    matches!(transition.from, Location::Register(_))
}

const fn memory_width(width: Width) -> MemWidth {
    match width {
        Width::Byte => MemWidth::B8,
        Width::Bits16 => MemWidth::B16,
        Width::Bits32 => MemWidth::B32,
        Width::Word => MemWidth::B64,
    }
}
