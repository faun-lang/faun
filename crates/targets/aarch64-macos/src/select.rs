//! What `AArch64` macOS tells the shared selector,
//! [`faun_regalloc::selection`]: its opcodes, where each instruction's
//! operands must or may be, and the rewrites only it makes.
//!
//! Every instruction reads its operands in place and writes its result
//! anywhere, so no operand is tied. Only calls, kernel calls and returns
//! name registers.

mod allocate;

use crate::machine::Reg;
use crate::{ARG_COUNT, WORD_BITS};
use barb::index::{Pool, Range};
use faun_machine::ir::{DataId, Offset, Program, ValueId, Width};

use faun_regalloc::registers;
pub(crate) use faun_regalloc::registers::{BlockId, InstId, Role, Timing, VReg};
use faun_regalloc::selection::{self, Immediate, Machine, Selector, append, owner_of};

/// What a sign operation does to the sign bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sign {
    Flip,
    Clear,
}

/// The opcodes only this target selects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Extra {
    /// The sum of its operand and its immediate.
    AddOffset,
    /// A constant that only float arithmetic reads, in a vector register.
    FloatConstant,
    /// `fneg` and `fabs`, which flip or clear the sign bit of a float's
    /// pattern alone, as the standard's exclusive or and and do.
    FloatSign(Sign),
    /// These read what the start kept in the word its immediate names.
    ArgumentCount,
    ArgumentArray,
    /// Calls `kevent` to apply the changes in the bytes it is passed, with
    /// the poller's descriptor first, and returns zero or `-errno`.
    PollerChange,
    /// Calls `kevent` with the poller, a timeout in milliseconds, a buffer
    /// and its bytes, and returns the bytes the written events fill, or
    /// `-errno`.
    PollerWait,
    /// Sets what a signal does, from the bytes it is passed.
    SignalAction,
    /// Calls `fstat64` with a descriptor and a `struct stat64` on the
    /// stack, and returns the size it holds, or `-errno`.
    FileSize,
    /// Calls `select` on no descriptors with a `struct timeval` on the stack
    /// of the seconds and microseconds it is passed, and returns zero or
    /// `-errno`.
    Wait,
}

pub(crate) type Opcode = selection::Opcode<Extra>;
pub(crate) const ADD_OFFSET: Opcode = Opcode::Target(Extra::AddOffset);
pub(crate) const FLOAT_CONSTANT: Opcode = Opcode::Target(Extra::FloatConstant);
pub(crate) const ARGUMENT_COUNT: Opcode = Opcode::Target(Extra::ArgumentCount);
pub(crate) const ARGUMENT_ARRAY: Opcode = Opcode::Target(Extra::ArgumentArray);
pub(crate) const POLLER_CHANGE: Opcode = Opcode::Target(Extra::PollerChange);
pub(crate) const POLLER_WAIT: Opcode = Opcode::Target(Extra::PollerWait);
pub(crate) const SIGNAL_ACTION: Opcode = Opcode::Target(Extra::SignalAction);
pub(crate) const FILE_SIZE: Opcode = Opcode::Target(Extra::FileSize);
pub(crate) const WAIT: Opcode = Opcode::Target(Extra::Wait);

/// The selected program, and the global where the start stores the argument
/// count and vector, present only if the program reads either.
pub(crate) struct Selected {
    code: selection::Selected<Extra, Reg>,
    arguments: Option<DataId>,
}

impl core::ops::Deref for Selected {
    type Target = selection::Selected<Extra, Reg>;

    fn deref(&self) -> &Self::Target {
        &self.code
    }
}

/// This target as the shared selector reads it.
#[derive(Default)]
struct Arm64 {
    arguments: Option<DataId>,
    /// A block's parameter has no defining instruction.
    definitions: rustc_hash::FxHashMap<VReg, (BlockId, Option<InstId>)>,
    offset_bases: rustc_hash::FxHashMap<(VReg, i32), VReg>,
    insertions: Vec<Insertion>,
}

impl Machine for Arm64 {
    type Reg = Reg;
    type Extra = Extra;

    const NAME: &'static str = "aarch64";
    const WORD_BITS: u16 = WORD_BITS;
    const ARG_REGISTERS: &'static [Reg] = &[
        Reg::x(0),
        Reg::x(1),
        Reg::x(2),
        Reg::x(3),
        Reg::x(4),
        Reg::x(5),
        Reg::x(6),
        Reg::x(7),
    ];
    const RESULT_REGISTERS: &'static [Reg] = &RESULT_REGISTERS;
    const EXIT_REGISTER: &'static [Reg] = &EXIT_REGISTER;
    const GPRS: faun_regalloc::RegSet = GPRS;
    const SCALARS: faun_regalloc::RegSet = SCALARS;
    const BASE_DISPLACEMENT: bool = true;

    fn external(
        selector: &mut Selector<'_, Self>,
        block: BlockId,
        name: &str,
        result: Option<ValueId>,
        args: &[ValueId],
    ) -> Result<(), String> {
        if let Some(number) = syscall_number(name) {
            let number = Immediate::Integer(number);
            selector.emit(block, Opcode::Syscall, result, args, number);
            return Ok(());
        }
        let opcode = Opcode::performing(name)
            .ok_or_else(|| format!("aarch64 has no selected call for `{name}`"))?;
        if matches!(opcode, ARGUMENT_COUNT | ARGUMENT_ARRAY) {
            let slot = selector
                .machine
                .arguments
                .ok_or_else(|| "aarch64 kept no arguments".to_owned())?;
            selector.emit(block, opcode, result, &[], Immediate::Data(slot));
        } else {
            selector.emit(block, opcode, result, args, Immediate::None);
        }
        Ok(())
    }

    fn memory_base(
        selector: &mut Selector<'_, Self>,
        base: ValueId,
        offset: Offset,
        indexed: bool,
    ) -> (VReg, Offset) {
        if indexed {
            offset_base(selector, base, offset)
        } else {
            (selector.vreg(base), offset)
        }
    }

    fn defined(&mut self, value: VReg, block: BlockId, by: Option<InstId>) {
        self.definitions.insert(value, (block, by));
    }

    fn drafted(selector: &mut Selector<'_, Self>) {
        insert_offset_bases(selector);
        float_signs(selector);
        float_constants(selector);
    }
}

pub(crate) type Constraint = registers::Constraint<Reg>;
pub(crate) type OperandSpec = registers::OperandSpec<Reg>;

pub(crate) fn performs(routine: &str) -> bool {
    Opcode::performing(routine).is_some() || syscall_number(routine).is_some()
}

/// What this target says of an opcode.
trait Described: Copy {
    fn performing(routine: &str) -> Option<Self>;

    fn is_call(self) -> bool;

    fn kernel_operand(self, at: usize) -> Option<Reg>;

    fn result_constraint(self) -> Constraint;
}

impl Described for Opcode {
    fn performing(routine: &str) -> Option<Self> {
        Some(match routine {
            "write!" => Self::WriteFd,
            "read!" => Self::ReadFd,
            "open!" => Self::OpenAt,
            "close!" => Self::CloseFd,
            "random!" => Self::Random,
            "clock!" => Self::Clock,
            "exit!" => Self::Exit,
            "grow" => Self::Grow,
            "watch!" => POLLER_CHANGE,
            "events!" => POLLER_WAIT,
            "signal_action!" => SIGNAL_ACTION,
            "size!" => FILE_SIZE,
            "wait!" => WAIT,
            "argument_count!" => ARGUMENT_COUNT,
            "argument_array" => ARGUMENT_ARRAY,
            _ => return None,
        })
    }

    fn is_call(self) -> bool {
        matches!(
            self,
            Self::Call
                | Self::WriteFd
                | Self::ReadFd
                | Self::OpenAt
                | Self::CloseFd
                | Self::Random
                | Self::Clock
                | Self::Exit
                | Self::Grow
                | Self::Syscall
                | POLLER_CHANGE
                | POLLER_WAIT
                | SIGNAL_ACTION
                | FILE_SIZE
                | WAIT
        )
    }

    fn kernel_operand(self, at: usize) -> Option<Reg> {
        match (self, at) {
            (Self::Grow, 0) => Some(Reg::x(1)),
            (Self::Exit | Self::CloseFd | Self::Clock, 0) => Some(Reg::x(0)),
            (Self::WriteFd | Self::ReadFd | Self::Random | Self::OpenAt | FILE_SIZE | WAIT, n)
                if n < 4 =>
            {
                Some(Reg::x(u8::try_from(n).expect("below four")))
            }
            (Self::Syscall | POLLER_CHANGE | POLLER_WAIT | SIGNAL_ACTION, n) if n < 6 => {
                Some(Reg::x(u8::try_from(n).expect("below six")))
            }
            _ => None,
        }
    }

    fn result_constraint(self) -> Constraint {
        match self {
            Self::Call
            | Self::WriteFd
            | Self::ReadFd
            | Self::OpenAt
            | Self::CloseFd
            | Self::Random
            | Self::Clock
            | Self::Grow
            | Self::Syscall
            | POLLER_CHANGE
            | POLLER_WAIT
            | SIGNAL_ACTION
            | FILE_SIZE
            | WAIT
            | Self::Digits => Constraint::Fixed(Reg::x(0)),
            _ => Constraint::Any,
        }
    }
}

const GPRS: faun_regalloc::RegSet = faun_regalloc::RegSet(0x7FFF_FFFF);
const VECTORS: faun_regalloc::RegSet = faun_regalloc::RegSet(0xFFFF_FFFF_0000_0000);
const SCALARS: faun_regalloc::RegSet = faun_regalloc::RegSet(0xFFFF_FFFF_7FFF_FFFF);

/// Every register the allocator assigns except those a function preserves
/// for its caller.
pub(crate) fn call_clobbers() -> faun_regalloc::RegSet {
    let mut set = VECTORS.0;
    for n in 0..=17 {
        set |= 1 << n;
    }
    faun_regalloc::RegSet(set)
}

/// The registers a kernel call is passed words in are included
/// conservatively.
fn kernel_clobbers() -> faun_regalloc::RegSet {
    faun_regalloc::RegSet::of(&[
        Reg::x(0),
        Reg::x(1),
        Reg::x(2),
        Reg::x(3),
        Reg::x(4),
        Reg::x(5),
    ])
}

/// Where the registers may place an instruction's operands.
trait Placed {
    fn operand_spec(self, at: usize) -> Option<OperandSpec>;
    fn allowed(self, role: Role, use_at: usize) -> faun_regalloc::RegSet;
    fn clobbers(self) -> faun_regalloc::RegSet;
}

impl Placed for Inst {
    fn operand_spec(self, at: usize) -> Option<OperandSpec> {
        let def = usize::from(self.result.is_some());
        if at < def {
            let constraint = match (self.opcode, self.immediate) {
                (Opcode::CallResult, Immediate::Integer(place)) => {
                    Constraint::Fixed(*RESULT_REGISTERS.get(usize::try_from(place).ok()?)?)
                }
                _ => self.opcode.result_constraint(),
            };
            return Some(OperandSpec {
                role: Role::Def,
                timing: Timing::Late,
                constraint,
                allowed: self.allowed(Role::Def, 0),
            });
        }
        let use_at = at.checked_sub(def)?;
        let constraint = match self.opcode {
            Opcode::Call | Opcode::Digits => abi_register(use_at).map(Constraint::Fixed)?,
            op if let Some(reg) = op.kernel_operand(use_at) => Constraint::Fixed(reg),
            _ => Constraint::Any,
        };
        // Every use is early because a result written before every operand
        // is read would overwrite one.
        Some(OperandSpec {
            role: Role::Use,
            timing: Timing::Early,
            constraint,
            allowed: self.allowed(Role::Use, use_at),
        })
    }

    fn allowed(self, role: Role, use_at: usize) -> faun_regalloc::RegSet {
        match self.opcode {
            Opcode::FloatNotAbove if role == Role::Use => VECTORS,
            Opcode::Float | FLOAT_CONSTANT | Opcode::Target(Extra::FloatSign(_)) => VECTORS,
            Opcode::Convert if self.immediate == Immediate::Bits(64) => SCALARS,
            Opcode::Convert if self.immediate == Immediate::None => SCALARS,
            Opcode::Load
                if role == Role::Def
                    && matches!(
                        self.immediate,
                        Immediate::Memory {
                            width: Width::Word | Width::Bits32,
                            ..
                        }
                    ) =>
            {
                SCALARS
            }
            Opcode::Store
                if role == Role::Use
                    && use_at == 1
                    && matches!(
                        self.immediate,
                        Immediate::Memory {
                            width: Width::Word | Width::Bits32,
                            ..
                        }
                    ) =>
            {
                SCALARS
            }
            Opcode::LoadIncoming
            | Opcode::LoadOutgoing
            | Opcode::StoreIncoming
            | Opcode::StoreOutgoing => SCALARS,
            _ => GPRS,
        }
    }

    fn clobbers(self) -> faun_regalloc::RegSet {
        match self.opcode {
            Opcode::Call => call_clobbers(),
            Opcode::Digits => faun_regalloc::RegSet::of(&(0..8).map(Reg::x).collect::<Vec<_>>()),
            op if op.is_call() => kernel_clobbers(),
            _ => faun_regalloc::RegSet::EMPTY,
        }
    }
}

fn abi_register(at: usize) -> Option<Reg> {
    (at < ARG_COUNT).then(|| Reg::x(u8::try_from(at).expect("below eight")))
}

type Terminator = registers::Terminator<Reg>;
type Inst = selection::Inst<Extra>;

/// A function returns results in these registers and any further results
/// on the stack.
pub(super) const CALL_ABI: faun_machine::targets::CallAbi =
    faun_machine::targets::CallAbi::Registers {
        arguments: ARG_COUNT,
        results: RESULT_REGISTERS.len(),
    };

const RESULT_REGISTERS: [Reg; 8] = [
    Reg::x(0),
    Reg::x(1),
    Reg::x(2),
    Reg::x(3),
    Reg::x(4),
    Reg::x(5),
    Reg::x(6),
    Reg::x(7),
];

const EXIT_REGISTER: [Reg; 1] = [Reg::x(0)];

struct Insertion {
    block: BlockId,
    after: Option<InstId>,
    inst: InstId,
}

pub(crate) fn select_and_allocate(
    source: &Program,
    arguments: Option<DataId>,
) -> Result<crate::machine::Allocated, String> {
    let machine = Arm64 {
        arguments,
        ..Arm64::default()
    };
    let selected = Selected {
        code: selection::select(source, machine)?.selected,
        arguments,
    };
    allocate::allocate(&selected, owner_of(source.entry()))
}

fn insert_offset_bases(selector: &mut Selector<'_, Arm64>) {
    for Insertion { block, after, inst } in std::mem::take(&mut selector.machine.insertions) {
        let instructions = &mut selector.draft.blocks[block].instructions;
        // The results of a call must follow the call before anything else.
        let mut at = after.map_or(0, |after| {
            instructions
                .iter()
                .position(|&id| id == after)
                .map_or(instructions.len(), |at| at + 1)
        });
        while instructions
            .get(at)
            .is_some_and(|&id| selector.draft.instructions[id].opcode == Opcode::CallResult)
        {
            at += 1;
        }
        instructions.insert(at, inst);
    }
}

/// A negation or magnitude that float arithmetic feeds or reads stays in its
/// vector register: one instruction, where the integer operation takes a
/// move out and one back.
fn float_signs(selector: &mut Selector<'_, Arm64>) {
    use selection::{Bitwise, FloatBits};
    let draft = &mut selector.draft;
    for FloatBits {
        inst,
        op,
        value,
        mask,
        bits,
        ..
    } in draft.float_bits()
    {
        let sign = 1 << (bits - 1);
        let sign = match op {
            Bitwise::Xor if mask == sign => Sign::Flip,
            Bitwise::And if mask == sign - 1 => Sign::Clear,
            _ => continue,
        };
        let operands = append(&mut draft.operands, &[value]);
        let inst = &mut draft.instructions[inst];
        inst.opcode = Opcode::Target(Extra::FloatSign(sign));
        inst.operands = operands;
    }
}

/// Constants that only float arithmetic reads go directly into a vector
/// register, because `fmov` writes many of them in one instruction.
#[expect(
    clippy::too_many_lines,
    reason = "every read counted, then one rewrite"
)]
fn float_constants(selector: &mut Selector<'_, Arm64>) {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum ReadKind {
        Float,
        Other,
    }

    let mut floats = vec![None; selector.draft.widths.len()];
    let mut read = |value: VReg, kind| {
        let seen = &mut floats[value.index()];
        if kind == ReadKind::Other || seen.is_none() {
            *seen = Some(kind);
        }
    };
    for block in &selector.draft.blocks {
        for &id in &block.instructions {
            let inst = selector.draft.instructions[id];
            let kind = if matches!(inst.opcode, Opcode::Float | Opcode::FloatNotAbove) {
                ReadKind::Float
            } else {
                ReadKind::Other
            };
            for &operand in &selector.draft.operands[inst.operands.range()] {
                read(operand, kind);
            }
        }
        let mut edge = |range: Range| {
            for &operand in &selector.draft.operands[range.range()] {
                read(operand, ReadKind::Other);
            }
        };
        match block.terminator {
            Some(Terminator::Jump { args, .. }) => edge(args),
            Some(Terminator::Branch {
                condition,
                then_args,
                else_args,
                ..
            }) => {
                edge(then_args);
                edge(else_args);
                read(condition, ReadKind::Other);
            }
            Some(Terminator::Return { values, .. }) => edge(values),
            Some(Terminator::Halt) | None => {}
        }
    }
    for inst in &mut selector.draft.instructions {
        if inst.opcode == Opcode::Constant
            && let Some(result) = inst.result
            && floats[result.index()] == Some(ReadKind::Float)
        {
            inst.opcode = FLOAT_CONSTANT;
        }
    }
    hoist_float_constants(selector);
}

/// Keeping one of the many vector registers live across the loops saves
/// an instruction on each iteration.
fn hoist_float_constants(selector: &mut Selector<'_, Arm64>) {
    let mut kept = rustc_hash::FxHashMap::<(BlockId, u64), VReg>::default();
    let mut renamed = rustc_hash::FxHashMap::<VReg, VReg>::default();
    for at in 0..selector.draft.blocks.len() {
        let block = BlockId::at(at);
        let Some(preheader) = selector.preheaders.get(at).copied().flatten() else {
            continue;
        };
        let mut stays = Vec::with_capacity(selector.draft.blocks[block].instructions.len());
        for id in std::mem::take(&mut selector.draft.blocks[block].instructions) {
            let inst = selector.draft.instructions[id];
            match (inst.opcode, inst.immediate, inst.result) {
                (FLOAT_CONSTANT, Immediate::Integer(number), Some(result)) => {
                    if let Some(&hoisted) = kept.get(&(preheader, number)) {
                        renamed.insert(result, hoisted);
                    } else {
                        kept.insert((preheader, number), result);
                        selector.draft.blocks[preheader].instructions.insert(0, id);
                    }
                }
                _ => stays.push(id),
            }
        }
        selector.draft.blocks[block].instructions = stays;
    }
    if renamed.is_empty() {
        return;
    }
    for operand in &mut selector.draft.operands {
        if let Some(&hoisted) = renamed.get(operand) {
            *operand = hoisted;
        }
    }
    renumber(selector);
}

fn renumber(selector: &mut Selector<'_, Arm64>) {
    let old = std::mem::take(&mut selector.draft.instructions);
    let mut instructions: Pool<InstId, Inst> = Pool::default();
    for block in &mut selector.draft.blocks {
        block.instructions = block
            .instructions
            .iter()
            .map(|&inst| instructions.push(old[inst]))
            .collect();
    }
    selector.draft.instructions = instructions;
}

/// One instruction addresses a base and an index but no further offset,
/// so the base plus the offset is computed once, where the base is
/// defined. In a loop over a list, that puts the sum before the loop.
fn offset_base(
    selector: &mut Selector<'_, Arm64>,
    base: ValueId,
    offset: Offset,
) -> (VReg, Offset) {
    let base = selector.vreg(base);
    let bytes = match offset {
        Offset::Bytes(bytes) => Some(bytes),
        Offset::Words(words) => words.checked_mul(8),
    };
    let Some(bytes) = bytes.filter(|&bytes| bytes != 0) else {
        return (base, offset);
    };
    if let Some(&sum) = selector.machine.offset_bases.get(&(base, bytes)) {
        return (sum, Offset::Bytes(0));
    }
    let Some(&(block, after)) = selector.machine.definitions.get(&base) else {
        return (base, offset);
    };
    let sum = VReg::at(selector.draft.widths.len());
    selector.draft.widths.push(WORD_BITS);
    let operands = append(&mut selector.draft.operands, &[base]);
    let id = selector.draft.instructions.push(Inst {
        opcode: ADD_OFFSET,
        result: Some(sum),
        operands,
        immediate: Immediate::Integer(u64::from(bytes.cast_unsigned())),
    });
    selector.machine.insertions.push(Insertion {
        block,
        after,
        inst: id,
    });
    selector.machine.definitions.insert(sum, (block, Some(id)));
    selector.machine.offset_bases.insert((base, bytes), sum);
    (sum, Offset::Bytes(0))
}

fn syscall_number(name: &str) -> Option<u64> {
    Some(match name {
        "socket!" => 97,
        "accept_from!" => 30,
        "bind!" => 104,
        "option!" => 105,
        "listen!" => 106,
        "control!" => 92,
        "poller!" => 362,
        "write_pieces!" => 121,
        _ => return None,
    })
}

#[cfg(test)]
mod division_tests {
    use faun_machine::ir::{Binary, Class, Offset, Program, Width};
    use faun_machine::targets::Target;

    use super::select_and_allocate;
    use crate::{Aarch64Macos, machine::Inst};

    #[test]
    fn quotient_and_remainder_share_one_umulh() {
        let (mut program, entry) = Program::new("main");
        let slot = program.global(&[0; 8]);
        program.define(entry, |b, _| {
            let address = b.address_of(slot);
            let value = b.load(Width::Word, address, Offset::Words(0));
            let divisor = b.constant(Class::Word, 7);
            let quotient = b.binary(Binary::Div, value, divisor);
            let remainder = b.binary(Binary::Mod, value, divisor);
            let sum = b.binary(Binary::Add, quotient, remainder);
            b.ret(&[sum]);
        });
        let prepared = Aarch64Macos.prepare(&program).unwrap();
        let selected = select_and_allocate(&prepared, None).unwrap();
        let instructions = selected.instructions();
        let high_products = instructions
            .iter()
            .filter(|op| matches!(op, Inst::UMulHigh { .. }))
            .count();
        assert_eq!(high_products, 1, "{instructions:?}");
        assert!(
            !instructions
                .iter()
                .any(|op| matches!(op, Inst::UDiv { .. }))
        );
    }
}

#[cfg(test)]
mod select_tests {
    use crate::machine::{Address, Inst, SelectOp};
    use faun_machine::ir::{Binary, Class, Offset, Program, Width};
    use faun_machine::programs::selects;

    #[test]
    fn chooses_with_csel() {
        for (name, program, _) in selects::narrow() {
            let allocated = super::select_and_allocate(&program, None).unwrap();
            let selects = allocated
                .instructions()
                .iter()
                .filter(|inst| {
                    matches!(
                        inst,
                        Inst::Select {
                            op: SelectOp::Copy,
                            ..
                        }
                    )
                })
                .count();
            assert_eq!(selects, 1, "{name}");
        }
    }

    #[test]
    fn a_small_store_displacement_reuses_the_original_base() {
        for field in [24, 128] {
            let (mut program, main) = Program::new("main");
            let slot = program.global(&[0; 136]);
            program.define(main, |b, _| {
                let slot = b.address_of(slot);
                let value = b.load(Width::Word, slot, Offset::Bytes(0));
                let base = b.convert(Class::Word, slot);
                let offset = b.constant(Class::Word, field);
                let at = b.binary_at(Class::Word, Binary::Add, base, offset);
                let at = b.convert(Class::Address, at);
                b.store(Width::Word, at, Offset::Bytes(0), value);
                b.ret(&[value]);
            });
            let allocated = super::select_and_allocate(&program, None).unwrap();
            let stores: Vec<_> = allocated
                .instructions()
                .iter()
                .filter_map(|inst| match inst {
                    Inst::Store { address, .. } => Some(*address),
                    _ => None,
                })
                .collect();
            assert!(
                matches!(
                    (field, stores.as_slice()),
                    (24, [Address::Offset(_, 24)]) | (128, [Address::Indexed { .. }])
                ),
                "{field}: {stores:?}"
            );
        }
    }
}

#[cfg(test)]
mod frame_tests {
    use crate::machine::{Inst, Reg};
    use faun_machine::programs::frames;

    /// A call that lends its caller's slot stays a call; one that passes on
    /// a slot it borrowed may still be a jump. The slot's address is an
    /// addition to the stack pointer.
    #[test]
    fn call_lending_a_slot_stays_a_call() {
        for program in [
            frames::returns_what_a_borrower_returns(),
            frames::passes_on_a_borrowed_slot(),
        ] {
            let allocated = super::select_and_allocate(&program, None).unwrap();
            let insts = allocated.instructions();
            let calls = insts
                .iter()
                .filter(|inst| matches!(inst, Inst::Call { .. }))
                .count();
            assert_eq!(calls, 2);
            assert!(insts.iter().any(|inst| matches!(
                inst,
                Inst::AddImm { dst, left: Reg::SP, .. } if *dst != Reg::SP
            )));
        }
    }
}

#[cfg(test)]
mod float_sign_tests {
    use crate::machine::{FloatOp, Inst};
    use barb::float::{Float, Format, Operation};
    use faun_machine::ir::{Binary, Class, Program, Relation};

    /// Negation and magnitude, as a mask and as a conversion that drops the
    /// sign, of what float arithmetic computes are `fneg` and `fabs`; a mask
    /// other than the sign's, or one no float instruction touches, stays an
    /// integer operation.
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "two functions built, then two counts"
    )]
    fn float_signs_stay_in_vector_registers() {
        for format in [Format::Binary32, Format::Binary64] {
            let class = Class::fixed(format.bits());
            let sign = 1u64 << (format.bits() - 1);
            let (mut program, main) = Program::new("main");
            let signs = program.declare("signs", &[class, class], &[Class::Word, class, class]);
            program.define(signs, |b, args| {
                let mul = Float {
                    format,
                    operation: Operation::Mul,
                };
                let product = b.float(mul, &[args[0], args[0]]);
                let sign_bit = b.constant(class, sign);
                let negated = b.binary(Binary::Xor, product, sign_bit);
                let magnitude = b.constant(class, sign - 1);
                let absolute = b.binary(Binary::And, negated, magnitude);
                let cleared = b.convert(Class::fixed(format.bits() - 1), negated);
                let cleared = b.convert(class, cleared);
                let compared = b.compare(Relation::FloatNotAbove(format), absolute, cleared);
                let other = b.constant(class, 1);
                let flipped = b.binary(Binary::Xor, product, other);
                let untouched = b.binary(Binary::Xor, args[1], sign_bit);
                b.ret(&[compared, flipped, untouched]);
            });
            program.define(main, |b, _| {
                let one = b.constant(class, 1);
                let results = b.call(signs, &[one, one]);
                b.ret(&results[..1]);
            });
            let allocated = super::select_and_allocate(&program, None).unwrap();
            let count = |wanted: FloatOp| {
                allocated
                    .instructions()
                    .iter()
                    .filter(|inst| matches!(inst, Inst::Float { op, .. } if *op == wanted))
                    .count()
            };
            assert_eq!(
                (count(FloatOp::Negate), count(FloatOp::Absolute)),
                (1, 2),
                "{format:?}"
            );
        }
    }
}
