//! What x86-64 tells the shared selector, [`faun_regalloc::selection`]:
//! its opcodes, and where each instruction's operands must or may be.

mod floats;
mod invariants;
mod lanes;
mod register_allocate;

use super::machine::{FloatTest, Reg, ShiftDirection};
use crate::system::{Builder, Raw, Routines, System};
use crate::{Options, WORD_BITS};
use faun_machine::ir::block::{Block, BlockKind, Match};
use faun_machine::ir::byte_lanes::{Chunk, Goal, Step};
use faun_machine::ir::{Program, ValueId};

use faun_regalloc::RegSet;
use faun_regalloc::registers;
pub(crate) use faun_regalloc::registers::{BlockId, VReg};
use faun_regalloc::selection::{
    self, Bitwise, Draft, Immediate, Machine, Position, Selector, owner_of,
};

/// A digit run overwrites its argument registers, its result register and
/// its three scratch registers.
const DIGIT_CLOBBERS: [Reg; 8] = [
    Reg::Rax,
    Reg::Rcx,
    Reg::Rdx,
    Reg::Rsi,
    Reg::Rdi,
    Reg::R8,
    Reg::R9,
    Reg::R10,
];

/// A copy or a fill overwrites the registers of its string instruction and
/// its four scratch registers.
const BLOCK_CLOBBERS: [Reg; 10] = [
    Reg::Rax,
    Reg::Rcx,
    Reg::Rsi,
    Reg::Rdi,
    Reg::R8,
    Reg::R9,
    Reg::R10,
    Reg::R11,
    Reg::Xmm14,
    Reg::Xmm15,
];

/// Where a copy or a fill takes each operand, as `rep movsb` and `rep
/// stosb` read them, and where a search takes its own.
fn block_operand(immediate: Immediate, use_at: usize) -> Option<Reg> {
    let Immediate::Block(block) = immediate else {
        return None;
    };
    let registers = match block.kind {
        BlockKind::Copy(_) => [Reg::Rsi, Reg::Rdi, Reg::Rcx],
        BlockKind::Fill => [Reg::Rdi, Reg::Rcx, Reg::Rax],
        BlockKind::Find(_) => [Reg::Rdi, Reg::Rsi, Reg::Rdx],
        BlockKind::Difference | BlockKind::Equal => return None,
    };
    registers.get(use_at).copied()
}

/// A search leaves its operands as they were and writes only its result
/// and [`crate::blocks::find_scratch`].
const fn searched(immediate: Immediate) -> Option<Match> {
    match immediate {
        Immediate::Block(Block {
            kind: BlockKind::Find(matching),
            ..
        }) => Some(matching),
        _ => None,
    }
}

const fn is_search(immediate: Immediate) -> bool {
    searched(immediate).is_some()
}

/// What the instruction for a chunk reads.
struct ChunkReads {
    /// Where the chunk is and goes, then what its steps read, in order.
    args: Vec<ValueId>,
    /// A bit for each argument that is a float.
    floats: u16,
}

impl ChunkReads {
    fn of(chunk: &Chunk) -> Self {
        let mut args = match &chunk.goal {
            Goal::Map { dest, .. } => vec![chunk.index, *dest],
            Goal::Totals(run) => {
                let mut args = vec![chunk.index, run.end, run.into];
                args.extend(run.weights);
                args
            }
        };
        let mut floats = 0;
        for step in &chunk.steps {
            match *step {
                Step::Expand(v, _) | Step::Load(v) => args.push(v),
                Step::Broadcast(v) => {
                    if chunk.format.is_some() && args.len() < 16 {
                        floats |= 1 << args.len();
                    }
                    args.push(v);
                }
                _ => {}
            }
        }
        Self { args, floats }
    }
}

const VECTORS: [Reg; 10] = [
    Reg::Xmm0,
    Reg::Xmm1,
    Reg::Xmm2,
    Reg::Xmm3,
    Reg::Xmm4,
    Reg::Xmm5,
    Reg::Xmm6,
    Reg::Xmm7,
    Reg::Xmm8,
    Reg::Xmm9,
];

/// Operations selected only on x86-64.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Extra {
    /// What only a system routine is built with.
    Raw(Raw),
    /// A constant in a vector register, for float instructions to read.
    FloatConstant,
    /// A constant in a general register, written once before a loop whose
    /// instructions cannot take it as an immediate.
    KeptConstant,
    /// A bitwise operation of a float's pattern in a vector register with a
    /// constant, such as a negation's exclusive or with the sign bit.
    FloatBits(Bitwise),
    /// All ones where the first float compares so with the second, else zero.
    FloatMask(FloatTest),
    /// The second operand where the first, a mask, is ones, else the third.
    FloatBlend,
    /// The float equal to a whole number that its format holds exactly, in
    /// as many bits as its immediate gives.
    FloatOfWhole,
    VexBits(Bitwise),
    ScaledAdd,
    ByteMap(Lanes),
    RotateImmediate,
    FloatBinary,
    /// BMI2's `mulx`: the high word of the product of `rdx` and any
    /// register, written to any register, leaving the operands as they were.
    HighProduct,
    /// BMI2's `shlx` and `shrx`: a shift that reads its number and its count
    /// from any registers and writes any register.
    ShiftAnywhere(ShiftDirection),
}

/// A batch of lanes worked out at once, and what registers it takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Lanes {
    /// Which of the program's chunks it is.
    chunk: usize,
    /// The vector registers its steps write.
    written: RegSet,
    /// Which operands are floats to fill lanes with, a bit for each, so may
    /// be in a vector register.
    floats: u16,
}

pub(crate) type Opcode = selection::Opcode<Extra>;
pub(crate) type Selected = selection::Selected<Extra, Reg>;

/// x86-64 as the shared selector reads it, under the System V calling
/// convention.
pub(crate) struct X86 {
    /// The target's table of system routines.
    routines: Routines,
    level: crate::features::Level,
}

impl Machine for X86 {
    type Reg = Reg;
    type Extra = Extra;

    const NAME: &'static str = "x86";
    const WORD_BITS: u16 = WORD_BITS;
    const ARG_REGISTERS: &'static [Reg] = &[
        Reg::Xmm7,
        Reg::Xmm6,
        Reg::Xmm5,
        Reg::Xmm4,
        Reg::Xmm3,
        Reg::Xmm2,
        Reg::Xmm1,
        Reg::Xmm0,
        Reg::Rdi,
        Reg::Rsi,
        Reg::Rdx,
        Reg::Rcx,
        Reg::R8,
        Reg::R9,
    ];
    const VECTOR_ARGUMENTS: usize = 8;
    const RESULT_REGISTERS: &'static [Reg] = &RESULT_REGISTERS;
    const EXIT_REGISTER: &'static [Reg] = &EXIT_REGISTER;
    const GPRS: RegSet = GPRS;
    const SCALARS: RegSet = SCALARS;
    const INDEX_DISPLACEMENT: bool = true;
    const SCALED_ADD: Option<Extra> = Some(Extra::ScaledAdd);

    fn byte_map(s: &mut Selector<'_, Self>, block: BlockId, id: usize) -> bool {
        let chunk = &s.source.byte_chunks()[id];
        if chunk.paired
            && !matches!(chunk.offset, faun_machine::ir::Offset::Bytes(d) if d <= i32::MAX - 28)
        {
            return false;
        }
        let ChunkReads { args, floats } = ChunkReads::of(chunk);
        // Expand the batch as one instruction so 128- and 256-bit temporaries
        // cannot be spilled into word slots. Fall back to scalar operations
        // where there are too few registers.
        let Some(written) = lanes::written(chunk, args.len()) else {
            return false;
        };
        let lanes = Lanes {
            chunk: id,
            written: RegSet::of(&written),
            floats,
        };
        s.emit(
            block,
            Opcode::Target(Extra::ByteMap(lanes)),
            None,
            &args,
            Immediate::None,
        );
        true
    }

    fn drafted(selector: &mut Selector<'_, Self>) {
        selector
            .draft
            .share_byte_bases(selector.source, &selector.preheaders);
        selector
            .draft
            .schedule_byte_sums(Extra::ScaledAdd, &selector.preheaders);
        if selector.machine.level >= crate::features::Level::V3 {
            floats::choose(&mut selector.draft);
        }
        floats::select_bits(&mut selector.draft);
        floats::convert_whole(&mut selector.draft);
        invariants::hoist(selector);
    }

    fn rematerialized(draft: &mut Draft<Extra, Reg>) {
        floats::load_constants(draft);
    }

    fn external(
        selector: &mut Selector<'_, Self>,
        block: BlockId,
        name: &str,
        result: Option<ValueId>,
        args: &[ValueId],
    ) -> Result<BlockId, String> {
        let routine = faun_machine::targets::find_routine(selector.machine.routines, name)
            .ok_or_else(|| format!("x86 has no selected call for `{name}`"))?;
        let args: Vec<_> = args.iter().map(|&arg| selector.vreg(arg)).collect();
        let mut builder = Builder::new(selector, block);
        let computed = routine(&mut builder, &args);
        let block = builder.block();
        if let Some(result) = result {
            selector.define_as(result, computed);
        }
        Ok(block)
    }
}

pub(crate) type Constraint = registers::Constraint<Reg>;
pub(crate) type OperandSpec = registers::OperandSpec<Reg>;

/// What x86-64 says of an opcode.
pub(crate) trait Described: Copy {
    fn is_in_place(self) -> bool;

    fn arithmetic_operand(self, use_at: usize) -> Option<Reg>;

    fn result_constraint(self) -> Constraint;

    /// The registers it overwrites besides its result.
    fn clobbers(self) -> RegSet;

    /// The registers its expansion writes while it still reads its operands.
    fn scratch(self) -> RegSet;
}

impl Described for Opcode {
    fn is_in_place(self) -> bool {
        matches!(
            self,
            Self::Add
                | Self::Multiply
                | Self::Subtract
                | Self::And
                | Self::Or
                | Self::Xor
                | Self::ShiftUp
                | Self::ShiftDown
                | Self::RotateLeft
                | Self::SwapBytes
                | Self::Monus
                | Self::Convert
                | Self::Shift
                | Self::Target(Extra::FloatBits(_))
        )
    }

    fn arithmetic_operand(self, use_at: usize) -> Option<Reg> {
        match (self, use_at) {
            (Self::Divide | Self::Modulo | Self::MultiplyHigh, 0) => Some(Reg::Rax),
            (Self::Target(Extra::HighProduct), 0) => Some(Reg::Rdx),
            (Self::ShiftUp | Self::ShiftDown | Self::RotateLeft | Self::MultiplyHigh, 1) => {
                Some(Reg::Rcx)
            }
            _ => None,
        }
    }

    fn result_constraint(self) -> Constraint {
        match self {
            Self::Divide
            | Self::Call
            | Self::Digits
            | Self::Target(Extra::Raw(
                Raw::SystemCall(_)
                | Raw::Child
                | Raw::Import { .. }
                | Raw::Call
                | Raw::Clone
                | Raw::Exchange,
            )) => Constraint::Fixed(Reg::Rax),
            Self::Modulo | Self::MultiplyHigh => Constraint::Fixed(Reg::Rdx),
            _ => Constraint::Any,
        }
    }

    /// The registers it overwrites besides its result.
    fn clobbers(self) -> RegSet {
        match self {
            Self::Divide => RegSet::of(&[Reg::Rdx]),
            Self::Modulo | Self::MultiplyHigh => RegSet::of(&[Reg::Rax]),
            Self::Target(Extra::ByteMap(lanes)) => lanes.written,
            Self::Digits => RegSet::of(&DIGIT_CLOBBERS),
            Self::Block => RegSet::of(&BLOCK_CLOBBERS),
            Self::Call | Self::Target(Extra::Raw(Raw::Call)) => RegSet::of(&CALL_CLOBBERS),
            Self::Target(Extra::Raw(
                Raw::SystemCall(_) | Raw::Exit | Raw::Child | Raw::Clone | Raw::EndThread,
            )) => RegSet::of(&KERNEL_CLOBBERS),
            Self::Target(Extra::Raw(Raw::Import { .. })) => RegSet::of(&WINDOWS_CLOBBERS),
            _ => RegSet::EMPTY,
        }
    }

    /// The registers its expansion writes while it still reads its operands.
    fn scratch(self) -> RegSet {
        match self {
            // `rdx` is cleared before the divisor is read.
            Self::Divide | Self::Modulo => RegSet::of(&[Reg::Rdx]),
            // Each writes `rax` before it reads its last operand: the number
            // of the system call, or the address of the function.
            Self::Target(Extra::Raw(
                Raw::SystemCall(_) | Raw::Exit | Raw::Child | Raw::Clone | Raw::EndThread,
            )) => RegSet::of(&[Reg::Rax]),
            // `rbp` holds where the stack was while the last operands are
            // written to it.
            Self::Target(Extra::Raw(Raw::Import { .. })) => RegSet::of(&[Reg::Rbp]),
            Self::Target(Extra::ByteMap(lanes)) => lanes.written,
            Self::Digits => RegSet::of(&[Reg::R8, Reg::R9, Reg::R10]),
            Self::Block => {
                let words = [Reg::R8, Reg::R9, Reg::R10, Reg::R11];
                RegSet::of(&words).union(RegSet::of(&crate::blocks::RUN_VECTORS))
            }
            _ => RegSet::EMPTY,
        }
    }
}

/// What a call following the C calling convention may overwrite.
pub(crate) const CALL_CLOBBERS: [Reg; 25] = [
    Reg::Rax,
    Reg::Rcx,
    Reg::Rdx,
    Reg::Rsi,
    Reg::Rdi,
    Reg::R8,
    Reg::R9,
    Reg::R10,
    Reg::R11,
    Reg::Xmm0,
    Reg::Xmm1,
    Reg::Xmm2,
    Reg::Xmm3,
    Reg::Xmm4,
    Reg::Xmm5,
    Reg::Xmm6,
    Reg::Xmm7,
    Reg::Xmm8,
    Reg::Xmm9,
    Reg::Xmm10,
    Reg::Xmm11,
    Reg::Xmm12,
    Reg::Xmm13,
    Reg::Xmm14,
    Reg::Xmm15,
];

/// What Linux's `syscall` overwrites: `rax` with its result, and `rcx` and
/// `r11`.
const KERNEL_CLOBBERS: [Reg; 3] = [Reg::Rax, Reg::Rcx, Reg::R11];

/// What a function of Windows may overwrite.
const WINDOWS_CLOBBERS: [Reg; 13] = [
    Reg::Rax,
    Reg::Rcx,
    Reg::Rdx,
    Reg::R8,
    Reg::R9,
    Reg::R10,
    Reg::R11,
    Reg::Xmm0,
    Reg::Xmm1,
    Reg::Xmm2,
    Reg::Xmm3,
    Reg::Xmm4,
    Reg::Xmm5,
];

/// Where Linux's `syscall` reads its operands.
const KERNEL_ARGUMENTS: [Reg; 6] = [Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::R10, Reg::R8, Reg::R9];

/// Where a function of Windows reads its first operands. The rest are on the
/// stack.
const WINDOWS_ARGUMENTS: [Reg; 4] = [Reg::Rcx, Reg::Rdx, Reg::R8, Reg::R9];

/// Where a raw instruction reads its operand at `use_at`, if it must be in
/// one register.
fn raw_operand(raw: Raw, use_at: usize) -> Option<Reg> {
    match raw {
        Raw::SystemCall(_) | Raw::Child | Raw::Clone | Raw::EndThread => {
            KERNEL_ARGUMENTS.get(use_at).copied()
        }
        Raw::Exchange => [Reg::Rdi, Reg::Rax].get(use_at).copied(),
        Raw::Import { .. } => WINDOWS_ARGUMENTS.get(use_at).copied(),
        Raw::Call => match use_at {
            0 => Some(Reg::Rax),
            _ => X86::argument_registers(0).get(use_at - 1).copied(),
        },
        Raw::Exit | Raw::RestartThread => Some(Reg::Rdi),
        Raw::Kept(_) | Raw::Thread(_) | Raw::LoadShared => None,
    }
}

pub(crate) const GPRS: RegSet = RegSet::numbered(0, 15);
const XMMS: RegSet = RegSet::numbered(16, 31);
const SCALARS: RegSet = GPRS.union(XMMS);

/// Where the registers may place an instruction's operands.
trait Placed {
    fn can_place_result_anywhere(self) -> bool;
    /// The registers it overwrites besides its result.
    fn clobbers(self) -> RegSet;
    /// The registers its expansion writes while it still reads its operands.
    fn scratch(self) -> RegSet;
    fn operand_spec(self, at: usize) -> Option<OperandSpec>;
    fn allowed(self, position: Position) -> RegSet;
    /// Whether its result, tied to its first operand, could as well be
    /// written over its second.
    fn commutes(self) -> bool;
}

impl Placed for Inst {
    /// A sum can be emitted as an address computation, which reads both
    /// operands where they are.
    fn can_place_result_anywhere(self) -> bool {
        self.opcode == Opcode::Add && matches!(self.immediate, Immediate::Bits(_))
    }

    fn clobbers(self) -> RegSet {
        if self.opcode == Opcode::Block
            && let Some(matching) = searched(self.immediate)
        {
            RegSet::of(crate::blocks::find_scratch(matching))
        } else {
            self.opcode.clobbers()
        }
    }

    fn scratch(self) -> RegSet {
        if self.opcode == Opcode::Block
            && let Some(matching) = searched(self.immediate)
        {
            RegSet::of(crate::blocks::find_scratch(matching))
        } else {
            self.opcode.scratch()
        }
    }

    fn operand_spec(self, at: usize) -> Option<OperandSpec> {
        let def = usize::from(self.result.is_some());
        if at < def {
            let constraint = match (self.opcode, self.immediate) {
                (Opcode::CallResult, Immediate::Integer(place)) => {
                    Constraint::Fixed(*RESULT_REGISTERS.get(usize::try_from(place).ok()?)?)
                }
                (Opcode::Block, immediate) if is_search(immediate) => Constraint::Fixed(Reg::Rax),
                _ => self.opcode.result_constraint(),
            };
            return Some(OperandSpec {
                constraint,
                allowed: self.allowed(Position::Result),
            });
        }
        let use_at = at.checked_sub(def)?;
        let constraint = match self.opcode {
            Opcode::Float if matches!(self.immediate, Immediate::Float(float) if overwritten(float) == Some(use_at)) => {
                Constraint::Tied
            }
            op if op.is_in_place() && use_at == 0 && !self.can_place_result_anywhere() => {
                Constraint::Tied
            }
            op if let Some(reg) = op.arithmetic_operand(use_at) => Constraint::Fixed(reg),
            Opcode::Call | Opcode::Digits => {
                Constraint::Fixed(X86::argument_register(self.immediate, use_at)?)
            }
            Opcode::Block => Constraint::Fixed(block_operand(self.immediate, use_at)?),
            Opcode::Target(Extra::Raw(raw)) => {
                raw_operand(raw, use_at).map_or(Constraint::Any, Constraint::Fixed)
            }
            _ => Constraint::Any,
        };
        Some(OperandSpec {
            constraint,
            allowed: self.allowed(Position::Operand(use_at)),
        })
    }

    fn commutes(self) -> bool {
        matches!(
            self.opcode,
            Opcode::Add | Opcode::Multiply | Opcode::And | Opcode::Or | Opcode::Xor
        ) && !self.can_place_result_anywhere()
            && self.operands.len() == 2
    }

    fn allowed(self, position: Position) -> RegSet {
        match self.opcode {
            Opcode::FloatNotAbove | Opcode::Truncate if position != Position::Result => XMMS,
            Opcode::Call if matches!(position, Position::Operand(at) if at < self.immediate.float_arguments()) => {
                XMMS
            }
            Opcode::Target(Extra::FloatOfWhole) if position == Position::Result => XMMS,
            Opcode::Float
            | Opcode::Target(
                Extra::FloatConstant
                | Extra::FloatBits(_)
                | Extra::VexBits(_)
                | Extra::FloatBinary
                | Extra::FloatMask(_)
                | Extra::FloatBlend,
            ) => XMMS,
            // Every scalar already fits a word, and a conversion that keeps
            // every bit gives no width, so neither emits an instruction, and
            // neither must force an otherwise floating chain through the
            // integer bank.
            Opcode::Convert if matches!(self.immediate, Immediate::Bits(64) | Immediate::None) => {
                SCALARS
            }
            Opcode::Load if position == Position::Result && self.immediate.fits_either_bank() => {
                SCALARS
            }
            Opcode::Store
                if position == Position::Operand(1) && self.immediate.fits_either_bank() =>
            {
                SCALARS
            }
            Opcode::Target(Extra::ByteMap(lanes)) if matches!(position, Position::Operand(at) if lanes.floats >> at & 1 == 1) => {
                SCALARS
            }
            Opcode::LoadIncoming
            | Opcode::LoadOutgoing
            | Opcode::StoreIncoming
            | Opcode::StoreOutgoing => SCALARS,
            _ => GPRS,
        }
    }
}

/// The operand a float instruction writes its result over: the left of a
/// binary one, and the addend of `vfmadd231`.
const fn overwritten(float: barb::float::Float) -> Option<usize> {
    match float.operation.arity() {
        2 => Some(0),
        3 => Some(2),
        _ => None,
    }
}

type Terminator = registers::Terminator<Reg>;
type Inst = selection::Inst<Extra>;

/// Results after the first are returned in registers a call overwrites
/// anyway, so the caller reads them without a trip through memory; any
/// results past these are returned on the stack.
const RESULT_REGISTERS: [Reg; 6] = [Reg::Rax, Reg::Rdx, Reg::Rcx, Reg::Rsi, Reg::Rdi, Reg::R8];

pub(crate) const CALL_ABI: faun_machine::targets::CallAbi =
    faun_machine::targets::CallAbi::Registers {
        arguments: X86::ARG_REGISTERS.len() - X86::VECTOR_ARGUMENTS,
        results: RESULT_REGISTERS.len(),
    };

/// The program's entry returns its exit status here.
const EXIT_REGISTER: [Reg; 1] = [Reg::Rdi];

/// Selects `source`, building each system routine it calls from `routines`.
pub(crate) fn select(
    source: &Program,
    options: Options,
    routines: Routines,
) -> Result<crate::system::Selection, String> {
    let selection::Selection {
        mut selected,
        facts,
        ..
    } = selection::select(
        source,
        X86 {
            routines,
            level: options.level,
        },
    )?;
    if options.level >= crate::features::Level::V3 {
        use_three_operands(&mut selected);
    }
    Ok(crate::system::Selection {
        selected,
        entry: owner_of(source.entry()),
        facts,
    })
}

/// Replaces the opcodes that write over their left operand with ones that
/// name a separate result, which level 3 has.
///
/// Selection matches on the ordinary opcodes, so this runs after it. The
/// encoder still uses the older, shorter form if the result is allocated to
/// the left operand's register.
fn use_three_operands(selected: &mut Selected) {
    for inst in &mut selected.instructions {
        inst.opcode = match (inst.opcode, inst.immediate) {
            (
                Opcode::RotateLeft,
                Immediate::Rotate {
                    bits: 32 | 64,
                    by: Some(_),
                },
            ) => Opcode::Target(Extra::RotateImmediate),
            (Opcode::Float, Immediate::Float(float))
                if float.operation.arity() == 2 && !float.operation.is_fused() =>
            {
                Opcode::Target(Extra::FloatBinary)
            }
            (Opcode::Target(Extra::FloatBits(op)), _) => Opcode::Target(Extra::VexBits(op)),
            (Opcode::MultiplyHigh, _) => Opcode::Target(Extra::HighProduct),
            (Opcode::ShiftUp, _) => Opcode::Target(Extra::ShiftAnywhere(ShiftDirection::Left)),
            (Opcode::ShiftDown, _) => Opcode::Target(Extra::ShiftAnywhere(ShiftDirection::Right)),
            (opcode, _) => opcode,
        };
    }
}

pub(crate) fn allocate(
    selection: &crate::system::Selection,
    source: &Program,
    options: Options,
    system: &mut dyn System,
) -> Result<crate::machine::Allocated, String> {
    register_allocate::allocate(selection, source, options, system)
}

#[cfg(test)]
pub(crate) fn select_plain(source: &Program) -> Result<Selected, String> {
    Ok(selection::select(
        source,
        X86 {
            routines: &[],
            level: crate::features::Level::DEFAULT,
        },
    )?
    .selected)
}

#[cfg(test)]
pub(crate) fn select_and_allocate(source: &Program) -> Result<crate::machine::Allocated, String> {
    let options = Options {
        level: crate::features::Level::DEFAULT,
        frame_pointers: FramePointers::Omitted,
    };
    let selection = select(source, options, &[])?;
    allocate(&selection, source, options, &mut NoSystem)
}

/// For programs that ask an operating system for nothing.
#[cfg(test)]
struct NoSystem;

#[cfg(test)]
impl System for NoSystem {
    fn start(&mut self, _: crate::system::ProgramUses, _: &mut crate::machine::Assembler) {}

    fn exit(&mut self, asm: &mut crate::machine::Assembler) {
        asm.halt();
    }

    fn kept(&self, id: u8) -> faun_machine::ir::DataId {
        unreachable!("a program that asks for nothing keeps nothing, not {id}")
    }
}

/// Whether each function except the entry keeps a frame pointer in `rbp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FramePointers {
    Kept,
    Omitted,
}

#[cfg(test)]
mod tests {
    use super::*;
    use barb::index::Range;
    use faun_machine::ir::{Binary, Class, FunctionId, Offset, Relation, Width, validate};
    use faun_regalloc::selection::{Callee, vreg};

    #[test]
    fn allocated_code_encodes() {
        let program = faun_machine::programs::carries_a_total_into_an_arm(3);
        let allocated = select_and_allocate(&program).unwrap();
        let code = crate::encode::encode(&allocated, 0);
        assert!(!code.bytes.is_empty());
    }

    fn indexed_slot(field: i32) -> crate::machine::Allocated {
        let (mut program, main) = Program::new("main");
        let slot = program.declare("slot", &[Class::Address, Class::Word, Class::Word], &[]);
        program.define(slot, |b, params| {
            let [buffer, index, value] = params[..] else {
                unreachable!("a slot has a buffer, an index and a value");
            };
            let stride = b.constant(Class::Word, 24);
            let skipped = b.binary(Binary::Mul, index, stride);
            let header = b.constant(Class::Word, 48);
            let offset = b.binary(Binary::Add, header, skipped);
            let base = b.convert(Class::Word, buffer);
            let at = b.binary(Binary::Add, base, offset);
            let at = b.convert(Class::Address, at);
            for field in [0, 8, field] {
                b.store(Width::Word, at, Offset::Bytes(field), value);
            }
            b.ret(&[]);
        });
        program.define(main, |b, _| {
            let zero = b.constant(Class::Word, 0);
            b.ret(&[zero]);
        });
        select_and_allocate(&program).unwrap()
    }

    #[test]
    fn three_slot_stores_use_one_multiply_and_displacements() {
        use crate::machine::{Address, Inst, Memory};
        let code = indexed_slot(16);
        assert!(code.instructions().windows(4).any(|window| matches!(
            window,
            [
                Inst::MultiplyImmediate { immediate: 24, .. },
                Inst::Store {
                    to: Memory::At(Address {
                        index: Some(_),
                        displacement: 48,
                        ..
                    }),
                    ..
                },
                Inst::Store {
                    to: Memory::At(Address {
                        index: Some(_),
                        displacement: 56,
                        ..
                    }),
                    ..
                },
                Inst::Store {
                    to: Memory::At(Address {
                        index: Some(_),
                        displacement: 64,
                        ..
                    }),
                    ..
                },
            ]
        )));
    }

    #[test]
    fn a_step_back_that_cannot_wrap_is_a_displacement() {
        use crate::machine::{Inst, Memory};
        for (least, displacement) in [(1, -1), (0, 0)] {
            let (mut program, main) = Program::new("main");
            let bits = Class::fixed(32);
            let index = Class::Bounded(barb::Bounds {
                low: least,
                high: Some(1000),
            });
            let before = program.declare("before", &[Class::Address, index], &[Class::fixed(8)]);
            program.define(before, |b, params| {
                let one = b.constant(Class::Word, 1);
                let back = b.binary_at(bits, Binary::Sub, params[1], one);
                let back = b.convert(Class::Word, back);
                let base = b.convert(Class::Word, params[0]);
                let at = b.binary(Binary::Add, base, back);
                let at = b.convert(Class::Address, at);
                let byte = b.load(Width::Byte, at, Offset::Bytes(0));
                b.ret(&[byte]);
            });
            program.define(main, |b, _| {
                let zero = b.constant(Class::Word, 0);
                b.ret(&[zero]);
            });
            let code = select_and_allocate(&program).unwrap();
            let displacements: Vec<i32> = code
                .instructions()
                .iter()
                .filter_map(|inst| match *inst {
                    Inst::Load {
                        from: Memory::At(from),
                        ..
                    } if from.index.is_some() => Some(from.displacement),
                    _ => None,
                })
                .collect();
            assert_eq!(displacements, [displacement], "from {least}");
        }
    }

    #[test]
    fn keeps_slot_base_add_when_displacement_would_widen() {
        use crate::machine::{Inst, Memory};
        let code = indexed_slot(96);
        let displacements: Vec<i32> = code
            .instructions()
            .iter()
            .filter_map(|inst| match *inst {
                Inst::Store {
                    to: Memory::At(to), ..
                } if to.index.is_some() => Some(to.displacement),
                _ => None,
            })
            .collect();
        assert_eq!(displacements, [0, 8, 96]);
    }

    #[test]
    fn an_instruction_written_for_no_line_is_at_the_line_before_it() {
        use crate::machine::Inst;
        let (mut program, main) = Program::new("main");
        let put = program.declare("put", &[Class::Address, Class::Word], &[]);
        let place = Some(program.places().on_line("put.fn", 7));
        program.define(put, |b, params| {
            b.store(Width::Word, params[0], Offset::Bytes(0), params[1]);
            let sum = b.in_place_of(place, |b| b.binary(Binary::Add, params[1], params[1]));
            b.store(Width::Word, params[0], Offset::Bytes(8), sum);
            b.ret(&[]);
        });
        program.define(main, |b, _| {
            let zero = b.constant(Class::Word, 0);
            b.ret(&[zero]);
        });

        let allocated = select_and_allocate(&program).unwrap();
        let stores: Vec<_> = allocated
            .instructions()
            .iter()
            .zip(allocated.lines())
            .filter(|(inst, _)| matches!(inst, Inst::Store { .. }))
            .map(|(_, line)| line.map(|at| at.line))
            .collect();
        // The store before the sum follows nothing that has a line.
        assert_eq!(stores, [None, Some(7)]);
    }

    #[test]
    fn call_spills_before_and_reloads_after() {
        use crate::machine::Inst;
        let (mut program, main) = Program::new("main");
        let helper = program.declare("helper", &[], &[Class::Word]);
        // Calling itself, it may write every register a call may.
        program.define(helper, |builder, _| {
            let result = builder.call_one(helper, &[]);
            let three = builder.constant(Class::Word, 3);
            let sum = builder.binary(Binary::Add, result, three);
            builder.ret(&[sum]);
        });
        // More values are live across the call than a call leaves registers
        // for, so some wait in memory.
        program.define(main, |builder, _| {
            let one = builder.constant(Class::Word, 1);
            let across: Vec<_> = (0..8)
                .map(|at| {
                    let other = builder.constant(Class::Word, at);
                    builder.binary(Binary::Add, one, other)
                })
                .collect();
            let mut sum = builder.call_one(helper, &[]);
            for value in across {
                sum = builder.binary(Binary::Add, sum, value);
            }
            builder.ret(&[sum]);
        });

        let allocated = select_and_allocate(&program).unwrap();
        let instructions = allocated.instructions();
        let call = instructions
            .iter()
            .position(|inst| matches!(inst, Inst::Call { .. }))
            .unwrap();
        assert!(instructions[..call].iter().any(Inst::is_spill));
        assert!(instructions[call + 1..].iter().any(Inst::is_reload));
    }

    /// Converting a byte to a word changes no bit and selects no conversion,
    /// but converting a word to a byte keeps the conversion that clears the
    /// high bits.
    #[test]
    fn widening_conversion_selects_nothing() {
        let (mut program, main) = Program::new("main");
        let put = program.declare("put", &[Class::Address, Class::fixed(8), Class::Word], &[]);
        program.define(put, |b, params| {
            let word = b.convert(Class::Word, params[1]);
            b.store(Width::Word, params[0], Offset::Bytes(0), word);
            let byte = b.convert(Class::fixed(8), params[2]);
            b.store(Width::Word, params[0], Offset::Bytes(8), byte);
            b.ret(&[]);
        });
        program.define(main, |b, _| {
            let address = b.constant(Class::Address, 0);
            let byte = b.constant(Class::fixed(8), 7);
            let word = b.constant(Class::Word, 0x1234);
            b.call(put, &[address, byte, word]);
            b.ret(&[]);
        });
        let selected = select_plain(&program).unwrap();
        let converts = selected
            .order
            .iter()
            .filter(|&&id| selected.instructions[id].opcode == Opcode::Convert)
            .count();
        assert_eq!(converts, 1);
        let byte = program.values(program.region(program.function(put).body().unwrap()).params)[1];
        assert!(selected.order.iter().any(|&id| {
            let inst = selected.instructions[id];
            inst.opcode == Opcode::Store
                && selected.operands[inst.operands.range()][1] == vreg(byte)
        }));
    }

    /// A conversion that emits nothing leaves its value in either bank, so
    /// a pattern loaded for float arithmetic need not pass through an
    /// integer register; one that narrows needs an integer instruction.
    #[test]
    fn only_a_conversion_that_narrows_needs_the_integer_bank() {
        let convert = |immediate| Inst {
            opcode: Opcode::Convert,
            result: Some(VReg::at(1)),
            operands: Range::EMPTY,
            immediate,
            at: faun_machine::ir::Line::default(),
        };
        for immediate in [Immediate::None, Immediate::Bits(64)] {
            assert_eq!(convert(immediate).allowed(Position::Result), SCALARS);
            assert_eq!(convert(immediate).allowed(Position::Operand(0)), SCALARS);
        }
        assert_eq!(
            convert(Immediate::Bits(30)).allowed(Position::Operand(0)),
            GPRS
        );
    }

    /// The scale, the displacement and the width of each `lea` that shifts its
    /// index.
    fn scaled_sums(
        program: &crate::machine::Allocated,
    ) -> Vec<(u8, i32, crate::machine::RegisterWidth)> {
        let scaled = |inst: &_| match *inst {
            crate::machine::Inst::Lea { sum, width, .. } => {
                let index = sum.index.filter(|index| index.scale > 0)?;
                Some((index.scale, sum.displacement, width))
            }
            _ => None,
        };
        program.instructions().iter().filter_map(scaled).collect()
    }

    #[test]
    fn a_scaled_add_absorbs_only_a_shift_with_one_use() {
        use crate::machine::{Inst, RegisterWidth};
        for shared in [false, true] {
            let (mut program, main) = Program::new("main");
            let data = program.intern(&[7, 5]);
            program.define(main, |b, _| {
                let address = b.address_of(data);
                let base = b.load_as(Width::Byte, address, Offset::Bytes(0), Class::fixed(8));
                let index = b.load_as(Width::Byte, address, Offset::Bytes(1), Class::fixed(8));
                let small = Class::fixed(16);
                let scaled = b.shift(small, faun_machine::ir::Direction::Up, index, 2);
                let sum = b.binary_at(small, Binary::Add, base, scaled);
                let sum = if shared {
                    b.binary_at(small, Binary::Add, sum, scaled)
                } else {
                    sum
                };
                let answer = b.convert(Class::Word, sum);
                b.ret(&[answer]);
            });
            let allocated = select_and_allocate(&program).unwrap();
            let sums = [(2, 0, RegisterWidth::Low32)];
            assert_eq!(scaled_sums(&allocated), sums[usize::from(shared)..]);
            let code = allocated.instructions();
            assert_eq!(
                code.iter()
                    .filter(|inst| matches!(inst, Inst::Shift { .. }))
                    .count(),
                usize::from(shared)
            );
        }
    }

    /// The address of an element past a header is one sum, unless what it
    /// adds is read again.
    #[test]
    fn a_scaled_add_takes_a_header_only_it_reads() {
        use crate::machine::RegisterWidth;
        for shared in [false, true] {
            let (mut program, main) = Program::new("main");
            let data = program.intern(&[7, 5]);
            program.define(main, |b, _| {
                let address = b.address_of(data);
                let base = b.load_as(Width::Byte, address, Offset::Bytes(0), Class::fixed(8));
                let index = b.load_as(Width::Byte, address, Offset::Bytes(1), Class::fixed(8));
                let [base, index] = [base, index].map(|value| b.convert(Class::Word, value));
                let scaled = b.shift(Class::Word, faun_machine::ir::Direction::Up, index, 3);
                let header = b.constant(Class::Word, 24);
                let past = b.binary(Binary::Add, header, scaled);
                let sum = b.binary(Binary::Add, base, past);
                let answer = if shared {
                    b.binary(Binary::Xor, sum, past)
                } else {
                    sum
                };
                b.ret(&[answer]);
            });
            let allocated = select_and_allocate(&program).unwrap();
            let sums = [(3, 24, RegisterWidth::Word)];
            assert_eq!(scaled_sums(&allocated), sums[usize::from(shared)..]);
        }
    }

    #[test]
    fn a_sum_releases_two_bytes_before_later_loads() {
        for shared in [false, true] {
            let program = narrow_sums_in_loop(shared);
            let selected = select_plain(&program).unwrap();
            let block = selected
                .blocks
                .iter()
                .find(|block| {
                    selected.order[block.instructions.range()]
                        .iter()
                        .filter(|&&id| selected.instructions[id].opcode == Opcode::Load)
                        .count()
                        == 4
                })
                .unwrap();
            let operations = &selected.order[block.instructions.range()];
            let first_sum = operations
                .iter()
                .position(|&id| {
                    let inst = selected.instructions[id];
                    inst.opcode == Opcode::Add && inst.immediate == Immediate::Bits(10)
                })
                .unwrap();
            let third_load = operations
                .iter()
                .enumerate()
                .filter(|&(_, &id)| selected.instructions[id].opcode == Opcode::Load)
                .nth(2)
                .unwrap()
                .0;
            assert_eq!(first_sum < third_load, !shared);
        }
    }

    fn narrow_sums_in_loop(shared: bool) -> Program {
        let (mut program, main) = Program::new("main");
        let data = program.intern(&[1, 2, 3, 4]);
        program.define(main, |b, _| {
            let zero = b.constant(Class::Word, 0);
            let one = b.constant(Class::Word, 1);
            let bound = b.constant(Class::Word, 100);
            let address = b.address_of(data);
            let result = b.loop_(&[zero, zero], &[Class::Word; 2], |b, args| {
                let again = b.compare(Relation::Less, args[0], bound);
                let sum = b.if_(
                    again,
                    &[Class::Word],
                    |b| {
                        let sum = read_byte_sum(b, address, shared);
                        b.yield_(&[sum]);
                    },
                    |b| b.break_(args),
                )[0];
                let next = b.binary(Binary::Add, args[0], one);
                b.continue_(&[next, sum]);
            });
            b.ret(&[result[1]]);
        });
        program
    }

    fn read_byte_sum(b: &mut faun_machine::ir::Builder, address: ValueId, shared: bool) -> ValueId {
        let bytes = [0, 1, 2, 3].map(|at| b.load(Width::Byte, address, Offset::Bytes(at)));
        let pair = Class::fixed(10);
        let first = b.binary_at(pair, Binary::Add, bytes[0], bytes[1]);
        let last = b.binary_at(pair, Binary::Add, bytes[2], bytes[3]);
        let class = Class::fixed(12);
        let sum = b.binary_at(class, Binary::Add, first, last);
        let sum = if shared {
            b.binary_at(class, Binary::Add, sum, bytes[0])
        } else {
            sum
        };
        b.convert(Class::Word, sum)
    }

    #[test]
    fn indexed_bytes_share_their_base_when_both_inputs_stop_being_live() {
        for keep_buffer in [false, true] {
            let program = indexed_bytes(keep_buffer);
            let selected = select_plain(&program).unwrap();
            let adds = selected
                .instructions
                .iter()
                .filter(|inst| inst.opcode == Opcode::Add && inst.immediate == Immediate::Bits(64))
                .count();
            assert_eq!(adds, if keep_buffer { 10 } else { 3 });
            let nearby = selected
                .instructions
                .iter()
                .filter(|inst| {
                    inst.opcode == Opcode::Load
                        && matches!(
                            inst.immediate,
                            Immediate::Memory {
                                offset: Offset::Bytes(1),
                                ..
                            }
                        )
                })
                .count();
            assert_eq!(nearby, if keep_buffer { 0 } else { 3 });
            assert!(selected.instructions.iter().any(|inst| {
                inst.opcode == Opcode::Add && inst.immediate == Immediate::Bits(8)
            }));
        }
    }

    fn indexed_bytes(keep_buffer: bool) -> Program {
        let (mut program, main) = Program::new("main");
        program.define(main, |b, _| {
            let zero = b.constant(Class::Word, 0);
            b.ret(&[zero]);
        });
        let scan = program.declare("scan", &[Class::Address, Class::Word, Class::Word], &[]);
        program.define(scan, |b, params| {
            let [buffer, start, end] = [params[0], params[1], params[2]];
            let zero = b.constant(Class::Word, 0);
            let base = b.convert(Class::Word, buffer);
            b.loop_(&[zero], &[], |b, state| {
                let at = state[0];
                let done = b.compare(Relation::Equal, at, end);
                b.exit_if(done, |b| b.break_(&[]));
                let one = b.constant(Class::Word, 1);
                for (mask, displacement) in [(1, 0), (2, 0), (3, 0), (4, 127), (5, 0)] {
                    let bits = b.constant(Class::Word, mask);
                    let index = b.binary(Binary::Xor, at, bits);
                    let index = if mask == 5 {
                        let index = b.convert(Class::fixed(8), index);
                        b.binary_at(Class::fixed(8), Binary::Add, index, one)
                    } else {
                        b.binary(Binary::Add, index, one)
                    };
                    let offset = b.binary(Binary::Add, start, index);
                    let address = b.binary(Binary::Add, base, offset);
                    let address = b.convert(Class::Address, address);
                    b.load(Width::Byte, address, Offset::Bytes(displacement));
                }
                let next = b.binary(Binary::Add, at, one);
                b.continue_(&[next]);
            });
            if keep_buffer {
                b.store(Width::Byte, buffer, Offset::Bytes(0), zero);
            }
            b.ret(&[]);
        });
        program
    }

    #[test]
    fn regions_become_blocks_with_edge_arguments() {
        let program = faun_machine::programs::carries_a_total_into_an_arm(3);
        validate(&program).unwrap();
        let selected = select_plain(&program).unwrap();
        assert!(selected.blocks.len() > program.functions().len());
        assert!(selected.blocks.iter().any(|block| {
            matches!(block.terminator, Terminator::Jump { args, .. } if !args.is_empty())
        }));
    }

    #[test]
    fn selection_branches_only_on_a_runtime_condition() {
        for (number, reachable) in [(Some(0), vec![7]), (Some(1), vec![9]), (None, vec![7, 9])] {
            let program = conditional_return(number);
            validate(&program).unwrap();
            let selected = select_plain(&program).unwrap();
            let branches = selected
                .blocks
                .iter()
                .filter(|block| matches!(block.terminator, Terminator::Branch { .. }))
                .count();
            assert_eq!(branches, usize::from(number.is_none()));
            let mut constants: Vec<_> = selected
                .order
                .iter()
                .filter_map(|&id| {
                    let inst = selected.instructions[id];
                    match (inst.opcode, inst.immediate) {
                        (Opcode::Constant, Immediate::Integer(value)) => Some(value),
                        _ => None,
                    }
                })
                .collect();
            constants.sort_unstable();
            assert_eq!(constants, reachable);
        }
    }

    fn conditional_return(number: Option<u64>) -> Program {
        let (mut program, main) = Program::new("main");
        let data = program.intern(&[1]);
        program.define(main, |b, _| {
            let condition = if let Some(number) = number {
                b.constant(Class::fixed(1), number)
            } else {
                let address = b.address_of(data);
                b.load(Width::Byte, address, Offset::Bytes(0))
            };
            b.if_(
                condition,
                &[],
                |b| {
                    let then = b.constant(Class::Word, 9);
                    b.ret(&[then]);
                },
                |b| {
                    let otherwise = b.constant(Class::Word, 7);
                    b.ret(&[otherwise]);
                },
            );
        });
        program
    }

    /// 0 where `left` is less than `right`, 1 where they are equal, else 2.
    fn way(b: &mut faun_machine::ir::Builder, left: ValueId, right: ValueId) -> ValueId {
        let answer = |b: &mut faun_machine::ir::Builder, way| {
            let way = b.constant(Class::Word, way);
            b.yield_(&[way]);
        };
        let less = b.compare(Relation::Less, left, right);
        b.if_(
            less,
            &[Class::Word],
            |b| answer(b, 0),
            |b| {
                let same = b.compare(Relation::Equal, left, right);
                let ways = b.if_(same, &[Class::Word], |b| answer(b, 1), |b| answer(b, 2));
                b.yield_(&ways);
            },
        )[0]
    }

    /// Which way two numbers compare, tested for one and then for another.
    /// With `kept`, the way is also returned.
    fn three_ways(kept: bool) -> Program {
        let (mut program, main) = Program::new("main");
        let data = program.intern(&[1, 2]);
        program.define(main, |b, _| {
            let address = b.address_of(data);
            let [left, right] = [0, 1].map(|at| b.load(Width::Byte, address, Offset::Bytes(at)));
            let way = way(b, left, right);
            let returns = |b: &mut faun_machine::ir::Builder, number| {
                let number = b.constant(Class::Word, number);
                let number = if kept {
                    b.binary(Binary::Add, number, way)
                } else {
                    number
                };
                b.ret(&[number]);
            };
            let zero = b.constant(Class::Word, 0);
            let is_less = b.compare(Relation::Equal, way, zero);
            b.if_(
                is_less,
                &[],
                |b| returns(b, 70),
                |b| {
                    let one = b.constant(Class::Word, 1);
                    let is_same = b.compare(Relation::Equal, way, one);
                    b.if_(is_same, &[], |b| returns(b, 80), |b| returns(b, 90));
                },
            );
        });
        program
    }

    #[test]
    fn a_way_tested_again_beyond_the_first_test_is_tested_once() {
        for kept in [false, true] {
            let program = three_ways(kept);
            validate(&program).unwrap();
            let selected = select_plain(&program).unwrap();
            let branches = (selected.blocks.iter())
                .filter(|block| matches!(block.terminator, Terminator::Branch { .. }))
                .count();
            assert_eq!(branches, if kept { 4 } else { 2 });
        }
    }

    #[test]
    fn functions_use_system_v_registers() {
        let program = faun_machine::programs::abi::function(2, 1);
        let selected = select_plain(&program).unwrap();
        let function = selected
            .functions
            .iter()
            .find(|function| selected.blocks[function.entry].params.len() == 2)
            .unwrap();
        let entry = selected.blocks[function.entry];
        let specs = &selected.block_param_specs[entry.params.range()];
        assert_eq!(specs[0].constraint, Constraint::Fixed(Reg::Rdi));
        assert_eq!(specs[1].constraint, Constraint::Fixed(Reg::Rsi));
    }

    #[test]
    fn calls_use_system_v_argument_registers() {
        let inst = Inst {
            opcode: Opcode::Call,
            result: Some(VReg::at(2)),
            operands: Range::of(0, 2),
            immediate: Immediate::Function(Callee::new(FunctionId::at(0))),
            at: faun_machine::ir::Line::default(),
        };
        assert_eq!(
            inst.operand_spec(0).unwrap().constraint,
            Constraint::Fixed(Reg::Rax)
        );
        assert_eq!(
            inst.operand_spec(1).unwrap().constraint,
            Constraint::Fixed(Reg::Rdi)
        );
        assert_eq!(
            inst.operand_spec(2).unwrap().constraint,
            Constraint::Fixed(Reg::Rsi)
        );
    }

    /// The words passed on the stack by a function of so many floats and
    /// words, whichever come first.
    fn stacked(floats: usize, words: usize) -> usize {
        let program = faun_machine::programs::abi::floats(floats, words);
        let selected = select_plain(&program).unwrap();
        let stacked: Vec<_> = (selected.functions.iter())
            .map(|function| function.stack_params)
            .filter(|&stacked| stacked > 0)
            .collect();
        assert!(stacked.is_empty() || stacked.len() == 2 && stacked[0] == stacked[1]);
        stacked.first().copied().unwrap_or(0)
    }

    #[test]
    fn floats_leave_the_general_registers_to_words() {
        assert_eq!(stacked(8, 6), 0);
        assert_eq!(stacked(1, 7), 1);
        assert_eq!(stacked(9, 1), 1);
        assert_eq!(stacked(11, 9), 6);
    }

    /// Eight bytes that only whole-number instructions read are a word.
    #[test]
    fn words_travel_in_general_registers() {
        let program = faun_machine::programs::abi::function(9, 1);
        let selected = select_plain(&program).unwrap();
        let most = (selected.functions.iter()).map(|function| function.stack_params);
        assert_eq!(most.max(), Some(3));
    }

    /// The vDSO, which nothing says more of than its address, takes what the
    /// C convention does.
    #[test]
    fn calls_of_code_outside_the_program_pass_words() {
        let inst = Inst {
            opcode: Opcode::Target(Extra::Raw(Raw::Call)),
            result: None,
            operands: Range::of(0, 3),
            immediate: Immediate::None,
            at: faun_machine::ir::Line::default(),
        };
        let placed = [0, 1, 2].map(|at| {
            let spec = inst.operand_spec(at).unwrap();
            assert_eq!(spec.allowed, GPRS);
            spec.constraint
        });
        assert_eq!(
            placed,
            [Reg::Rax, Reg::Rdi, Reg::Rsi].map(Constraint::Fixed)
        );
    }

    #[test]
    fn calls_and_system_calls_declare_clobbers() {
        assert!(Opcode::Call.clobbers().contains(Reg::R11));
        let system_call = Opcode::Target(Extra::Raw(Raw::SystemCall(1)));
        assert_eq!(system_call.clobbers(), RegSet::of(&KERNEL_CLOBBERS));
        assert_eq!(system_call.scratch(), RegSet::of(&[Reg::Rax]));
        assert_eq!(system_call.result_constraint(), Constraint::Fixed(Reg::Rax));
        let import = Opcode::Target(Extra::Raw(Raw::Import { slot: 0 }));
        assert!(import.clobbers().contains(Reg::Xmm5));
        assert!(!import.clobbers().contains(Reg::Rsi));
    }

    #[test]
    fn division_declares_scratch() {
        assert!(Opcode::Divide.scratch().contains(Reg::Rdx));
        assert!(Opcode::Divide.clobbers().contains(Reg::Rdx));
    }

    #[test]
    fn multiply_needs_no_fixed_registers_or_scratch() {
        let inst = Inst {
            opcode: Opcode::Multiply,
            result: Some(VReg::at(2)),
            operands: Range::of(0, 2),
            immediate: Immediate::Bits(64),
            at: faun_machine::ir::Line::default(),
        };
        assert_eq!(inst.operand_spec(0).unwrap().constraint, Constraint::Any);
        assert_eq!(inst.operand_spec(1).unwrap().constraint, Constraint::Tied);
        assert_eq!(inst.operand_spec(2).unwrap().constraint, Constraint::Any);
        assert_eq!(inst.opcode.scratch(), RegSet::EMPTY);
        assert_eq!(inst.opcode.clobbers(), RegSet::EMPTY);
    }

    /// A function of four words returning `op` of a constant and each, the
    /// constant on the left, written once for all four where `shared`.
    fn with_constants(op: Binary, shared: bool) -> Program {
        let (mut program, main) = Program::new("main");
        let word = Class::Word;
        let mix = program.declare("mix", &[word, word, word, word], &[word]);
        program.define(mix, |b, params| {
            let one = b.constant(word, 1);
            let results: Vec<_> = params
                .iter()
                .map(|&param| {
                    let constant = if shared { one } else { b.constant(word, 1) };
                    b.binary(op, constant, param)
                })
                .collect();
            let total = results
                .into_iter()
                .reduce(|total, value| b.binary(Binary::Xor, total, value))
                .unwrap();
            b.ret(&[total]);
        });
        program.define(main, |b, _| {
            let zero = b.constant(Class::Word, 0);
            b.ret(&[zero]);
        });
        program
    }

    #[test]
    fn a_commutative_instruction_reads_its_constant_on_the_right() {
        for (op, opcode, constant_at) in [
            (Binary::Add, Opcode::Add, 1),
            (Binary::Mul, Opcode::Multiply, 1),
            (Binary::Sub, Opcode::Subtract, 0),
        ] {
            let selected = select_plain(&with_constants(op, false)).unwrap();
            let constants: Vec<_> = selected
                .instructions
                .iter()
                .filter(|inst| inst.opcode == Opcode::Constant)
                .filter_map(|inst| inst.result)
                .collect();
            let reading: Vec<_> = selected
                .instructions
                .iter()
                .filter(|inst| inst.opcode == opcode)
                .map(|inst| &selected.operands[inst.operands.range()])
                .collect();
            assert_eq!(reading.len(), 4);
            assert!(
                reading
                    .iter()
                    .all(|operands| constants.contains(&operands[constant_at]))
            );
        }
    }

    #[test]
    fn a_small_number_goes_through_the_stack_only_where_it_is_written_once() {
        for looped in [false, true] {
            let (mut program, main) = Program::new("main");
            let data = program.intern(&[7]);
            program.define(main, |b, _| {
                let address = b.address_of(data);
                let limit = b.load(Width::Byte, address, Offset::Bytes(0));
                let zero = b.constant(Class::Word, 0);
                let answer = b.loop_(&[zero], &[Class::Word], |b, state| {
                    let nine = b.constant(Class::Word, 9);
                    let rest = if looped {
                        b.binary(Binary::Mod, nine, limit)
                    } else {
                        limit
                    };
                    let next = b.binary(Binary::Add, state[0], rest);
                    let more = b.compare(Relation::Less, next, limit);
                    b.if_(more, &[], |b| b.continue_(&[next]), |b| b.break_(&[next]));
                })[0];
                let nine = b.constant(Class::Word, 9);
                let answer = b.binary(Binary::Mod, nine, answer);
                b.ret(&[answer]);
            });
            let allocated = select_and_allocate(&program).unwrap();
            let written = |wanted: &crate::machine::Inst| {
                let code = allocated.instructions();
                code.iter().filter(|&inst| inst == wanted).count()
            };
            assert_eq!(written(&crate::machine::Inst::PushImmediate(9)), 1);
            let moved = crate::machine::Inst::MoveImmediate32 {
                dst: Reg::Rax,
                value: 9,
            };
            assert_eq!(written(&moved), usize::from(looped));
        }
    }

    #[test]
    fn a_constant_read_once_is_an_immediate_however_many_share_its_number() {
        for shared in [false, true] {
            let allocated = select_and_allocate(&with_constants(Binary::Add, shared)).unwrap();
            let written = allocated
                .instructions()
                .iter()
                .filter(|inst| {
                    matches!(inst, crate::machine::Inst::MoveImmediate32 { value: 1, .. })
                })
                .count();
            // A constant read by four instructions is written once, to a
            // register they all read.
            assert_eq!(written, usize::from(shared));
        }
    }
}
