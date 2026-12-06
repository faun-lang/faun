//! Selected x86-64 SSA instructions and control-flow.
//!
//! This target-owned phase turns structured machine-IR regions into ordinary
//! target blocks and edges. Source value identity remains virtual-register
//! identity until register allocation lowers the CFG to
//! [`super::machine::Allocated`].

mod constants;
mod register_allocate;
mod rotates;
mod thread;

use super::machine::Reg;
use crate::{ARG_COUNT, WORD_BITS};
use barb::index::{Pool, Range};
use faun_core::ir::natural::Run;
use faun_core::ir::{
    Binary, Class, DataId, Exit, FunctionId, Offset, Op as SourceOp, Program, RegionId, Relation,
    Terminator as SourceTerminator, ValueId, Width,
};

use faun_regalloc::FunctionId as Owner;
use faun_regalloc::registers;
pub(crate) use faun_regalloc::registers::{BlockId, InstId, Role, Timing, VReg};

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

pub(crate) type Constraint = registers::Constraint<Reg>;
pub(crate) type OperandSpec = registers::OperandSpec<Reg>;

/// The IR compares values stored at different widths as numbers, and the
/// narrower one is zero above its width; at the narrower width, only the
/// low bits of the wider would be compared.
fn compared_bits(widths: &[u16], left: ValueId, right: ValueId) -> u16 {
    widths[left.index()].max(widths[right.index()])
}

/// A comparison of a narrow value with a constant word that fits it then
/// runs at the narrow width.
fn narrow_constants(source: &Program, widths: &mut [u16]) {
    for function in source.functions() {
        let Some(body) = function.body() else {
            continue;
        };
        for (op, results) in source.walk_within(body) {
            if let (SourceOp::Constant { value }, [result]) = (op, results) {
                let bits = u16::try_from(u64::BITS - value.leading_zeros())
                    .expect("a word's bits fit sixteen");
                widths[result.index()] = widths[result.index()].min(bits);
            }
        }
    }
}

/// A block parameter is stored no wider than its class, so a value passed to
/// it must be no wider either; there, a conversion that narrows a value that
/// already fits still stores it at the narrower width.
fn passed_to_blocks(source: &Program) -> Vec<bool> {
    let mut passed = vec![false; source.values_count()];
    let mut mark_passed = |values: &[ValueId]| {
        for value in values {
            passed[value.index()] = true;
        }
    };
    let mut regions = Vec::new();
    for function in source.functions() {
        let Some(body) = function.body() else {
            continue;
        };
        regions.push(body);
        for (op, _) in source.walk_within(body) {
            match *op {
                SourceOp::If {
                    then_region,
                    else_region,
                    ..
                } => regions.extend([then_region, else_region]),
                SourceOp::Loop { initial, body } => {
                    mark_passed(source.values(initial));
                    regions.push(body);
                }
                _ => {}
            }
        }
    }
    for region in regions {
        if let Some(terminator) = source.region(region).terminator
            && terminator.exit != Exit::Return
        {
            mark_passed(source.values(terminator.values));
        }
    }
    passed
}

fn vreg(value: ValueId) -> VReg {
    VReg::at(value.index())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Access {
    None,
    Read,
    Write,
    ReadWrite,
    Unknown,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct RegSet(u32);

impl RegSet {
    #[expect(
        clippy::as_conversions,
        reason = "register discriminants are bit indices"
    )]
    const fn of(regs: &[Reg]) -> Self {
        let mut bits = 0;
        let mut at = 0;
        while at < regs.len() {
            bits |= 1 << (regs[at] as u8);
            at += 1;
        }
        Self(bits)
    }

    #[expect(
        clippy::as_conversions,
        reason = "register discriminants are bit indices"
    )]
    pub(crate) const fn contains(self, reg: Reg) -> bool {
        self.0 & (1 << (reg as u8)) != 0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Effects {
    pub memory: Access,
    pub flags: Access,
    pub control: bool,
    pub clobbers: RegSet,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Expansion {
    Single,
    Optional,
    Sequence,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Requirements {
    pub expansion: Expansion,
    pub scratch: RegSet,
    pub effects: Effects,
}

impl Effects {
    const PURE: Self = Self {
        memory: Access::None,
        flags: Access::None,
        control: false,
        clobbers: RegSet(0),
    };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Opcode {
    Constant,
    DataAddress,
    Add,
    Subtract,
    /// Subtraction at its operands' width that returns zero where it borrows.
    Monus,
    Multiply,
    /// The high word of the product of two words.
    MultiplyHigh,
    Divide,
    Modulo,
    And,
    Or,
    Xor,
    ShiftUp,
    ShiftDown,
    RotateLeft,
    /// A count of the operand's bits at its width, by `bsf`, `bsr` or `popcnt`.
    CountBits,
    Equal,
    Below,
    Load,
    Store,
    Convert,
    Shift,
    Call,
    /// A target-known System V symbol resolved into its loader slot.
    CallImported,
    /// Read a stack argument from the caller's outgoing area.
    LoadIncoming,
    /// Write a stack result to the caller's outgoing area.
    StoreIncoming,
    /// Read a stack result after a call.
    LoadOutgoing,
    /// A call result past the first, in the register of [`RESULT_REGISTERS`]
    /// that its immediate names; it follows its call and the call's other
    /// register results, before anything else.
    CallResult,
    /// Write a stack argument before a call.
    StoreOutgoing,
    Write,
    /// Returns the number of bytes moved, or `-errno`.
    WriteFd,
    ReadFd,
    /// Opens a zero-terminated path relative to the working directory.
    ///
    /// Returns the descriptor, or `-errno`.
    OpenAt,
    /// Returns zero, or `-errno`.
    CloseFd,
    /// Returns the number of bytes the kernel generated, or `-errno`.
    Random,
    /// A system call whose number is its immediate, passed up to six words in
    /// the kernel's order.
    Syscall,
    /// `epoll_wait` on a poller, a timeout, an event buffer and its bytes.
    ///
    /// Returns the number of bytes the written events fill, or `-errno`.
    EpollWait,
    /// Sleeps until the monotonic clock reads a time in nanoseconds.
    ///
    /// Returns zero, or `-errno` if a signal woke it sooner.
    Sleep,
    /// Returns the time in nanoseconds of the clock its Linux number names.
    Clock,
    Exit,
    Grow,
    ArgumentCount,
    /// The address of the argument addresses, just past the count.
    ArgumentVector,
    ReadByte,
    /// The natural runtime's loop over runs of digits, which returns the carry.
    Digits,
    /// IEEE 754 arithmetic on scalar patterns allocated to XMM registers.
    Float,
    FloatNotAbove,
}

impl Opcode {
    pub(crate) const fn is_call_area_access(self) -> bool {
        matches!(
            self,
            Self::LoadOutgoing | Self::StoreOutgoing | Self::LoadIncoming | Self::StoreIncoming
        )
    }

    const fn is_in_place(self) -> bool {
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
                | Self::Monus
                | Self::Convert
                | Self::Shift
        )
    }

    const fn syscall_operand(self, at: usize) -> Option<Reg> {
        match (self, at) {
            (Self::Syscall, 3) | (Self::EpollWait, 1) => Some(Reg::R10),
            (Self::Syscall, 4) => Some(Reg::R8),
            (Self::Syscall, 5) => Some(Reg::R9),
            // The deadline is divided in place, and `div` reads it there.
            (Self::Sleep, 1) => Some(Reg::Rax),
            (Self::Write | Self::OpenAt, 0)
            | (Self::WriteFd | Self::ReadFd | Self::Random | Self::Syscall, 1)
            | (Self::EpollWait, 2) => Some(Reg::Rsi),
            (Self::Write, 1)
            | (Self::WriteFd | Self::ReadFd | Self::Syscall, 2)
            | (Self::EpollWait, 3) => Some(Reg::Rdx),
            (
                Self::WriteFd
                | Self::ReadFd
                | Self::CloseFd
                | Self::Random
                | Self::Clock
                | Self::Sleep
                | Self::Syscall
                | Self::EpollWait,
                0,
            ) => Some(Reg::Rdi),
            _ => None,
        }
    }

    const fn arithmetic_operand(self, use_at: usize) -> Option<Reg> {
        match (self, use_at) {
            (Self::Divide | Self::Modulo | Self::MultiplyHigh, 0) => Some(Reg::Rax),
            (
                Self::ShiftUp
                | Self::ShiftDown
                | Self::RotateLeft
                | Self::Divide
                | Self::Modulo
                | Self::MultiplyHigh,
                1,
            ) => Some(Reg::Rcx),
            _ => None,
        }
    }

    const fn result_constraint(self) -> Constraint {
        match self {
            Self::Divide
            | Self::Modulo
            | Self::Call
            | Self::CallImported
            | Self::Digits
            | Self::WriteFd
            | Self::ReadFd
            | Self::OpenAt
            | Self::CloseFd
            | Self::Random
            | Self::Syscall
            | Self::EpollWait
            | Self::Sleep
            | Self::Clock
            | Self::Grow => Constraint::Fixed(Reg::Rax),
            Self::ReadByte | Self::MultiplyHigh => Constraint::Fixed(Reg::Rdx),
            _ => Constraint::Any,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one centralized expansion, scratch, and effect declaration per selected opcode"
    )]
    pub(crate) const fn requirements(self) -> Requirements {
        let arithmetic = Effects {
            flags: Access::Write,
            ..Effects::PURE
        };
        let call = Effects {
            memory: Access::Unknown,
            flags: Access::Unknown,
            control: true,
            clobbers: RegSet::of(&[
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
            ]),
        };
        let effects = match self {
            // A small constant may use push/pop, so the contract exposes
            // possible stack traffic even when other recipes need one
            // instruction.
            Self::Constant => Effects {
                memory: Access::ReadWrite,
                ..Effects::PURE
            },
            Self::DataAddress
            | Self::Convert
            | Self::ArgumentCount
            // Comparison and setcc form one atomic pseudo, so their flags do
            // not escape it.
            | Self::Equal
            | Self::Below
            // SSE arithmetic leaves the flags as they were.
            | Self::FloatNotAbove
            | Self::CallResult
            | Self::Float => Effects::PURE,
            Self::Add
            | Self::Multiply
            | Self::Subtract
            | Self::Monus
            | Self::And
            | Self::Or
            | Self::Xor
            | Self::ShiftUp
            | Self::ShiftDown
                | Self::RotateLeft
            | Self::CountBits
            | Self::Shift => arithmetic,
            Self::ArgumentVector => Effects {
                clobbers: RegSet::of(&[Reg::Rcx]),
                ..arithmetic
            },
            Self::Divide | Self::Modulo => Effects {
                clobbers: RegSet::of(&[Reg::Rdx]),
                ..arithmetic
            },
            Self::MultiplyHigh => Effects {
                clobbers: RegSet::of(&[Reg::Rax]),
                ..arithmetic
            },
            Self::Digits => Effects {
                memory: Access::ReadWrite,
                clobbers: RegSet::of(&DIGIT_CLOBBERS),
                ..arithmetic
            },
            Self::Load | Self::LoadIncoming | Self::LoadOutgoing => Effects {
                memory: Access::Read,
                ..Effects::PURE
            },
            Self::Store | Self::StoreIncoming | Self::StoreOutgoing => Effects {
                memory: Access::Write,
                ..Effects::PURE
            },
            // A clock read may call the vDSO's `clock_gettime`, which follows
            // the C calling convention like any call.
            Self::Call | Self::CallImported | Self::Clock => call,
            Self::Write
            | Self::WriteFd
            | Self::ReadFd
            | Self::OpenAt
            | Self::CloseFd
            | Self::Random
            | Self::Syscall
            | Self::EpollWait
            | Self::Sleep
            | Self::Exit
            | Self::Grow
            | Self::ReadByte => {
                let scratch = match self {
                    // The target writes the event count of `EpollWait`.
                    Self::Random | Self::EpollWait => RegSet::of(&[Reg::Rdx]),
                    Self::Sleep => RegSet::of(&[Reg::Rdx, Reg::Rsi, Reg::R10]),
                    Self::Write => RegSet::of(&[Reg::Rax, Reg::Rdi]),
                    Self::OpenAt => RegSet::of(&[Reg::Rdi, Reg::Rdx, Reg::R10]),
                    Self::Exit => RegSet::of(&[Reg::Rax]),
                    Self::Grow => RegSet::of(&[Reg::Rdi, Reg::Rdx, Reg::R10, Reg::R8, Reg::R9]),
                    Self::ReadByte => RegSet::of(&[Reg::Rax, Reg::Rcx, Reg::Rdi, Reg::Rsi]),
                    _ => RegSet(0),
                };
                Effects {
                    memory: Access::Unknown,
                    flags: Access::Unknown,
                    control: true,
                    clobbers: RegSet(
                        scratch.0 | RegSet::of(&[Reg::Rax, Reg::Rcx, Reg::R11]).0,
                    ),
                }
            }
        };
        let expansion = match self {
            Self::Convert | Self::CallResult => Expansion::Optional,
            Self::Constant
            | Self::Divide
            | Self::Modulo
            | Self::Equal
            | Self::Below
            | Self::Write
            | Self::WriteFd
            | Self::ReadFd
            | Self::OpenAt
            | Self::CloseFd
            | Self::Random
            | Self::Syscall
            | Self::EpollWait
            | Self::Sleep
            | Self::Clock
            | Self::CallImported
            | Self::Exit
            | Self::Grow
            | Self::ReadByte
            | Self::ArgumentVector
            | Self::FloatNotAbove
            | Self::CountBits
            | Self::Digits
            | Self::Float => Expansion::Sequence,
            _ => Expansion::Single,
        };
        let scratch = match self {
            Self::Divide | Self::Modulo => RegSet::of(&[Reg::Rdx]),
            Self::Write => RegSet::of(&[Reg::Rax, Reg::Rdi]),
            Self::OpenAt => RegSet::of(&[Reg::Rdi, Reg::Rdx, Reg::R10]),
            Self::Exit => RegSet::of(&[Reg::Rax]),
            Self::Grow => RegSet::of(&[Reg::Rdi, Reg::Rdx, Reg::R10, Reg::R8, Reg::R9]),
            Self::ReadByte => RegSet::of(&[Reg::Rax, Reg::Rcx, Reg::Rdi, Reg::Rsi]),
            Self::ArgumentVector => RegSet::of(&[Reg::Rcx]),
            Self::Digits => RegSet::of(&[Reg::R8, Reg::R9, Reg::R10]),
            _ => RegSet(0),
        };
        Requirements {
            expansion,
            scratch,
            effects,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Immediate {
    None,
    Integer(u64),
    Data(DataId),
    Bits(u16),
    /// A load or store's second register operand past its value, if any, is
    /// an index shifted left by `scale`.
    Memory {
        width: Width,
        offset: Offset,
        scale: u8,
    },
    Shift {
        up: bool,
        by: u8,
        bits: u16,
    },
    Rotate {
        bits: u16,
        by: Option<u8>,
    },
    Function(FunctionId),
    Run(Run),
    Float(barb::float::Float),
    Count(barb::BitCount),
    /// A word slot in a call's area, where overflow arguments precede overflow
    /// results.
    Slot(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Inst {
    opcode: Opcode,
    result: Option<VReg>,
    operands: Range,
    immediate: Immediate,
}

const GPRS: faun_regalloc::RegSet = faun_regalloc::RegSet(0xFFFF);
const XMMS: faun_regalloc::RegSet = faun_regalloc::RegSet(0xFFFF_0000);
const SCALARS: faun_regalloc::RegSet = faun_regalloc::RegSet(0xFFFF_FFFF);

impl Inst {
    /// A sum computed across the whole register can be emitted as an address
    /// computation, which reads both operands where they are; every sum wider
    /// than 32 bits is one, whatever bound its class gives it.
    fn can_place_result_anywhere(self) -> bool {
        self.opcode == Opcode::Add && matches!(self.immediate, Immediate::Bits(bits) if bits > 32)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one operand contract for each selected instruction"
    )]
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
            Opcode::Float
                if use_at == 0
                    && matches!(self.immediate, Immediate::Float(float) if float.operation.arity() == 2) =>
            {
                Constraint::Tied(0)
            }
            op if op.is_in_place() && use_at == 0 && !self.can_place_result_anywhere() => {
                Constraint::Tied(0)
            }
            op if let Some(reg) = op.arithmetic_operand(use_at) => Constraint::Fixed(reg),
            Opcode::Call | Opcode::CallImported | Opcode::Digits => {
                abi_register(use_at).map(Constraint::Fixed)?
            }
            Opcode::Grow if use_at == 0 => Constraint::Fixed(Reg::Rsi),
            op if let Some(reg) = op.syscall_operand(use_at) => Constraint::Fixed(reg),
            Opcode::Exit if use_at == 0 => Constraint::Fixed(Reg::Rdi),
            _ => Constraint::Any,
        };
        Some(OperandSpec {
            role: Role::Use,
            timing: Timing::Early,
            constraint,
            allowed: self.allowed(Role::Use, use_at),
        })
    }

    fn allowed(self, role: Role, use_at: usize) -> faun_regalloc::RegSet {
        match self.opcode {
            Opcode::FloatNotAbove if role == Role::Use => XMMS,
            Opcode::Float => XMMS,
            // Every scalar already fits a word, so this conversion emits no
            // instruction and must not force an otherwise floating chain
            // through the integer bank.
            Opcode::Convert if self.immediate == Immediate::Bits(64) => SCALARS,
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
}

const fn abi_register(at: usize) -> Option<Reg> {
    match at {
        0 => Some(Reg::Rdi),
        1 => Some(Reg::Rsi),
        2 => Some(Reg::Rdx),
        3 => Some(Reg::Rcx),
        4 => Some(Reg::R8),
        5 => Some(Reg::R9),
        _ => None,
    }
}

type Terminator = registers::Terminator<Reg>;
type Block = registers::Block<Reg>;

/// Results after the first are returned in registers a call overwrites
/// anyway, so the caller reads them without a trip through memory; any
/// results past these are returned on the stack.
const RESULT_REGISTERS: [Reg; 6] = [Reg::Rax, Reg::Rdx, Reg::Rcx, Reg::Rsi, Reg::Rdi, Reg::R8];

/// The program's entry returns its exit status here.
const EXIT_REGISTER: [Reg; 1] = [Reg::Rdi];

fn return_operand_spec(terminator: Terminator, at: usize) -> Option<OperandSpec> {
    match terminator {
        Terminator::Return { values, registers } if at < values.len() => Some(OperandSpec {
            role: Role::Use,
            timing: Timing::Early,
            constraint: Constraint::Fixed(*registers.get(at)?),
            allowed: GPRS,
        }),
        _ => None,
    }
}

fn owner_of(id: FunctionId) -> Owner {
    Owner::at(id.index())
}

fn source_function(owner: Owner) -> FunctionId {
    FunctionId::at(owner.index())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Function {
    source: Owner,
    entry: BlockId,
    stack_params: usize,
    stack_results: usize,
    /// Whether a program reaches it only on a rarely taken path.
    cold: bool,
}

#[derive(Clone, Debug)]
struct Definition {
    owner: Owner,
    block: BlockId,
    position: Option<usize>,
    description: String,
}

#[derive(Debug)]
struct ReversePostorder {
    blocks: Vec<BlockId>,
    roots: Vec<BlockId>,
}

#[derive(Debug)]
struct Dominators {
    immediate: Vec<Option<BlockId>>,
}

impl Dominators {
    fn contains(&self, dominator: BlockId, block: BlockId) -> bool {
        let mut cursor = block;
        loop {
            if cursor == dominator {
                return true;
            }
            let Some(parent) = self.immediate[cursor.index()] else {
                return false;
            };
            if parent == cursor {
                return false;
            }
            cursor = parent;
        }
    }
}

#[derive(Debug)]
pub(crate) struct Selected {
    widths: Vec<u16>,
    operands: Vec<VReg>,
    instructions: Pool<InstId, Inst>,
    order: Vec<InstId>,
    block_params: Vec<VReg>,
    block_param_specs: Vec<OperandSpec>,
    blocks: Pool<BlockId, Block>,
    functions: Vec<Function>,
}

impl Selected {
    /// Whether each block calls a function whose `cold` flag is set.
    pub(crate) fn rare_blocks(&self) -> Vec<bool> {
        let cold: Vec<Owner> = self
            .functions
            .iter()
            .filter(|function| function.cold)
            .map(|function| function.source)
            .collect();
        self.blocks
            .iter()
            .map(|block| {
                self.order[block.instructions.range()].iter().any(|&id| {
                    let inst = self.instructions[id];
                    matches!(
                        (inst.opcode, inst.immediate),
                        (Opcode::Call, Immediate::Function(callee)) if cold.contains(&owner_of(callee))
                    )
                })
            })
            .collect()
    }

    #[expect(
        clippy::too_many_lines,
        reason = "the phase boundary verifies all flat pools in one pass"
    )]
    fn verify(&self) -> Result<(), String> {
        if self.widths.iter().any(|&width| width > WORD_BITS) {
            return Err("x86 selected value is wider than 64 bits".to_owned());
        }
        let mut definitions = vec![None; self.widths.len()];
        let mut instruction_owners = vec![0_u8; self.instructions.len()];
        for function in &self.functions {
            let entry = self
                .blocks
                .get(function.entry)
                .ok_or_else(|| format!("x86 function {:?} has no entry block", function.source))?;
            if entry.owner != function.source {
                return Err(format!(
                    "x86 function {:?} has a foreign entry block",
                    function.source
                ));
            }
            for (at, spec) in self.block_param_specs[entry.params.range()]
                .iter()
                .enumerate()
            {
                if spec.constraint
                    != Constraint::Fixed(
                        abi_register(at).ok_or_else(|| {
                            "x86 entry block has more than six parameters".to_owned()
                        })?,
                    )
                {
                    return Err(format!(
                        "x86 function {:?} parameter {at} lacks its ABI register",
                        function.source
                    ));
                }
            }
        }
        for (at, block) in self.blocks.iter().enumerate() {
            let block_id = BlockId::at(at);
            if !self
                .functions
                .iter()
                .any(|function| function.source == block.owner)
            {
                return Err(format!("x86 block b{at} has no owning function"));
            }
            Self::verify_range(block.params, self.block_params.len(), "block parameters")?;
            Self::verify_range(
                block.params,
                self.block_param_specs.len(),
                "block parameter constraints",
            )?;
            for spec in &self.block_param_specs[block.params.range()] {
                if spec.role != Role::Def || spec.timing != Timing::Late {
                    return Err(format!(
                        "x86 block b{at} has an invalid parameter constraint"
                    ));
                }
            }
            Self::verify_range(block.instructions, self.order.len(), "block instructions")?;
            for &param in &self.block_params[block.params.range()] {
                define(
                    &mut definitions,
                    param,
                    Definition {
                        owner: block.owner,
                        block: block_id,
                        position: None,
                        description: format!("block b{at}"),
                    },
                )?;
            }
            for (position, &instruction) in
                self.order[block.instructions.range()].iter().enumerate()
            {
                let Some(owners) = instruction_owners.get_mut(instruction.index()) else {
                    return Err(format!("x86 block b{at} refers to an unknown instruction"));
                };
                *owners = owners
                    .checked_add(1)
                    .ok_or_else(|| "x86 instruction has too many owners".to_owned())?;
                let inst = self.instructions[instruction];
                self.verify_inst(
                    inst,
                    &mut definitions,
                    instruction,
                    block.owner,
                    block_id,
                    position,
                )?;
            }
            self.verify_terminator(block.owner, block.terminator)?;
        }
        for (at, inst) in self.instructions.iter().enumerate() {
            if instruction_owners[at] != 1 {
                return Err(format!(
                    "x86 instruction i{at} belongs to {} blocks",
                    instruction_owners[at]
                ));
            }
            self.verify_inst_shape(*inst, InstId::at(at))?;
        }
        self.verify_stack_calls()?;
        let dominators = self.dominators()?;
        for (id, block) in self.blocks.iter_enumerated() {
            self.verify_uses(block.owner, block.terminator, &definitions, id, &dominators)?;
        }
        Ok(())
    }

    /// Slot bounds alone would admit missing, overlapping or unwritten values.
    #[expect(
        clippy::too_many_lines,
        reason = "one walk verifies both sides of each stack call"
    )]
    fn verify_stack_calls(&self) -> Result<(), String> {
        for (id, block) in self.blocks.iter_enumerated() {
            let owner = self
                .functions
                .iter()
                .find(|f| f.source == block.owner)
                .expect("a verified block owner");
            let (mut arguments, mut returns) = (0usize, 0usize);
            let mut results = 0..0;
            let incoming = if id == owner.entry {
                owner.stack_params
            } else {
                0
            };
            let instructions = &self.order[block.instructions.range()];
            if instructions.len() < incoming {
                return Err("x86 stack parameters are missing".to_owned());
            }
            let mut after_call = false;
            for (at, &instruction) in instructions.iter().enumerate() {
                let inst = self.instructions[instruction];
                if inst.opcode == Opcode::CallResult {
                    if !after_call {
                        return Err("x86 register call result does not follow its call".to_owned());
                    }
                    continue;
                }
                after_call = inst.opcode == Opcode::Call;
                if at < incoming {
                    if inst.opcode != Opcode::LoadIncoming || inst.immediate != stack_slot(at)? {
                        return Err("x86 stack parameter has the wrong slot".to_owned());
                    }
                    continue;
                }
                if let Some(slot) = results.next() {
                    if inst.opcode != Opcode::LoadOutgoing || inst.immediate != stack_slot(slot)? {
                        return Err("x86 stack call result has the wrong slot".to_owned());
                    }
                    continue;
                }
                if arguments > 0 && !matches!(inst.opcode, Opcode::StoreOutgoing | Opcode::Call) {
                    return Err("x86 stack arguments are not followed by their call".to_owned());
                }
                if returns > 0 && inst.opcode != Opcode::StoreIncoming {
                    return Err("x86 stack results are not followed by their return".to_owned());
                }
                match (inst.opcode, inst.immediate) {
                    (Opcode::StoreOutgoing, slot) if slot == stack_slot(arguments)? => {
                        arguments += 1;
                    }
                    (Opcode::StoreIncoming, slot)
                        if slot == stack_slot(owner.stack_params + returns)? =>
                    {
                        returns += 1;
                    }
                    (Opcode::Call, Immediate::Function(function)) => {
                        let callee = self
                            .functions
                            .iter()
                            .find(|f| f.source == owner_of(function))
                            .ok_or("x86 stack call has no callee")?;
                        if owner_of(function) == self.functions[0].source {
                            return Err("x86 cannot call the logical entry".to_owned());
                        }
                        if arguments != callee.stack_params {
                            return Err(
                                "x86 stack call has the wrong number of arguments".to_owned()
                            );
                        }
                        results = arguments..arguments + callee.stack_results;
                        arguments = 0;
                    }
                    (
                        Opcode::LoadIncoming
                        | Opcode::LoadOutgoing
                        | Opcode::StoreIncoming
                        | Opcode::StoreOutgoing,
                        _,
                    ) => {
                        return Err("x86 stack access is outside its call sequence".to_owned());
                    }
                    _ => {}
                }
            }
            let expected = if matches!(block.terminator, Terminator::Return { .. }) {
                owner.stack_results
            } else {
                0
            };
            if arguments != 0 || !results.is_empty() || returns != expected {
                return Err("x86 stack call or return is incomplete".to_owned());
            }
        }
        Ok(())
    }

    fn verify_range(range: Range, len: usize, what: &str) -> Result<(), String> {
        if range.range().end > len {
            return Err(format!("x86 {what} range is outside its pool"));
        }
        Ok(())
    }

    fn verify_inst(
        &self,
        inst: Inst,
        definitions: &mut [Option<Definition>],
        id: InstId,
        owner: Owner,
        block: BlockId,
        position: usize,
    ) -> Result<(), String> {
        Self::verify_range(inst.operands, self.operands.len(), "operand")?;
        if let Some(result) = inst.result {
            define(
                definitions,
                result,
                Definition {
                    owner,
                    block,
                    position: Some(position),
                    description: format!("instruction i{}", id.index()),
                },
            )?;
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "selected instruction shape, constraints, and effects are verified together"
    )]
    fn verify_inst_shape(&self, inst: Inst, id: InstId) -> Result<(), String> {
        let uses = self.operands[inst.operands.range()].len();
        let expected = match inst.opcode {
            Opcode::Constant
            | Opcode::DataAddress
            | Opcode::ArgumentCount
            | Opcode::ArgumentVector
            | Opcode::ReadByte
            | Opcode::LoadIncoming
            | Opcode::LoadOutgoing
            | Opcode::CallResult => 0,
            // A load's address is one value or the sum of two.
            Opcode::Load => uses.clamp(1, 2),
            // A store's address is the same, and a store also uses its value.
            Opcode::Store => uses.clamp(2, 3),
            Opcode::Convert
            | Opcode::CountBits
            | Opcode::Shift
            | Opcode::Exit
            | Opcode::Grow
            | Opcode::CloseFd
            | Opcode::Clock
            | Opcode::StoreIncoming
            | Opcode::StoreOutgoing => 1,
            Opcode::RotateLeft => match inst.immediate {
                Immediate::Rotate { by, .. } => 1 + usize::from(by.is_none()),
                _ => usize::MAX,
            },
            Opcode::Float => match inst.immediate {
                Immediate::Float(float) => float.operation.arity(),
                _ => usize::MAX,
            },
            Opcode::Add
            | Opcode::Subtract
            | Opcode::And
            | Opcode::Or
            | Opcode::Xor
            | Opcode::ShiftUp
            | Opcode::ShiftDown
            | Opcode::Monus
            | Opcode::Multiply
            | Opcode::MultiplyHigh
            | Opcode::Divide
            | Opcode::Modulo
            | Opcode::Equal
            | Opcode::Below
            | Opcode::FloatNotAbove
            | Opcode::Random
            | Opcode::Sleep
            | Opcode::Write
            | Opcode::CallImported => 2,
            Opcode::WriteFd | Opcode::ReadFd => 3,
            Opcode::Syscall => uses.min(6),
            Opcode::OpenAt | Opcode::Digits | Opcode::EpollWait => 4,
            Opcode::Call => uses,
        };
        if uses != expected {
            return Err(format!(
                "x86 instruction i{} has {uses} uses, expected {expected}",
                id.index()
            ));
        }
        let result_is_valid = match inst.opcode {
            Opcode::Store
            | Opcode::Write
            | Opcode::Exit
            | Opcode::StoreIncoming
            | Opcode::StoreOutgoing => inst.result.is_none(),
            Opcode::Call => true,
            _ => inst.result.is_some(),
        };
        if !result_is_valid {
            return Err(format!(
                "x86 instruction i{} has the wrong result arity",
                id.index()
            ));
        }
        verify_immediate(inst, id)?;
        self.verify_inst_widths(inst, id)?;
        verify_effects(inst.opcode, id)?;
        let operands = uses + usize::from(inst.result.is_some());
        for at in 0..operands {
            let spec = inst.operand_spec(at).ok_or_else(|| {
                format!(
                    "x86 instruction i{} has no constraint for operand {at}",
                    id.index()
                )
            })?;
            if let Constraint::Tied(other) = spec.constraint
                && usize::from(other) >= operands
            {
                return Err(format!(
                    "x86 instruction i{} has an invalid tie",
                    id.index()
                ));
            }
        }
        Ok(())
    }

    fn verify_inst_widths(&self, inst: Inst, id: InstId) -> Result<(), String> {
        let declared = match inst.immediate {
            Immediate::Bits(bits) | Immediate::Shift { bits, .. } => Some(bits),
            _ => None,
        };
        if matches!(inst.immediate, Immediate::Shift { bits: 0, .. })
            || declared.is_some_and(|bits| bits > WORD_BITS)
        {
            return Err(format!(
                "x86 instruction i{} has an unsupported width",
                id.index()
            ));
        }
        let represented = match inst.opcode {
            // A monus works at its operands' width, because the borrow is
            // there.
            Opcode::Equal | Opcode::Below | Opcode::Monus => {
                let mut widest = None;
                for &value in &self.operands[inst.operands.range()] {
                    let width = self.width(value)?;
                    widest = Some(widest.map_or(width, |w: u16| w.max(width)));
                }
                widest
            }
            op if op.is_in_place()
                || matches!(op, Opcode::Multiply | Opcode::Divide | Opcode::Modulo) =>
            {
                inst.result.map(|value| self.width(value)).transpose()?
            }
            _ => None,
        };
        if let (Some(declared), Some(represented)) = (declared, represented)
            && declared != represented
        {
            return Err(format!(
                "x86 instruction i{} declares {declared} bits for a {represented}-bit value",
                id.index()
            ));
        }
        Ok(())
    }

    fn verify_terminator(&self, owner: Owner, terminator: Terminator) -> Result<(), String> {
        match terminator {
            Terminator::Jump { target, args } => self.verify_edge(owner, target, args),
            Terminator::Branch {
                then_target,
                then_args,
                else_target,
                else_args,
                ..
            } => {
                self.verify_edge(owner, then_target, then_args)?;
                self.verify_edge(owner, else_target, else_args)
            }
            Terminator::Return { values, registers } => {
                Self::verify_range(values, self.operands.len(), "return")?;
                if values.len() > registers.len() {
                    return Err("x86 return has more values than registers".to_owned());
                }
                if registers != EXIT_REGISTER && registers != RESULT_REGISTERS {
                    return Err("x86 return answers in registers of its own".to_owned());
                }
                for at in 0..values.len() {
                    return_operand_spec(terminator, at)
                        .ok_or_else(|| format!("x86 return value {at} has no ABI constraint"))?;
                }
                Ok(())
            }
            Terminator::Halt => Ok(()),
        }
    }

    fn verify_edge(&self, owner: Owner, target: BlockId, args: Range) -> Result<(), String> {
        Self::verify_range(args, self.operands.len(), "edge argument")?;
        let target = self
            .blocks
            .get(target)
            .ok_or_else(|| "x86 edge refers to an unknown block".to_owned())?;
        if target.owner != owner {
            return Err("x86 edge crosses a function boundary".to_owned());
        }
        if args.len() != target.params.len() {
            return Err(format!(
                "x86 edge supplies {} values to {} parameters",
                args.len(),
                target.params.len()
            ));
        }
        for (&argument, &parameter) in self.operands[args.range()]
            .iter()
            .zip(&self.block_params[target.params.range()])
        {
            if self.width(argument)? > self.width(parameter)? {
                return Err("x86 edge argument does not fit its parameter".to_owned());
            }
        }
        Ok(())
    }

    fn dominators(&self) -> Result<Dominators, String> {
        let predecessors = self.predecessors();
        let mut immediate = vec![None; self.blocks.len()];
        for function in &self.functions {
            let ReversePostorder { blocks: rpo, roots } = self.reverse_postorder(*function);
            let mut order = vec![None; self.blocks.len()];
            for (at, &block) in rpo.iter().enumerate() {
                order[block.index()] = Some(at);
            }
            for &root in &roots {
                immediate[root.index()] = Some(root);
            }
            loop {
                let mut changed = false;
                for &block in &rpo {
                    if roots.contains(&block) {
                        continue;
                    }
                    let mut incoming = predecessors[block.index()]
                        .iter()
                        .copied()
                        .filter(|predecessor| immediate[predecessor.index()].is_some());
                    let first = incoming.next().ok_or_else(|| {
                        format!("x86 block b{} has no reachable predecessor", block.index())
                    })?;
                    let dominator = incoming.fold(first, |common, predecessor| {
                        intersect_dominators(common, predecessor, &immediate, &order)
                    });
                    if immediate[block.index()] != Some(dominator) {
                        immediate[block.index()] = Some(dominator);
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        Ok(Dominators { immediate })
    }

    fn predecessors(&self) -> Vec<Vec<BlockId>> {
        let mut predecessors = vec![Vec::new(); self.blocks.len()];
        for (id, block) in self.blocks.iter_enumerated() {
            for target in successors(block.terminator).into_iter().flatten() {
                predecessors[target.index()].push(id);
            }
        }
        predecessors
    }

    fn reverse_postorder(&self, function: Function) -> ReversePostorder {
        let mut seen = vec![false; self.blocks.len()];
        let mut roots = Vec::new();
        let mut rpo = Vec::new();
        let candidates = std::iter::once(function.entry).chain(
            self.blocks
                .iter_enumerated()
                .filter(|(_, block)| block.owner == function.source)
                .map(|(id, _)| id),
        );
        for root in candidates {
            if seen[root.index()] {
                continue;
            }
            roots.push(root);
            let mut stack = vec![(root, false)];
            let mut postorder = Vec::new();
            while let Some((block, expanded)) = stack.pop() {
                if expanded {
                    postorder.push(block);
                    continue;
                }
                if seen[block.index()] {
                    continue;
                }
                seen[block.index()] = true;
                stack.push((block, true));
                for successor in successors(self.blocks[block].terminator)
                    .into_iter()
                    .flatten()
                {
                    if !seen[successor.index()] {
                        stack.push((successor, false));
                    }
                }
            }
            postorder.reverse();
            rpo.extend(postorder);
        }
        ReversePostorder { blocks: rpo, roots }
    }

    fn width(&self, value: VReg) -> Result<u16, String> {
        self.widths
            .get(value.index())
            .copied()
            .ok_or_else(|| format!("x86 refers to unknown v{}", value.index()))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "all instruction and terminator use forms are checked in one walk"
    )]
    fn verify_uses(
        &self,
        owner: Owner,
        terminator: Terminator,
        definitions: &[Option<Definition>],
        block: BlockId,
        dominators: &Dominators,
    ) -> Result<(), String> {
        let check = |value: VReg, position: usize| {
            let definition = definitions
                .get(value.index())
                .and_then(Option::as_ref)
                .ok_or_else(|| {
                    format!(
                        "x86 block b{} uses undefined v{}",
                        block.index(),
                        value.index()
                    )
                })?;
            if definition.owner != owner {
                return Err(format!(
                    "x86 block b{} uses v{} from another function",
                    block.index(),
                    value.index()
                ));
            }
            let dominates = if definition.block == block {
                definition.position.is_none_or(|defined| defined < position)
            } else {
                dominators.contains(definition.block, block)
            };
            if !dominates {
                return Err(format!(
                    "x86 {} does not dominate the use of v{} in b{}",
                    definition.description,
                    value.index(),
                    block.index()
                ));
            }
            Ok(())
        };
        for (position, inst) in self.blocks[block].instructions.range().enumerate() {
            let id = self.order[inst];
            for &value in &self.operands[self.instructions[id].operands.range()] {
                check(value, position)?;
            }
        }
        let after_instructions = self.blocks[block].instructions.len();
        match terminator {
            Terminator::Jump { args, .. } => {
                for &value in &self.operands[args.range()] {
                    check(value, after_instructions)?;
                }
            }
            Terminator::Branch {
                condition,
                then_args,
                else_args,
                ..
            } => {
                check(condition, after_instructions)?;
                for &value in self.operands[then_args.range()]
                    .iter()
                    .chain(&self.operands[else_args.range()])
                {
                    check(value, after_instructions)?;
                }
            }
            Terminator::Return { values, .. } => {
                for &value in &self.operands[values.range()] {
                    check(value, after_instructions)?;
                }
            }
            Terminator::Halt => {}
        }
        Ok(())
    }
}

fn intersect_dominators(
    mut left: BlockId,
    mut right: BlockId,
    immediate: &[Option<BlockId>],
    order: &[Option<usize>],
) -> BlockId {
    while left != right {
        while order[left.index()] > order[right.index()] {
            left = immediate[left.index()].expect("a processed dominator");
        }
        while order[right.index()] > order[left.index()] {
            right = immediate[right.index()].expect("a processed dominator");
        }
    }
    left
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

fn define(
    definitions: &mut [Option<Definition>],
    value: VReg,
    definition: Definition,
) -> Result<(), String> {
    let Some(slot) = definitions.get_mut(value.index()) else {
        return Err(format!("x86 defines unknown v{}", value.index()));
    };
    if let Some(first) = slot {
        return Err(format!(
            "x86 v{} is defined by {} and {}",
            value.index(),
            first.description,
            definition.description
        ));
    }
    *slot = Some(definition);
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "one exhaustive arm per opcode, so a new one cannot go unchecked"
)]
fn verify_effects(opcode: Opcode, id: InstId) -> Result<(), String> {
    let requirements = opcode.requirements();
    let effects = requirements.effects;
    let scratch_is_clobbered = requirements.scratch.0 & !effects.clobbers.0 == 0;
    let valid = scratch_is_clobbered
        && match opcode {
            Opcode::Constant => {
                requirements.expansion == Expansion::Sequence && effects.memory == Access::ReadWrite
            }
            Opcode::Load | Opcode::LoadIncoming | Opcode::LoadOutgoing => {
                effects.memory == Access::Read
            }
            Opcode::Store | Opcode::StoreIncoming | Opcode::StoreOutgoing => {
                effects.memory == Access::Write
            }
            Opcode::Call
            | Opcode::CallImported
            | Opcode::Write
            | Opcode::WriteFd
            | Opcode::ReadFd
            | Opcode::OpenAt
            | Opcode::CloseFd
            | Opcode::Random
            | Opcode::Syscall
            | Opcode::EpollWait
            | Opcode::Sleep
            | Opcode::Clock
            | Opcode::Exit
            | Opcode::Grow
            | Opcode::ReadByte => {
                effects.control
                    && effects.memory == Access::Unknown
                    && effects.clobbers.contains(Reg::Rax)
                    && effects.clobbers.contains(Reg::R11)
            }
            Opcode::Add
            | Opcode::Subtract
            | Opcode::And
            | Opcode::Or
            | Opcode::Xor
            | Opcode::ShiftUp
            | Opcode::ShiftDown
            | Opcode::Monus
            | Opcode::Multiply
            | Opcode::MultiplyHigh
            | Opcode::Divide
            | Opcode::Modulo
            | Opcode::Shift
            | Opcode::RotateLeft
            | Opcode::CountBits
            | Opcode::ArgumentVector => effects.flags == Access::Write,
            Opcode::Digits => {
                effects.flags == Access::Write
                    && effects.memory == Access::ReadWrite
                    && effects.clobbers.contains(Reg::Rax)
            }
            Opcode::DataAddress
            | Opcode::Equal
            | Opcode::Below
            | Opcode::Convert
            | Opcode::ArgumentCount
            | Opcode::FloatNotAbove
            | Opcode::CallResult
            | Opcode::Float => effects == Effects::PURE,
        };
    if valid {
        Ok(())
    } else {
        Err(format!(
            "x86 instruction i{} has an inconsistent effect declaration",
            id.index()
        ))
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "one accepted immediate per opcode, in the order they are declared"
)]
fn verify_immediate(inst: Inst, id: InstId) -> Result<(), String> {
    let valid = matches!(
        (inst.opcode, inst.immediate),
        (Opcode::Constant | Opcode::Syscall, Immediate::Integer(_))
            | (
                Opcode::DataAddress | Opcode::CallImported,
                Immediate::Data(_)
            )
            | (
                Opcode::Add
                    | Opcode::Subtract
                    | Opcode::And
                    | Opcode::Or
                    | Opcode::Xor
                    | Opcode::ShiftUp
                    | Opcode::ShiftDown
                    | Opcode::Monus
                    | Opcode::Multiply
                    | Opcode::MultiplyHigh
                    | Opcode::Divide
                    | Opcode::Modulo
                    | Opcode::Equal
                    | Opcode::Below
                    | Opcode::Convert,
                Immediate::Bits(_)
            )
            | (Opcode::Load | Opcode::Store, Immediate::Memory { .. })
            | (
                Opcode::RotateLeft,
                Immediate::Rotate {
                    bits: 8 | 16 | 32 | 64,
                    ..
                }
            )
            | (Opcode::Shift, Immediate::Shift { .. })
            | (Opcode::Call, Immediate::Function(_))
            | (Opcode::CallResult, Immediate::Integer(1..=5))
            | (Opcode::Digits, Immediate::Run(_))
            | (Opcode::FloatNotAbove, Immediate::Bits(32 | 64))
            | (Opcode::Float, Immediate::Float(_))
            | (
                Opcode::CountBits,
                Immediate::Count(barb::BitCount {
                    bits: 8 | 16 | 32 | 64,
                    ..
                })
            )
            | (
                Opcode::LoadIncoming
                    | Opcode::LoadOutgoing
                    | Opcode::StoreIncoming
                    | Opcode::StoreOutgoing,
                Immediate::Slot(_)
            )
            | (
                Opcode::Write
                    | Opcode::WriteFd
                    | Opcode::ReadFd
                    | Opcode::OpenAt
                    | Opcode::CloseFd
                    | Opcode::Random
                    | Opcode::EpollWait
                    | Opcode::Sleep
                    | Opcode::Clock
                    | Opcode::Exit
                    | Opcode::Grow
                    | Opcode::ArgumentCount
                    | Opcode::ArgumentVector
                    | Opcode::ReadByte
                    // A conversion that truncates nothing.
                    | Opcode::Convert,
                Immediate::None
            )
    );
    if valid {
        Ok(())
    } else {
        Err(format!(
            "x86 instruction i{} has an immediate for another opcode",
            id.index()
        ))
    }
}

#[derive(Debug)]
struct BlockDraft {
    owner: Owner,
    params: Vec<VReg>,
    param_specs: Vec<OperandSpec>,
    instructions: Vec<InstId>,
    terminator: Option<Terminator>,
}

#[derive(Clone, Copy)]
struct Flow {
    join: Option<BlockId>,
    repeat: Option<BlockId>,
    exit: Option<BlockId>,
}

/// Loads and stores add these address sums themselves, so none is computed.
///
/// x86 addressing scales the index by 1, 2, 4 or 8 before it adds it.
struct Indexed {
    addresses: rustc_hash::FxHashMap<ValueId, ScaledSum>,
    absorbed: rustc_hash::FxHashSet<ValueId>,
}

/// An address that is `base` plus `index` shifted up by `scale`.
#[derive(Clone, Copy, Debug)]
struct ScaledSum {
    base: ValueId,
    index: ValueId,
    scale: u8,
}

#[derive(Clone, Copy, Debug)]
struct AddressParts {
    base: ValueId,
    index: Option<ValueId>,
    scale: u8,
}

#[derive(Clone, Copy, Debug)]
struct SummedAddress {
    address: ValueId,
    sum: ValueId,
    left: ValueId,
    right: ValueId,
}

#[derive(Default)]
struct Reads {
    sums: rustc_hash::FxHashMap<ValueId, (ValueId, ValueId)>,
    converted: rustc_hash::FxHashMap<ValueId, ValueId>,
    /// Contains only shifts small enough for an address to scale by.
    shifted: rustc_hash::FxHashMap<ValueId, (ValueId, u8)>,
    addresses: Vec<ValueId>,
}

impl Indexed {
    fn of(source: &Program) -> Self {
        let uses = source.use_counts();
        let read = Self::read(source);
        let mut found = Self {
            addresses: rustc_hash::FxHashMap::default(),
            absorbed: rustc_hash::FxHashSet::default(),
        };
        let sums = found.sums(source, &read, &uses);
        // A shift is folded only if every sum that reads it scales it in an
        // address. Otherwise it is computed anyway, and the address adds it
        // unscaled.
        let scaled = Self::scaled(&read, &sums);
        let folded = |value: ValueId| scaled.get(&value) == Some(&uses[value.index()]);
        for SummedAddress {
            address,
            sum,
            left,
            right,
        } in sums
        {
            let (base, shift) = match (folded(left), folded(right)) {
                (_, true) => (left, right),
                (true, false) => (right, left),
                (false, false) => {
                    found.addresses.insert(
                        address,
                        ScaledSum {
                            base: left,
                            index: right,
                            scale: 0,
                        },
                    );
                    found.absorbed.extend([sum, address]);
                    continue;
                }
            };
            let (index, scale) = read.shifted[&shift];
            found
                .addresses
                .insert(address, ScaledSum { base, index, scale });
            found.absorbed.extend([sum, address, shift]);
        }
        found
    }

    fn scaled(read: &Reads, sums: &[SummedAddress]) -> rustc_hash::FxHashMap<ValueId, usize> {
        let shift = |left: ValueId, right: ValueId| {
            [right, left]
                .into_iter()
                .find(|value| read.shifted.contains_key(value))
        };
        let mut scaled = rustc_hash::FxHashMap::<ValueId, usize>::default();
        for summed in sums {
            if let Some(value) = shift(summed.left, summed.right) {
                *scaled.entry(value).or_default() += 1;
            }
        }
        scaled
    }

    fn sums(&mut self, source: &Program, read: &Reads, uses: &[usize]) -> Vec<SummedAddress> {
        let once = |value: ValueId| uses[value.index()] == 1;
        // Each load or store computes a shared address itself, as long as
        // nothing else reads it.
        let mut times = rustc_hash::FxHashMap::<ValueId, usize>::default();
        for &address in &read.addresses {
            *times.entry(address).or_default() += 1;
        }
        let mut sums = Vec::new();
        for (address, times) in times {
            if uses[address.index()] != times {
                continue;
            }
            let Some(&sum) = read.converted.get(&address) else {
                continue;
            };
            let Some(&(left, right)) = read.sums.get(&sum).filter(|_| once(sum)) else {
                continue;
            };
            let mut unconvert = |value: ValueId| match read.converted.get(&value) {
                Some(&inner) if Self::is_free_conversion(source, value, inner) => {
                    if once(value) {
                        self.absorbed.insert(value);
                    }
                    inner
                }
                _ => value,
            };
            sums.push(SummedAddress {
                address,
                sum,
                left: unconvert(left),
                right: unconvert(right),
            });
        }
        sums
    }

    fn address(&self, address: ValueId) -> AddressParts {
        match self.addresses.get(&address) {
            Some(&ScaledSum { base, index, scale }) => AddressParts {
                base,
                index: Some(index),
                scale,
            },
            None => AddressParts {
                base: address,
                index: None,
                scale: 0,
            },
        }
    }

    /// When the word is added to, the address can be read in its place. A
    /// conversion of its own would need its own register, copied from the
    /// address's register wherever the address stays live.
    fn is_free_conversion(source: &Program, value: ValueId, inner: ValueId) -> bool {
        source.class(value) == Class::Word && source.class(inner) == Class::Address
    }

    fn read(source: &Program) -> Reads {
        let mut read = Reads::default();
        for function in source.functions() {
            let Some(body) = function.body() else {
                continue;
            };
            for (op, results) in source.walk_within(body) {
                match (op, results) {
                    (
                        &SourceOp::Binary {
                            op: Binary::Add,
                            left,
                            right,
                        },
                        &[sum],
                    ) => {
                        read.sums.insert(sum, (left, right));
                    }
                    (&SourceOp::Convert { value }, &[result]) => {
                        read.converted.insert(result, value);
                    }
                    (
                        &SourceOp::Shift {
                            direction: faun_core::ir::Direction::Up,
                            value,
                            by: by @ 0..=3,
                        },
                        &[result],
                    ) => {
                        read.shifted
                            .insert(result, (value, u8::try_from(by).unwrap_or(0)));
                    }
                    (&(SourceOp::Load { address, .. } | SourceOp::Store { address, .. }), _) => {
                        read.addresses.push(address);
                    }
                    _ => {}
                }
            }
        }
        read
    }
}

struct Selector<'a> {
    source: &'a Program,
    nogfx: Option<DataId>,
    indexed: Indexed,
    widths: Vec<u16>,
    rotates: rotates::Plan,
    /// An entry is true where an enclosing comparison has already bounded
    /// the conversion.
    whole: Vec<bool>,
    forwarded: Vec<Option<ValueId>>,
    passed_to_blocks: Vec<bool>,
    operands: Vec<VReg>,
    instructions: Pool<InstId, Inst>,
    blocks: Pool<BlockId, BlockDraft>,
    functions: Vec<Function>,
}

#[cfg(test)]
pub(crate) fn select_and_allocate(source: &Program) -> Result<crate::machine::Allocated, String> {
    select_and_allocate_favouring(
        source,
        faun_core::targets::Favour::Speed,
        FramePointers::Omitted,
    )
}

#[cfg(test)]
pub(crate) fn select_and_allocate_favouring(
    source: &Program,
    favour: faun_core::targets::Favour,
    frame_pointers: FramePointers,
) -> Result<crate::machine::Allocated, String> {
    select_and_allocate_with(source, favour, frame_pointers, None, None)
}

/// Whether each function except the entry keeps a frame pointer in `rbp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FramePointers {
    Kept,
    Omitted,
}

/// A clock read finds the vDSO's `clock_gettime` in the given global, if the
/// program has one. A `NoGFX` probe uses a separate loader-filled slot.
pub(crate) fn select_and_allocate_with(
    source: &Program,
    favour: faun_core::targets::Favour,
    frame_pointers: FramePointers,
    vdso: Option<DataId>,
    nogfx: Option<DataId>,
) -> Result<crate::machine::Allocated, String> {
    let selected = select_with_slot(source, nogfx)?;
    register_allocate::allocate(
        &selected,
        owner_of(source.entry()),
        favour,
        frame_pointers,
        vdso,
    )
}

#[cfg(test)]
pub(crate) fn select(source: &Program) -> Result<Selected, String> {
    select_with_slot(source, None)
}

#[expect(
    clippy::too_many_lines,
    reason = "selection initializes value classes and each function entry"
)]
fn select_with_slot(source: &Program, nogfx: Option<DataId>) -> Result<Selected, String> {
    let mut widths = Vec::with_capacity(source.values_count());
    for at in 0..source.values_count() {
        let class = source.class(ValueId::at(at));
        if class == Class::Natural {
            return Err("x86 selection received an arbitrary-precision value".to_owned());
        }
        widths.push(class.bits(WORD_BITS));
    }
    narrow_constants(source, &mut widths);
    let mut selector = Selector {
        source,
        nogfx,
        indexed: Indexed::of(source),
        widths,
        whole: faun_core::ir::conversions_taking_nothing(source),
        forwarded: vec![None; source.values_count()],
        passed_to_blocks: passed_to_blocks(source),
        rotates: rotates::Plan::new(source),
        operands: Vec::new(),
        instructions: Pool::default(),
        blocks: Pool::default(),
        functions: Vec::new(),
    };
    let entry = source.entry();
    let rest = (0..source.functions().len())
        .map(FunctionId::at)
        .filter(|&id| id != entry);
    for source_id in std::iter::once(entry).chain(rest) {
        let function = source.function(source_id);
        let Some(body) = function.body() else {
            continue;
        };
        let params = source.values(source.region(body).params);
        let first = if source_id == entry {
            selector.program_entry(owner_of(source_id), params)
        } else {
            selector.function_entry(owner_of(source_id), params)?
        };
        selector.functions.push(Function {
            source: owner_of(source_id),
            entry: first,
            stack_params: params.len().saturating_sub(ARG_COUNT),
            stack_results: function
                .returns
                .classes()
                .len()
                .saturating_sub(if source_id == entry {
                    EXIT_REGISTER.len()
                } else {
                    RESULT_REGISTERS.len()
                }),
            cold: function.cold,
        });
        selector.region(
            owner_of(source_id),
            body,
            first,
            Flow {
                join: None,
                repeat: None,
                exit: None,
            },
        )?;
    }
    selector.finish()
}

impl Selector<'_> {
    fn program_entry(&mut self, owner: Owner, params: &[ValueId]) -> BlockId {
        let block = self.block(owner, &[]);
        for (&value, opcode) in params
            .iter()
            .zip([Opcode::ArgumentCount, Opcode::ArgumentVector])
        {
            self.emit(block, opcode, Some(value), &[], Immediate::None);
        }
        block
    }

    fn function_entry(&mut self, owner: Owner, params: &[ValueId]) -> Result<BlockId, String> {
        let registers = params.len().min(ARG_COUNT);
        let block = self.block(owner, &params[..registers]);
        for (at, spec) in self.blocks[block].param_specs.iter_mut().enumerate() {
            spec.constraint =
                Constraint::Fixed(abi_register(at).ok_or_else(|| {
                    "x86 function has more than six selected parameters".to_owned()
                })?);
        }
        for (slot, &value) in params[registers..].iter().enumerate() {
            self.emit(
                block,
                Opcode::LoadIncoming,
                Some(value),
                &[],
                stack_slot(slot)?,
            );
        }
        Ok(block)
    }

    fn finish(mut self) -> Result<Selected, String> {
        self.thread();
        self.rematerialize();
        self.sink_conditions();
        let mut order = Vec::new();
        let mut block_params = Vec::new();
        let mut block_param_specs = Vec::new();
        let mut blocks = Pool::default();
        for (at, block) in self.blocks.into_iter().enumerate() {
            let params = append(&mut block_params, &block.params);
            let specs = append(&mut block_param_specs, &block.param_specs);
            assert_eq!(
                params, specs,
                "block parameter values and specs stay parallel"
            );
            let instructions = append(&mut order, &block.instructions);
            let terminator = block
                .terminator
                .ok_or_else(|| format!("x86 block b{at} has no terminator"))?;
            blocks.push(Block {
                owner: block.owner,
                params,
                instructions,
                terminator,
            });
        }
        let selected = Selected {
            widths: self.widths,
            operands: self.operands,
            instructions: self.instructions,
            order,
            block_params,
            block_param_specs,
            blocks,
            functions: self.functions,
        };
        selected.verify()?;
        Ok(selected)
    }

    fn block(&mut self, owner: Owner, params: &[ValueId]) -> BlockId {
        self.blocks.push(BlockDraft {
            owner,
            params: params.iter().copied().map(vreg).collect(),
            param_specs: vec![
                OperandSpec {
                    role: Role::Def,
                    timing: Timing::Late,
                    constraint: Constraint::Any,
                    allowed: SCALARS,
                };
                params.len()
            ],
            instructions: Vec::new(),
            terminator: None,
        })
    }

    fn result_block(&mut self, owner: Owner, results: &[ValueId]) -> BlockId {
        self.block(owner, results)
    }

    fn vreg(&self, value: ValueId) -> VReg {
        vreg(self.read_as(value))
    }

    fn read_as(&self, value: ValueId) -> ValueId {
        self.forwarded[value.index()].unwrap_or(value)
    }

    fn compared_bits(&self, left: ValueId, right: ValueId) -> u16 {
        compared_bits(&self.widths, self.read_as(left), self.read_as(right))
    }

    /// A forwarded conversion emits nothing and copies no register where the
    /// converted value stays live past it.
    fn forward(&mut self, result: ValueId, value: ValueId) -> bool {
        let value = self.read_as(value);
        let fits = self.widths[value.index()] <= self.widths[result.index()]
            || (self.whole[result.index()] && !self.passed_to_blocks[result.index()]);
        if fits {
            self.forwarded[result.index()] = Some(value);
        }
        fits
    }

    fn emit(
        &mut self,
        block: BlockId,
        opcode: Opcode,
        result: Option<ValueId>,
        operands: &[ValueId],
        immediate: Immediate,
    ) {
        let operands: Vec<_> = operands.iter().map(|&value| self.vreg(value)).collect();
        let operands = append(&mut self.operands, &operands);
        let id = self.instructions.push(Inst {
            opcode,
            result: result.map(vreg),
            operands,
            immediate,
        });
        self.blocks[block].instructions.push(id);
    }

    fn emit_rotate(&mut self, block: BlockId, result: ValueId, rotate: rotates::Rotate) {
        let bits = rotate.bits;
        match rotate.count {
            rotates::Count::Immediate(by) => self.emit(
                block,
                Opcode::RotateLeft,
                Some(result),
                &[rotate.value],
                Immediate::Rotate { bits, by: Some(by) },
            ),
            rotates::Count::Register(count) => self.emit(
                block,
                Opcode::RotateLeft,
                Some(result),
                &[rotate.value, count],
                Immediate::Rotate { bits, by: None },
            ),
        }
    }

    fn terminate(&mut self, block: BlockId, terminator: Terminator) {
        let slot = &mut self.blocks[block].terminator;
        assert!(slot.is_none(), "an x86 block is terminated once");
        *slot = Some(terminator);
    }

    /// A value returned twice is copied for its second register, because a
    /// value is in one register at a time.
    fn return_values(&mut self, block: BlockId, values: &[ValueId]) -> Range {
        let mut returned: Vec<VReg> = Vec::with_capacity(values.len());
        for &value in values {
            let mut read = self.vreg(value);
            if returned.contains(&read) {
                let copy = VReg::at(self.widths.len());
                self.widths.push(self.widths[read.index()]);
                let operands = append(&mut self.operands, &[read]);
                let id = self.instructions.push(Inst {
                    opcode: Opcode::Convert,
                    result: Some(copy),
                    operands,
                    immediate: Immediate::None,
                });
                self.blocks[block].instructions.push(id);
                read = copy;
            }
            returned.push(read);
        }
        append(&mut self.operands, &returned)
    }

    fn edge_args(&mut self, values: &[ValueId]) -> Range {
        let values: Vec<_> = values.iter().map(|&value| self.vreg(value)).collect();
        append(&mut self.operands, &values)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one selection arm per machine-IR operation"
    )]
    fn region(
        &mut self,
        owner: Owner,
        region: RegionId,
        mut block: BlockId,
        flow: Flow,
    ) -> Result<(), String> {
        let source = self.source;
        for (op, results) in source.walk(region) {
            if let [result] = *results {
                if self.rotates.omitted.contains(&result) || self.indexed.absorbed.contains(&result)
                {
                    continue;
                }
                if let Some(&rotate) = self.rotates.roots.get(&result) {
                    self.emit_rotate(block, result, rotate);
                    continue;
                }
            }
            match *op {
                SourceOp::NaturalConstant(_) => {
                    return Err("x86 selection received an arbitrary-precision constant".to_owned());
                }
                SourceOp::Cell { .. }
                | SourceOp::CellTag { .. }
                | SourceOp::CellField { .. }
                | SourceOp::BufferEmpty { .. }
                | SourceOp::Known(_)
                | SourceOp::BufferPush { .. }
                | SourceOp::BufferAppend { .. }
                | SourceOp::BufferReplace { .. }
                | SourceOp::BufferMove { .. }
                | SourceOp::BufferPrepend { .. }
                | SourceOp::BufferExtend { .. }
                | SourceOp::BufferRoom { .. }
                | SourceOp::BufferAt { .. }
                | SourceOp::Keep { .. }
                | SourceOp::Claim { .. }
                | SourceOp::Release { .. }
                | SourceOp::BufferField { .. } => {
                    return Err("x86 selection received an abstract cell operation".to_owned());
                }
                SourceOp::Constant { value } => self.emit(
                    block,
                    Opcode::Constant,
                    results.first().copied(),
                    &[],
                    Immediate::Integer(value),
                ),
                SourceOp::AddressOf(data) => self.emit(
                    block,
                    Opcode::DataAddress,
                    results.first().copied(),
                    &[],
                    Immediate::Data(data),
                ),
                SourceOp::Binary { op, left, right } => {
                    // A monus whose left operand can be no less than its
                    // right never borrows, so it equals the difference.
                    let borrows = || {
                        let least = source.class(left).facts().map_or(0, |facts| facts.low);
                        source
                            .class(right)
                            .facts()
                            .and_then(|facts| facts.high)
                            .is_none_or(|most| most > least)
                    };
                    let opcode = match op {
                        Binary::Add => Opcode::Add,
                        Binary::Sub => Opcode::Subtract,
                        Binary::Monus if !borrows() => Opcode::Subtract,
                        Binary::Monus => Opcode::Monus,
                        Binary::Mul => Opcode::Multiply,
                        Binary::MulHigh => Opcode::MultiplyHigh,
                        Binary::Div => Opcode::Divide,
                        Binary::Mod => Opcode::Modulo,
                        Binary::And => Opcode::And,
                        Binary::Or => Opcode::Or,
                        Binary::Xor => Opcode::Xor,
                        Binary::ShiftUp => Opcode::ShiftUp,
                        Binary::ShiftDown => Opcode::ShiftDown,
                    };
                    // A monus returns no more than its left operand, but it
                    // borrows where its right is greater. At the left's width
                    // it would subtract only the low bits of a wider right.
                    let bits = if opcode == Opcode::Monus {
                        self.compared_bits(left, right)
                    } else {
                        source.class(results[0]).bits(WORD_BITS)
                    };
                    self.emit(
                        block,
                        opcode,
                        results.first().copied(),
                        &[left, right],
                        Immediate::Bits(bits),
                    );
                }
                SourceOp::Compare {
                    relation,
                    left,
                    right,
                } => {
                    let (opcode, bits) = match relation {
                        Relation::FloatNotAbove(format) => (Opcode::FloatNotAbove, format.bits()),
                        Relation::Equal => (Opcode::Equal, self.compared_bits(left, right)),
                        Relation::Less => (Opcode::Below, self.compared_bits(left, right)),
                    };
                    self.emit(
                        block,
                        opcode,
                        results.first().copied(),
                        &[left, right],
                        Immediate::Bits(bits),
                    );
                }
                SourceOp::Load {
                    width,
                    address,
                    offset,
                } => {
                    let AddressParts { base, index, scale } = self.indexed.address(address);
                    let operands: Vec<ValueId> = std::iter::once(base).chain(index).collect();
                    self.emit(
                        block,
                        Opcode::Load,
                        results.first().copied(),
                        &operands,
                        Immediate::Memory {
                            width,
                            offset,
                            scale,
                        },
                    );
                }
                SourceOp::Store {
                    width,
                    address,
                    offset,
                    value,
                } => {
                    // The value stays second, where a store's operand may be
                    // a float register. An index goes after it.
                    let AddressParts { base, index, scale } = self.indexed.address(address);
                    let operands: Vec<ValueId> = [base, value].into_iter().chain(index).collect();
                    self.emit(
                        block,
                        Opcode::Store,
                        None,
                        &operands,
                        Immediate::Memory {
                            width,
                            offset,
                            scale,
                        },
                    );
                }
                SourceOp::Convert { value } if self.forward(results[0], value) => {}
                SourceOp::Convert { value } => {
                    // A value that an enclosing comparison has already put
                    // below what the conversion keeps loses nothing to it, so
                    // the conversion gives no width.
                    let kept = if self.whole[results[0].index()] {
                        Immediate::None
                    } else {
                        Immediate::Bits(source.class(results[0]).bits(WORD_BITS))
                    };
                    self.emit(
                        block,
                        Opcode::Convert,
                        results.first().copied(),
                        &[value],
                        kept,
                    );
                }
                SourceOp::Shift {
                    direction,
                    value,
                    by,
                } => self.emit(
                    block,
                    Opcode::Shift,
                    results.first().copied(),
                    &[value],
                    Immediate::Shift {
                        up: matches!(direction, faun_core::ir::Direction::Up),
                        by: u8::try_from(by).map_err(|_| "x86 shift distance exceeds 255")?,
                        bits: source.class(results[0]).bits(WORD_BITS),
                    },
                ),
                SourceOp::Count { count, value } => self.emit(
                    block,
                    Opcode::CountBits,
                    results.first().copied(),
                    &[value],
                    Immediate::Count(count),
                ),
                SourceOp::Float { float, operands } => {
                    let operands = source.values(operands).to_vec();
                    self.emit(
                        block,
                        Opcode::Float,
                        results.first().copied(),
                        &operands,
                        Immediate::Float(float),
                    );
                }
                SourceOp::Call { function, args } => {
                    let callee = source.function(function);
                    let number = callee
                        .external()
                        .and_then(|symbol| syscall_number(source.name(symbol)));
                    let opcode = if number.is_some() {
                        Opcode::Syscall
                    } else if let Some(symbol) = callee.external() {
                        match source.name(symbol) {
                            "epoll_wait!" => Opcode::EpollWait,
                            // A descriptor moves into a poller's custody
                            // unchanged.
                            "stream_held!" | "listener_held!" => Opcode::Convert,
                            "write!" => Opcode::Write,
                            "write_fd!" => Opcode::WriteFd,
                            "read_fd!" => Opcode::ReadFd,
                            "open_at!" => Opcode::OpenAt,
                            "fd_close!" => Opcode::CloseFd,
                            "random!" => Opcode::Random,
                            "clock_sleep!" => Opcode::Sleep,
                            "clock_now!" => Opcode::Clock,
                            "nogfx_submit_probe!" => Opcode::CallImported,
                            "exit!" => Opcode::Exit,
                            "grow" => Opcode::Grow,
                            "read_byte!" => Opcode::ReadByte,
                            other => match Run::ALL.into_iter().find(|run| run.name() == other) {
                                Some(run) => {
                                    self.emit(
                                        block,
                                        Opcode::Digits,
                                        results.first().copied(),
                                        source.values(args),
                                        Immediate::Run(run),
                                    );
                                    continue;
                                }
                                None => {
                                    return Err(format!("x86 has no selected call for `{other}`"));
                                }
                            },
                        }
                    } else {
                        Opcode::Call
                    };
                    let args = source.values(args);
                    if opcode == Opcode::Call {
                        let registers = args.len().min(ARG_COUNT);
                        for (slot, &value) in args[registers..].iter().enumerate() {
                            self.emit(
                                block,
                                Opcode::StoreOutgoing,
                                None,
                                &[value],
                                stack_slot(slot)?,
                            );
                        }
                        self.emit(
                            block,
                            opcode,
                            results.first().copied(),
                            &args[..registers],
                            Immediate::Function(function),
                        );
                        let register_results = results.len().min(RESULT_REGISTERS.len());
                        for (at, &value) in
                            results.iter().enumerate().take(register_results).skip(1)
                        {
                            self.emit(
                                block,
                                Opcode::CallResult,
                                Some(value),
                                &[],
                                Immediate::Integer(u64::try_from(at).expect("a few results")),
                            );
                        }
                        for (at, &value) in results.iter().skip(register_results).enumerate() {
                            let slot = args.len() - registers + at;
                            self.emit(
                                block,
                                Opcode::LoadOutgoing,
                                Some(value),
                                &[],
                                stack_slot(slot)?,
                            );
                        }
                    } else {
                        self.emit(
                            block,
                            opcode,
                            results.first().copied(),
                            args,
                            if opcode == Opcode::CallImported {
                                Immediate::Data(
                                    self.nogfx.ok_or("missing GPU runtime symbol slot")?,
                                )
                            } else {
                                number.map_or(Immediate::None, Immediate::Integer)
                            },
                        );
                    }
                }
                SourceOp::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    let then_params = source.values(source.region(then_region).params);
                    let else_params = source.values(source.region(else_region).params);
                    if !then_params.is_empty() || !else_params.is_empty() {
                        return Err("x86 if-arm parameters have no incoming values".to_owned());
                    }
                    let then_target = self.block(owner, then_params);
                    let else_target = self.block(owner, else_params);
                    let join = self.result_block(owner, results);
                    self.terminate(
                        block,
                        Terminator::Branch {
                            condition: self.vreg(condition),
                            allowed: GPRS,
                            then_target,
                            then_args: Range::EMPTY,
                            else_target,
                            else_args: Range::EMPTY,
                        },
                    );
                    self.region(
                        owner,
                        then_region,
                        then_target,
                        Flow {
                            join: Some(join),
                            ..flow
                        },
                    )?;
                    self.region(
                        owner,
                        else_region,
                        else_target,
                        Flow {
                            join: Some(join),
                            ..flow
                        },
                    )?;
                    block = join;
                }
                SourceOp::Loop { initial, body } => {
                    let head = self.block(owner, source.values(source.region(body).params));
                    let exit = self.result_block(owner, results);
                    let args = self.edge_args(source.values(initial));
                    self.terminate(block, Terminator::Jump { target: head, args });
                    self.region(
                        owner,
                        body,
                        head,
                        Flow {
                            join: None,
                            repeat: Some(head),
                            exit: Some(exit),
                        },
                    )?;
                    block = exit;
                }
            }
        }
        if let Some(terminator) = source.region(region).terminator {
            self.source_terminator(block, terminator, flow)
        } else {
            self.terminate(block, Terminator::Halt);
            Ok(())
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one exhaustive selection of region transfers and stack results"
    )]
    fn source_terminator(
        &mut self,
        block: BlockId,
        terminator: SourceTerminator,
        flow: Flow,
    ) -> Result<(), String> {
        let values = self.source.values(terminator.values);
        match terminator.exit {
            Exit::Yield => {
                let target = flow
                    .join
                    .ok_or_else(|| "x86 yield has no selected join".to_owned())?;
                let args = self.edge_args(values);
                self.terminate(block, Terminator::Jump { target, args });
            }
            Exit::Continue => {
                let target = flow
                    .repeat
                    .ok_or_else(|| "x86 continue has no selected loop".to_owned())?;
                let args = self.edge_args(values);
                self.terminate(block, Terminator::Jump { target, args });
            }
            Exit::Break => {
                let target = flow
                    .exit
                    .ok_or_else(|| "x86 break has no selected loop".to_owned())?;
                let args = self.edge_args(values);
                self.terminate(block, Terminator::Jump { target, args });
            }
            Exit::Return => {
                let owner = self.blocks[block].owner;
                let arguments = self
                    .source
                    .function(source_function(owner))
                    .params
                    .len()
                    .saturating_sub(ARG_COUNT);
                let registers: &'static [Reg] = if source_function(owner) == self.source.entry() {
                    &EXIT_REGISTER
                } else {
                    &RESULT_REGISTERS
                };
                let register_results = values.len().min(registers.len());
                let in_registers = self.return_values(block, &values[..register_results]);
                for (at, &value) in values.iter().skip(register_results).enumerate() {
                    self.emit(
                        block,
                        Opcode::StoreIncoming,
                        None,
                        &[value],
                        stack_slot(arguments + at)?,
                    );
                }
                self.terminate(
                    block,
                    Terminator::Return {
                        values: in_registers,
                        registers,
                    },
                );
            }
        }
        Ok(())
    }
}

/// Keep call areas within a signed x86 stack displacement. Frame layout
/// checks the combined outgoing area, spills and saved registers later.
fn stack_slot(slot: usize) -> Result<Immediate, String> {
    let slot = u32::try_from(slot).map_err(|_| "x86 call area is too large")?;
    if slot >= i32::MAX.cast_unsigned() / 8 {
        return Err("x86 call area is too large".to_owned());
    }
    Ok(Immediate::Slot(slot))
}

fn append<T: Clone>(pool: &mut Vec<T>, values: &[T]) -> Range {
    let range = Range::of(pool.len(), values.len());
    pool.extend_from_slice(values);
    range
}

/// Each routine listed passes its words as the kernel reads them and returns
/// what the kernel returns.
fn syscall_number(name: &str) -> Option<u64> {
    Some(match name {
        "socket_open!" => 41,
        "sendto!" => 44,
        "bind!" => 49,
        "socket_listen!" => 50,
        "setsockopt!" => 54,
        "fd_control!" => 72,
        "socket_close!" | "listener_close!" | "poller_close!" => 3,
        "epoll_ctl!" => 233,
        "socket_accept!" => 288,
        "rt_sigprocmask!" => 14,
        "signalfd4!" => 289,
        "poller_open!" => 291,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use faun_core::ir::validate;

    #[test]
    fn allocated_code_encodes() {
        let program = faun_core::programs::carries_a_total_into_an_arm(3);
        let allocated = select_and_allocate(&program).unwrap();
        let code = crate::encode::encode(&allocated);
        assert!(!code.bytes.is_empty());
    }

    #[test]
    fn call_spills_before_and_reloads_after() {
        let (mut program, main) = Program::new("main");
        let helper = program.declare("helper", &[], &[Class::Word]);
        program.define(helper, |builder, _| {
            let result = builder.constant(Class::Word, 3);
            builder.ret(&[result]);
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
            .position(|inst| matches!(inst, crate::machine::Inst::Call { .. }))
            .unwrap();
        assert!(
            instructions[..call]
                .iter()
                .any(|inst| matches!(inst, crate::machine::Inst::StoreFrame { .. }))
        );
        assert!(
            instructions[call + 1..]
                .iter()
                .any(|inst| matches!(inst, crate::machine::Inst::LoadFrame { .. }))
        );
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
        let selected = select(&program).unwrap();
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

    #[test]
    fn regions_become_blocks_with_edge_arguments() {
        let program = faun_core::programs::carries_a_total_into_an_arm(3);
        validate(&program).unwrap();
        let selected = select(&program).unwrap();
        assert!(selected.blocks.len() > program.functions().len());
        assert!(selected.blocks.iter().any(|block| {
            matches!(block.terminator, Terminator::Jump { args, .. } if !args.is_empty())
        }));
    }

    #[test]
    fn functions_use_system_v_registers() {
        let program = faun_core::programs::abi::function(2, 1);
        let selected = select(&program).unwrap();
        let function = selected
            .functions
            .iter()
            .find(|function| selected.blocks[function.entry].params.len() == 2)
            .unwrap();
        let entry = selected.blocks[function.entry];
        let specs = &selected.block_param_specs[entry.params.range()];
        assert_eq!(specs[0].constraint, Constraint::Fixed(Reg::Rdi));
        assert_eq!(specs[1].constraint, Constraint::Fixed(Reg::Rsi));
        let returned = selected.blocks.iter().find_map(|block| {
            (block.owner == function.source)
                .then_some(block.terminator)
                .and_then(|terminator| return_operand_spec(terminator, 0))
        });
        assert_eq!(returned.unwrap().constraint, Constraint::Fixed(Reg::Rax));
    }

    #[test]
    fn rejects_use_not_dominated_by_definition() {
        let program = faun_core::programs::carries_a_total_into_an_arm(3);
        let mut selected = select(&program).unwrap();
        let inst = selected
            .instructions
            .iter()
            .copied()
            .find(|inst| inst.result.is_some() && !inst.operands.is_empty())
            .unwrap();
        selected.operands[inst.operands.range().start] = inst.result.unwrap();
        assert!(selected.verify().unwrap_err().contains("does not dominate"));
    }

    #[test]
    fn calls_use_system_v_argument_registers() {
        let inst = Inst {
            opcode: Opcode::Call,
            result: Some(VReg::at(2)),
            operands: Range::of(0, 2),
            immediate: Immediate::Function(FunctionId::at(0)),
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

    #[test]
    fn calls_declare_clobbers_and_memory_effects() {
        let requirements = Opcode::Call.requirements();
        assert_eq!(requirements.expansion, Expansion::Single);
        assert_eq!(requirements.effects.memory, Access::Unknown);
        assert!(requirements.effects.control);
        assert!(requirements.effects.clobbers.contains(Reg::R11));

        let write = Opcode::Write.requirements();
        assert!(write.effects.clobbers.contains(Reg::Rcx));
        assert!(write.effects.clobbers.contains(Reg::R11));
        assert!(!write.effects.clobbers.contains(Reg::Rsi));
        assert!(!write.effects.clobbers.contains(Reg::Rdx));
    }

    #[test]
    fn division_declares_expansion_and_scratch() {
        let requirements = Opcode::Divide.requirements();
        assert_eq!(requirements.expansion, Expansion::Sequence);
        assert!(requirements.scratch.contains(Reg::Rdx));
        assert!(requirements.effects.clobbers.contains(Reg::Rdx));
    }

    #[test]
    fn rejects_wrong_call_stack_slots() {
        for opcode in [
            Opcode::LoadIncoming,
            Opcode::StoreIncoming,
            Opcode::LoadOutgoing,
            Opcode::StoreOutgoing,
        ] {
            let mut selected = select(&faun_core::programs::abi::function(8, 8)).unwrap();
            let inst = selected
                .instructions
                .iter_mut()
                .find(|inst| inst.opcode == opcode)
                .unwrap();
            inst.immediate = Immediate::Slot(99);
            let error = selected.verify().unwrap_err();
            assert!(error.contains("stack"), "{opcode:?}: {error}");
        }
    }

    #[test]
    fn rejects_incomplete_stack_calls() {
        for results in [false, true] {
            let mut selected = select(&faun_core::programs::abi::function(8, 8)).unwrap();
            let function = &mut selected.functions[1];
            if results {
                function.stack_results += 1;
            } else {
                function.stack_params += 1;
            }
            assert!(selected.verify().unwrap_err().contains("stack"));
        }
    }

    #[test]
    fn rejects_calls_to_logical_entry() {
        let mut selected = select(&faun_core::programs::abi::function(0, 1)).unwrap();
        let entry = selected.functions[0].source;
        let call = selected
            .instructions
            .iter_mut()
            .find(|inst| inst.opcode == Opcode::Call)
            .unwrap();
        call.immediate = Immediate::Function(source_function(entry));
        assert!(selected.verify().unwrap_err().contains("logical entry"));
    }

    #[test]
    fn multiply_needs_no_fixed_registers_or_scratch() {
        let inst = Inst {
            opcode: Opcode::Multiply,
            result: Some(VReg::at(2)),
            operands: Range::of(0, 2),
            immediate: Immediate::Bits(64),
        };
        assert_eq!(inst.operand_spec(0).unwrap().constraint, Constraint::Any);
        assert_eq!(
            inst.operand_spec(1).unwrap().constraint,
            Constraint::Tied(0)
        );
        assert_eq!(inst.operand_spec(2).unwrap().constraint, Constraint::Any);
        let requirements = inst.opcode.requirements();
        assert_eq!(requirements.scratch, RegSet::default());
        assert_eq!(requirements.effects.clobbers, RegSet::default());
    }
}
