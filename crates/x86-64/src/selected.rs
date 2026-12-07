//! Selected x86-64 SSA instructions and control-flow.
//!
//! This target-owned phase turns structured machine-IR regions into ordinary
//! target blocks and edges. Source value identity remains virtual-register
//! identity until register allocation lowers the CFG to
//! [`super::machine::Allocated`].

mod register_allocate;

use super::machine::Reg;
use crate::{ARG_COUNT, Options, System, WORD_BITS};
use barb::index::{Pool, Range};
use faun_core::ir::natural::Run;
use faun_core::ir::{
    Binary, Class, Direction, Exit, FunctionId, Op as SourceOp, Program, RegionId, Relation,
    Terminator as SourceTerminator, ValueId, Width, word_rotates as rotates,
};

use faun_regalloc::FunctionId as Owner;
use faun_regalloc::RegSet;
use faun_regalloc::registers;
pub(crate) use faun_regalloc::registers::{BlockId, InstId, Role, Timing, VReg};
use faun_regalloc::selection::{self, Draft, Function, Immediate, Kind, append};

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
    /// The natural runtime's loop over runs of digits, which returns the carry.
    Digits,
    /// IEEE 754 arithmetic on scalar patterns allocated to XMM registers.
    Float,
    FloatNotAbove,
}

impl selection::Opcode for Opcode {
    const CONSTANT: Self = Self::Constant;

    fn kind(self) -> Kind {
        match self {
            Self::Constant => Kind::Constant,
            Self::Equal => Kind::Equal,
            Self::Below => Kind::Below,
            Self::Convert => Kind::Convert,
            Self::StoreOutgoing | Self::StoreIncoming => Kind::CallAreaStore,
            _ => Kind::Other,
        }
    }
}

impl Opcode {
    /// The operation that performs a routine, where the generator has one of its
    /// own for it.
    pub(crate) fn performing(routine: &str) -> Option<Self> {
        Some(match routine {
            "write!" => Self::WriteFd,
            "read!" => Self::ReadFd,
            "open!" => Self::OpenAt,
            "close!" => Self::CloseFd,
            "random!" => Self::Random,
            "sleep!" => Self::Sleep,
            "clock!" => Self::Clock,
            "exit!" => Self::Exit,
            "grow" => Self::Grow,
            "events!" => Self::EpollWait,
            _ => return None,
        })
    }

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
            (Self::OpenAt, 0)
            | (Self::WriteFd | Self::ReadFd | Self::Random | Self::Syscall, 1)
            | (Self::EpollWait, 2) => Some(Reg::Rsi),
            (Self::WriteFd | Self::ReadFd | Self::Syscall, 2) | (Self::EpollWait, 3) => {
                Some(Reg::Rdx)
            }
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
            Self::MultiplyHigh => Constraint::Fixed(Reg::Rdx),
            _ => Constraint::Any,
        }
    }
}

impl Opcode {
    /// The registers it overwrites besides its result.
    pub(crate) fn clobbers(self) -> RegSet {
        const KERNEL: [Reg; 3] = [Reg::Rax, Reg::Rcx, Reg::R11];
        match self {
            Self::Divide | Self::Modulo => RegSet::of(&[Reg::Rdx]),
            Self::MultiplyHigh => RegSet::of(&[Reg::Rax]),
            Self::Digits => RegSet::of(&DIGIT_CLOBBERS),
            // A clock read may call the vDSO's `clock_gettime`, which follows
            // the C calling convention like any call.
            Self::Call | Self::Clock => RegSet::of(&CALL_CLOBBERS),
            Self::WriteFd | Self::ReadFd | Self::CloseFd | Self::Syscall => RegSet::of(&KERNEL),
            // The target writes the event count of `EpollWait`.
            Self::Random | Self::EpollWait => RegSet::of(&KERNEL).union(RegSet::of(&[Reg::Rdx])),
            Self::Sleep => RegSet::of(&KERNEL).union(RegSet::of(&[Reg::Rdx, Reg::Rsi, Reg::R10])),
            Self::OpenAt | Self::Exit | Self::Grow => RegSet::of(&KERNEL).union(self.scratch()),
            _ => RegSet::EMPTY,
        }
    }

    /// The registers its expansion writes while it still reads its operands.
    pub(crate) fn scratch(self) -> RegSet {
        match self {
            Self::Divide | Self::Modulo => RegSet::of(&[Reg::Rdx]),
            Self::OpenAt => RegSet::of(&[Reg::Rdi, Reg::Rdx, Reg::R10]),
            Self::Exit => RegSet::of(&[Reg::Rax]),
            Self::Grow => RegSet::of(&[Reg::Rdi, Reg::Rdx, Reg::R10, Reg::R8, Reg::R9]),
            Self::Digits => RegSet::of(&[Reg::R8, Reg::R9, Reg::R10]),
            _ => RegSet::EMPTY,
        }
    }
}

/// What a call following the C calling convention may overwrite.
const CALL_CLOBBERS: [Reg; 25] = [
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

const GPRS: RegSet = RegSet(0xFFFF);
const XMMS: RegSet = RegSet(0xFFFF_0000);
const SCALARS: RegSet = RegSet(0xFFFF_FFFF);

/// Where the registers may place an instruction's operands.
trait Placed {
    fn can_place_result_anywhere(self) -> bool;
    fn operand_spec(self, at: usize) -> Option<OperandSpec>;
    fn allowed(self, role: Role, use_at: usize) -> RegSet;
}

impl Placed for Inst {
    /// A sum computed across the whole register can be emitted as an address
    /// computation, which reads both operands where they are; every sum wider
    /// than 32 bits is one, whatever bound its class gives it.
    fn can_place_result_anywhere(self) -> bool {
        self.opcode == Opcode::Add && matches!(self.immediate, Immediate::Bits(bits) if bits > 32)
    }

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
            Opcode::Call | Opcode::Digits => abi_register(use_at).map(Constraint::Fixed)?,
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

    fn allowed(self, role: Role, use_at: usize) -> RegSet {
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
type Inst = selection::Inst<Opcode>;
type BlockDraft = selection::BlockDraft<Reg>;

/// Results after the first are returned in registers a call overwrites
/// anyway, so the caller reads them without a trip through memory; any
/// results past these are returned on the stack.
const RESULT_REGISTERS: [Reg; 6] = [Reg::Rax, Reg::Rdx, Reg::Rcx, Reg::Rsi, Reg::Rdi, Reg::R8];

/// The program's entry returns its exit status here.
const EXIT_REGISTER: [Reg; 1] = [Reg::Rdi];

fn owner_of(id: FunctionId) -> Owner {
    Owner::at(id.index())
}

fn source_function(owner: Owner) -> FunctionId {
    FunctionId::at(owner.index())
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
                            direction: Direction::Up,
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
    system: &'a dyn System,
    indexed: Indexed,
    draft: Draft<Opcode, Reg>,
    rotates: rotates::Plan,
    /// An entry is true where an enclosing comparison has already bounded
    /// the conversion.
    whole: Vec<bool>,
    forwarded: Vec<Option<ValueId>>,
    passed_to_blocks: Vec<bool>,
}

pub(crate) fn allocate(
    source: &Program,
    options: Options,
    system: &mut dyn System,
) -> Result<crate::machine::Allocated, String> {
    let selected = select(source, system)?;
    register_allocate::allocate(&selected, owner_of(source.entry()), options, system)
}

#[cfg(test)]
pub(crate) fn select_and_allocate(source: &Program) -> Result<crate::machine::Allocated, String> {
    let options = Options {
        favour: faun_core::targets::Favour::Speed,
        frame_pointers: FramePointers::Omitted,
    };
    crate::allocate(source, options, &mut crate::tests::NoSystem)
}

/// Whether each function except the entry keeps a frame pointer in `rbp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FramePointers {
    Kept,
    Omitted,
}

#[expect(
    clippy::too_many_lines,
    reason = "selection initializes value classes and each function entry"
)]
pub(crate) fn select(source: &Program, system: &dyn System) -> Result<Selected, String> {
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
        system,
        indexed: Indexed::of(source),
        draft: Draft {
            widths,
            operands: Vec::new(),
            instructions: Pool::default(),
            blocks: Pool::default(),
            functions: Vec::new(),
        },
        whole: faun_core::ir::conversions_taking_nothing(source),
        forwarded: vec![None; source.values_count()],
        passed_to_blocks: passed_to_blocks(source),
        rotates: rotates::Plan::new(source, WORD_BITS),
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
            selector.block(owner_of(source_id), &[])
        } else {
            selector.function_entry(owner_of(source_id), params)?
        };
        selector.draft.functions.push(Function {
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
    fn function_entry(&mut self, owner: Owner, params: &[ValueId]) -> Result<BlockId, String> {
        let registers = params.len().min(ARG_COUNT);
        let block = self.block(owner, &params[..registers]);
        for (at, spec) in self.draft.blocks[block].param_specs.iter_mut().enumerate() {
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
        self.draft.thread();
        self.draft.rematerialize();
        self.draft.sink_conditions();
        let mut order = Vec::new();
        let mut block_params = Vec::new();
        let mut block_param_specs = Vec::new();
        let mut blocks = Pool::default();
        for (at, block) in self.draft.blocks.into_iter().enumerate() {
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
            widths: self.draft.widths,
            operands: self.draft.operands,
            instructions: self.draft.instructions,
            order,
            block_params,
            block_param_specs,
            blocks,
            functions: self.draft.functions,
        };
        Ok(selected)
    }

    fn block(&mut self, owner: Owner, params: &[ValueId]) -> BlockId {
        self.draft.blocks.push(BlockDraft {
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
        compared_bits(&self.draft.widths, self.read_as(left), self.read_as(right))
    }

    /// A forwarded conversion emits nothing and copies no register where the
    /// converted value stays live past it.
    fn forward(&mut self, result: ValueId, value: ValueId) -> bool {
        let value = self.read_as(value);
        let fits = self.draft.widths[value.index()] <= self.draft.widths[result.index()]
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
        let operands = append(&mut self.draft.operands, &operands);
        let id = self.draft.instructions.push(Inst {
            opcode,
            result: result.map(vreg),
            operands,
            immediate,
        });
        self.draft.blocks[block].instructions.push(id);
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
        let slot = &mut self.draft.blocks[block].terminator;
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
                let copy = VReg::at(self.draft.widths.len());
                self.draft.widths.push(self.draft.widths[read.index()]);
                let operands = append(&mut self.draft.operands, &[read]);
                let id = self.draft.instructions.push(Inst {
                    opcode: Opcode::Convert,
                    result: Some(copy),
                    operands,
                    immediate: Immediate::None,
                });
                self.draft.blocks[block].instructions.push(id);
                read = copy;
            }
            returned.push(read);
        }
        append(&mut self.draft.operands, &returned)
    }

    fn edge_args(&mut self, values: &[ValueId]) -> Range {
        let values: Vec<_> = values.iter().map(|&value| self.vreg(value)).collect();
        append(&mut self.draft.operands, &values)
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
                        direction,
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
                        .and_then(|symbol| self.system.number(source.name(symbol)));
                    let opcode = if number.is_some() {
                        Opcode::Syscall
                    } else if let Some(symbol) = callee.external() {
                        let name = source.name(symbol);
                        if let Some(run) = Run::ALL.into_iter().find(|run| run.name() == name) {
                            self.emit(
                                block,
                                Opcode::Digits,
                                results.first().copied(),
                                source.values(args),
                                Immediate::Run(run),
                            );
                            continue;
                        }
                        Opcode::performing(name)
                            .ok_or_else(|| format!("x86 has no selected call for `{name}`"))?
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
                            number.map_or(Immediate::None, Immediate::Integer),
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
                let owner = self.draft.blocks[block].owner;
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::NoSystem;
    use faun_core::ir::{Offset, validate};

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
        let selected = select(&program, &NoSystem).unwrap();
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
        let selected = select(&program, &NoSystem).unwrap();
        assert!(selected.blocks.len() > program.functions().len());
        assert!(selected.blocks.iter().any(|block| {
            matches!(block.terminator, Terminator::Jump { args, .. } if !args.is_empty())
        }));
    }

    #[test]
    fn functions_use_system_v_registers() {
        let program = faun_core::programs::abi::function(2, 1);
        let selected = select(&program, &NoSystem).unwrap();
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
    fn calls_and_kernel_calls_declare_clobbers() {
        assert!(Opcode::Call.clobbers().contains(Reg::R11));
        let write = Opcode::WriteFd.clobbers();
        assert!(write.contains(Reg::Rcx));
        assert!(write.contains(Reg::R11));
        assert!(!write.contains(Reg::Rsi));
        assert!(!write.contains(Reg::Rdx));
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
        };
        assert_eq!(inst.operand_spec(0).unwrap().constraint, Constraint::Any);
        assert_eq!(
            inst.operand_spec(1).unwrap().constraint,
            Constraint::Tied(0)
        );
        assert_eq!(inst.operand_spec(2).unwrap().constraint, Constraint::Any);
        assert_eq!(inst.opcode.scratch(), RegSet::EMPTY);
        assert_eq!(inst.opcode.clobbers(), RegSet::EMPTY);
    }
}
