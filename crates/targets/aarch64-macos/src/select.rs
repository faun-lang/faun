//! Selection of `AArch64` SSA instructions and control flow.
//!
//! Structured machine-IR regions become ordinary blocks and edges for the
//! shared allocator. Each instruction states which registers its operands
//! must or may be in. Source value identity stays virtual-register identity
//! until allocation lowers the blocks to [`crate::machine`].
//!
//! The flattening is the same as in the x86-64 backend. Every instruction
//! here reads its operands in place and writes its result anywhere, so no
//! operand is tied. Only calls, kernel calls and returns name registers.

mod allocate;
mod constants;
mod rotates;
mod thread;

use crate::machine::Reg;
use crate::{ARG_COUNT, WORD_BITS};
use barb::index::{Pool, Range};
use faun_core::ir::natural::Run;
use faun_core::ir::{
    Binary, Class, DataId, Direction, Exit, FunctionId, Offset, Op as SourceOp, Program, RegionId,
    Relation, Terminator as SourceTerminator, ValueId, Width,
};

use faun_regalloc::FunctionId as Owner;
use faun_regalloc::registers;
pub(crate) use faun_regalloc::registers::{BlockId, InstId, Role, Timing, VReg};

pub(crate) type Constraint = registers::Constraint<Reg>;
pub(crate) type OperandSpec = registers::OperandSpec<Reg>;

/// Each operand must contain zeros above its width.
fn compared_bits(widths: &[u16], left: ValueId, right: ValueId) -> u16 {
    widths[left.index()].max(widths[right.index()])
}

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
    /// The sum of its operand and its immediate.
    AddOffset,
    /// A constant that only float arithmetic reads, in a vector register.
    FloatConstant,
    DataAddress,
    Add,
    Subtract,
    /// Saturating subtraction at the width of its operands.
    Monus,
    Multiply,
    MultiplyHigh,
    Divide,
    Modulo,
    And,
    Or,
    Xor,
    /// This and `ShiftDown` shift by a distance smaller than the word.
    ShiftUp,
    ShiftDown,
    RotateLeft,
    CountBits,
    Equal,
    Below,
    Load,
    Store,
    Convert,
    Shift,
    Call,
    /// Reads a stack argument from the caller's outgoing area.
    LoadIncoming,
    /// Writes a stack result to the caller's outgoing area.
    StoreIncoming,
    /// Reads a stack result after a call.
    LoadOutgoing,
    /// A call result after the first, in the register of
    /// [`RESULT_REGISTERS`] at the index its immediate gives.
    CallResult,
    /// Writes a stack argument before a call.
    StoreOutgoing,
    Write,
    WriteFd,
    ReadFd,
    OpenAt,
    CloseFd,
    Random,
    Clock,
    Sleep,
    Exit,
    Grow,
    ArgumentCount,
    ArgumentVector,
    ReadByte,
    /// Passes up to six words in x0 to x5 to the system call its immediate
    /// numbers, and returns the kernel's result or `-errno`.
    Syscall,
    /// Calls `kevent` to apply the changes in the bytes it is passed, with
    /// the poller's descriptor first, and returns zero or `-errno`.
    PollerChange,
    /// Calls `kevent` with the poller, a timeout in milliseconds, a buffer
    /// and its bytes, and returns the bytes the written events fill, or
    /// `-errno`.
    PollerWait,
    Float,
    FloatNotAbove,
    /// The natural runtime's loop over runs of digits, with its four values
    /// in a call's argument registers and the carry out in x0.
    Digits,
}

impl Opcode {
    pub(crate) const fn is_call_area_access(self) -> bool {
        matches!(
            self,
            Self::LoadOutgoing | Self::StoreOutgoing | Self::LoadIncoming | Self::StoreIncoming
        )
    }

    const fn is_call(self) -> bool {
        matches!(
            self,
            Self::Call
                | Self::Write
                | Self::WriteFd
                | Self::ReadFd
                | Self::OpenAt
                | Self::CloseFd
                | Self::Random
                | Self::Clock
                | Self::Sleep
                | Self::Exit
                | Self::Grow
                | Self::ReadByte
                | Self::Syscall
                | Self::PollerChange
                | Self::PollerWait
        )
    }

    fn kernel_operand(self, at: usize) -> Option<Reg> {
        match (self, at) {
            // `write!` writes to standard output, so its operands are only
            // its bytes and count.
            (Self::Write | Self::Grow, 0) | (Self::Sleep, 1) => Some(Reg::x(1)),
            (Self::Write, 1) => Some(Reg::x(2)),
            (Self::Exit | Self::CloseFd | Self::Clock | Self::Sleep, 0) => Some(Reg::x(0)),
            (Self::WriteFd | Self::ReadFd | Self::Random | Self::OpenAt, n) if n < 4 => {
                Some(Reg::x(u8::try_from(n).expect("below four")))
            }
            (Self::Syscall | Self::PollerChange | Self::PollerWait, n) if n < 6 => {
                Some(Reg::x(u8::try_from(n).expect("below six")))
            }
            _ => None,
        }
    }

    const fn result_constraint(self) -> Constraint {
        match self {
            Self::Call
            | Self::WriteFd
            | Self::ReadFd
            | Self::OpenAt
            | Self::CloseFd
            | Self::Random
            | Self::Sleep
            | Self::Clock
            | Self::Grow
            | Self::ReadByte
            | Self::Syscall
            | Self::PollerChange
            | Self::PollerWait
            | Self::Digits => Constraint::Fixed(Reg::x(0)),
            _ => Constraint::Any,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Immediate {
    None,
    Integer(u64),
    Data(DataId),
    Bits(u16),
    /// A load or store's register operand after its base and value, if
    /// present, is an index shifted up by `scale`.
    Memory {
        width: Width,
        offset: Offset,
        scale: u8,
    },
    Shift {
        direction: Direction,
        by: u8,
        bits: u16,
    },
    Rotate {
        bits: u16,
        by: Option<u8>,
    },
    Function(FunctionId),
    Float(barb::float::Float),
    Count(barb::BitCount),
    Run(Run),
    /// A word slot in a call's area, where overflow arguments come before
    /// overflow results.
    Slot(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Inst {
    opcode: Opcode,
    result: Option<VReg>,
    operands: Range,
    immediate: Immediate,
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

impl Inst {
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
            Opcode::Float | Opcode::FloatConstant => VECTORS,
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
type Block = registers::Block<Reg>;

/// A function returns results in these registers and any further results
/// on the stack.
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
    cold: bool,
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
    /// The global where the start stores the argument count and vector,
    /// present only if the program reads either.
    arguments: Option<DataId>,
}

impl Selected {
    /// Whether each block calls a function that the program reaches only on
    /// a rarely taken path, indexed by block.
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
    /// Values that are the same on every iteration of every enclosing loop
    /// are computed in this block.
    preheader: Option<BlockId>,
}

/// A load or store adds the two values of a sum only it reads, scaling the
/// index by 1, 2, 4 or 8, so that sum, a free conversion only it reads and a
/// shift up by at most three only the sum reads need no register.
struct Indexed {
    addresses: rustc_hash::FxHashMap<ValueId, ScaledSum>,
    /// These values are never selected.
    absorbed: rustc_hash::FxHashSet<ValueId>,
}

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
    /// Contains only shifts up by no more than an address can scale by.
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
        // address, even sums with different bases. Otherwise it is computed
        // anyway, and the address adds it unscaled.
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
        // Each of several loads and stores that read one address computes
        // it, provided nothing else reads it.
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

    /// A sum can read the address in place of the conversion, which would
    /// otherwise need its own register and a copy of the address.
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

/// Without `after`, the instruction goes at the start of `block`.
#[derive(Clone, Copy, Debug)]
struct Insertion {
    block: BlockId,
    after: Option<InstId>,
    inst: InstId,
}

struct Selector<'a> {
    source: &'a Program,
    arguments: Option<DataId>,
    indexed: Indexed,
    widths: Vec<u16>,
    rotates: rotates::Plan,
    /// Conversions that an enclosing comparison has already bounded.
    whole: Vec<bool>,
    /// A conversion that changes no bit reads as the value it converts, so
    /// nothing is emitted for it.
    forwarded: Vec<Option<ValueId>>,
    passed_to_blocks: Vec<bool>,
    operands: Vec<VReg>,
    instructions: Pool<InstId, Inst>,
    blocks: Pool<BlockId, BlockDraft>,
    functions: Vec<Function>,
    /// A block's parameter has no defining instruction.
    definitions: rustc_hash::FxHashMap<VReg, (BlockId, Option<InstId>)>,
    offset_bases: rustc_hash::FxHashMap<(VReg, i32), VReg>,
    insertions: Vec<Insertion>,
    preheaders: Vec<Option<BlockId>>,
}

pub(crate) fn select_and_allocate(
    source: &Program,
    favour: faun_core::targets::Favour,
    arguments: Option<DataId>,
) -> Result<crate::machine::Allocated, String> {
    let selected = select(source, arguments)?;
    allocate::allocate(&selected, owner_of(source.entry()), favour)
}

#[expect(
    clippy::too_many_lines,
    reason = "selection initializes value classes and each function entry"
)]
pub(crate) fn select(source: &Program, arguments: Option<DataId>) -> Result<Selected, String> {
    let mut widths = Vec::with_capacity(source.values_count());
    for at in 0..source.values_count() {
        let class = source.class(ValueId::at(at));
        if class == Class::Natural {
            return Err("aarch64 selection received an arbitrary-precision value".to_owned());
        }
        widths.push(class.bits(WORD_BITS));
    }
    narrow_constants(source, &mut widths);
    let mut selector = Selector {
        source,
        arguments,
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
        definitions: rustc_hash::FxHashMap::default(),
        offset_bases: rustc_hash::FxHashMap::default(),
        insertions: Vec::new(),
        preheaders: Vec::new(),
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
            selector.program_entry(owner_of(source_id), params)?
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
                preheader: None,
            },
        )?;
    }
    selector.finish()
}

impl Selector<'_> {
    fn program_entry(&mut self, owner: Owner, params: &[ValueId]) -> Result<BlockId, String> {
        let block = self.block(owner, &[]);
        for (&value, opcode) in params
            .iter()
            .zip([Opcode::ArgumentCount, Opcode::ArgumentVector])
        {
            let slot = self
                .arguments
                .ok_or_else(|| "aarch64 entry reads arguments nothing kept".to_owned())?;
            self.emit(block, opcode, Some(value), &[], Immediate::Data(slot));
        }
        Ok(block)
    }

    fn function_entry(&mut self, owner: Owner, params: &[ValueId]) -> Result<BlockId, String> {
        let registers = params.len().min(ARG_COUNT);
        let block = self.block(owner, &params[..registers]);
        for (at, spec) in self.blocks[block].param_specs.iter_mut().enumerate() {
            spec.constraint = Constraint::Fixed(abi_register(at).ok_or_else(|| {
                "aarch64 function has more than eight selected parameters".to_owned()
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
        self.insert_offset_bases();
        // This runs before threading, which renumbers the blocks, and before
        // rematerialization, which leaves float constants in place.
        self.float_constants();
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
                .ok_or_else(|| format!("aarch64 block b{at} has no terminator"))?;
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
            arguments: self.arguments,
        };
        Ok(selected)
    }

    fn set_preheader(&mut self, block: BlockId, preheader: Option<BlockId>) {
        if self.preheaders.len() <= block.index() {
            self.preheaders.resize(block.index() + 1, None);
        }
        self.preheaders[block.index()] = preheader;
    }

    fn insert_offset_bases(&mut self) {
        for Insertion { block, after, inst } in std::mem::take(&mut self.insertions) {
            let instructions = &mut self.blocks[block].instructions;
            // The results of a call must follow the call before anything else.
            let mut at = after.map_or(0, |after| {
                instructions
                    .iter()
                    .position(|&id| id == after)
                    .map_or(instructions.len(), |at| at + 1)
            });
            while instructions
                .get(at)
                .is_some_and(|&id| self.instructions[id].opcode == Opcode::CallResult)
            {
                at += 1;
            }
            instructions.insert(at, inst);
        }
    }

    /// Constants that only float arithmetic reads go directly into a vector
    /// register, because `fmov` writes many of them in one instruction.
    #[expect(
        clippy::too_many_lines,
        reason = "every read counted, then one rewrite"
    )]
    fn float_constants(&mut self) {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum ReadKind {
            Float,
            Other,
        }

        let mut floats = vec![None; self.widths.len()];
        let mut read = |value: VReg, kind| {
            let seen = &mut floats[value.index()];
            if kind == ReadKind::Other || seen.is_none() {
                *seen = Some(kind);
            }
        };
        for block in &self.blocks {
            for &id in &block.instructions {
                let inst = self.instructions[id];
                let kind = if matches!(inst.opcode, Opcode::Float | Opcode::FloatNotAbove) {
                    ReadKind::Float
                } else {
                    ReadKind::Other
                };
                for &operand in &self.operands[inst.operands.range()] {
                    read(operand, kind);
                }
            }
            let mut edge = |range: Range| {
                for &operand in &self.operands[range.range()] {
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
        for inst in &mut self.instructions {
            if inst.opcode == Opcode::Constant
                && let Some(result) = inst.result
                && floats[result.index()] == Some(ReadKind::Float)
            {
                inst.opcode = Opcode::FloatConstant;
            }
        }
        self.hoist_float_constants();
    }

    /// Keeping one of the many vector registers live across the loops saves
    /// an instruction on each iteration.
    fn hoist_float_constants(&mut self) {
        let mut kept = rustc_hash::FxHashMap::<(BlockId, u64), VReg>::default();
        let mut renamed = rustc_hash::FxHashMap::<VReg, VReg>::default();
        for at in 0..self.blocks.len() {
            let block = BlockId::at(at);
            let Some(preheader) = self.preheaders.get(at).copied().flatten() else {
                continue;
            };
            let mut stays = Vec::with_capacity(self.blocks[block].instructions.len());
            for id in std::mem::take(&mut self.blocks[block].instructions) {
                let inst = self.instructions[id];
                match (inst.opcode, inst.immediate, inst.result) {
                    (Opcode::FloatConstant, Immediate::Integer(number), Some(result)) => {
                        if let Some(&hoisted) = kept.get(&(preheader, number)) {
                            renamed.insert(result, hoisted);
                        } else {
                            kept.insert((preheader, number), result);
                            self.blocks[preheader].instructions.insert(0, id);
                        }
                    }
                    _ => stays.push(id),
                }
            }
            self.blocks[block].instructions = stays;
        }
        if renamed.is_empty() {
            return;
        }
        for operand in &mut self.operands {
            if let Some(&hoisted) = renamed.get(operand) {
                *operand = hoisted;
            }
        }
        self.renumber();
    }

    fn renumber(&mut self) {
        let old = std::mem::take(&mut self.instructions);
        let mut instructions: Pool<InstId, Inst> = Pool::default();
        for block in &mut self.blocks {
            block.instructions = block
                .instructions
                .iter()
                .map(|&inst| instructions.push(old[inst]))
                .collect();
        }
        self.instructions = instructions;
    }

    fn block(&mut self, owner: Owner, params: &[ValueId]) -> BlockId {
        let block = BlockId::at(self.blocks.len());
        for &param in params {
            self.definitions.insert(vreg(param), (block, None));
        }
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

    /// Forwarding a conversion that changes no bit avoids copying a register
    /// where the converted value stays live past it.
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
        self.emit_vregs(block, opcode, result.map(vreg), &operands, immediate);
    }

    fn emit_vregs(
        &mut self,
        block: BlockId,
        opcode: Opcode,
        result: Option<VReg>,
        operands: &[VReg],
        immediate: Immediate,
    ) {
        let operands = append(&mut self.operands, operands);
        let id = self.instructions.push(Inst {
            opcode,
            result,
            operands,
            immediate,
        });
        self.blocks[block].instructions.push(id);
        if let Some(result) = result {
            self.definitions.insert(result, (block, Some(id)));
        }
    }

    /// One instruction addresses a base and an index but no further offset,
    /// so the base plus the offset is computed once, where the base is
    /// defined. In a loop over a list, that puts the sum before the loop.
    fn offset_base(&mut self, base: ValueId, offset: Offset) -> (VReg, Offset) {
        let base = self.vreg(base);
        let bytes = match offset {
            Offset::Bytes(bytes) => Some(bytes),
            Offset::Words(words) => words.checked_mul(8),
        };
        let Some(bytes) = bytes.filter(|&bytes| bytes != 0) else {
            return (base, offset);
        };
        if let Some(&sum) = self.offset_bases.get(&(base, bytes)) {
            return (sum, Offset::Bytes(0));
        }
        let Some(&(block, after)) = self.definitions.get(&base) else {
            return (base, offset);
        };
        let sum = VReg::at(self.widths.len());
        self.widths.push(WORD_BITS);
        let operands = append(&mut self.operands, &[base]);
        let id = self.instructions.push(Inst {
            opcode: Opcode::AddOffset,
            result: Some(sum),
            operands,
            immediate: Immediate::Integer(u64::from(bytes.cast_unsigned())),
        });
        self.insertions.push(Insertion {
            block,
            after,
            inst: id,
        });
        self.definitions.insert(sum, (block, Some(id)));
        self.offset_bases.insert((base, bytes), sum);
        (sum, Offset::Bytes(0))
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
        self.set_preheader(block, flow.preheader);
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
                    return Err(
                        "aarch64 selection received an arbitrary-precision constant".to_owned()
                    );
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
                    return Err("aarch64 selection received an abstract cell operation".to_owned());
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
                    // A monus whose left operand is never less than its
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
                    // A monus is computed at the wider operand's width. At
                    // the left operand's width alone, it would subtract only
                    // the low bits of a wider right operand.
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
                    let (base, offset) = match index {
                        Some(_) => self.offset_base(base, offset),
                        None => (self.vreg(base), offset),
                    };
                    let operands: Vec<VReg> = std::iter::once(base)
                        .chain(index.map(|index| self.vreg(index)))
                        .collect();
                    self.emit_vregs(
                        block,
                        Opcode::Load,
                        results.first().copied().map(vreg),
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
                    // The value stays second, where a store operand may be a
                    // float register. An index goes after it.
                    let AddressParts { base, index, scale } = self.indexed.address(address);
                    let (base, offset) = match index {
                        Some(_) => self.offset_base(base, offset),
                        None => (self.vreg(base), offset),
                    };
                    let operands: Vec<VReg> = [base, self.vreg(value)]
                        .into_iter()
                        .chain(index.map(|index| self.vreg(index)))
                        .collect();
                    self.emit_vregs(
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
                    // An enclosing comparison has already bounded the value
                    // below what the conversion keeps, so the conversion
                    // loses nothing and needs no width.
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
                        by: u8::try_from(by).map_err(|_| "aarch64 shift distance exceeds 255")?,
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
                    let opcode = if let Some(symbol) = callee.external() {
                        match source.name(symbol) {
                            "write!" => Opcode::Write,
                            "write_fd!" => Opcode::WriteFd,
                            "read_fd!" => Opcode::ReadFd,
                            "open_at!" => Opcode::OpenAt,
                            "fd_close!" => Opcode::CloseFd,
                            "random!" => Opcode::Random,
                            "clock_sleep!" => Opcode::Sleep,
                            "clock_now!" => Opcode::Clock,
                            "exit!" => Opcode::Exit,
                            "grow" => Opcode::Grow,
                            "read_byte!" => Opcode::ReadByte,
                            "epoll_ctl!" => Opcode::PollerChange,
                            "epoll_wait!" => Opcode::PollerWait,
                            // Passing a descriptor to a poller returns it
                            // unchanged.
                            "stream_held!" | "listener_held!" => Opcode::Convert,
                            other if let Some(number) = syscall_number(other) => {
                                self.emit(
                                    block,
                                    Opcode::Syscall,
                                    results.first().copied(),
                                    source.values(args),
                                    Immediate::Integer(number),
                                );
                                continue;
                            }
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
                                    return Err(format!(
                                        "aarch64 has no selected call for `{other}`"
                                    ));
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
                            Immediate::None,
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
                        return Err("aarch64 if-arm parameters have no incoming values".to_owned());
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
                    self.set_preheader(join, flow.preheader);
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
                            preheader: flow.preheader.or(Some(block)),
                        },
                    )?;
                    self.set_preheader(exit, flow.preheader);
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
                    .ok_or_else(|| "aarch64 yield has no selected join".to_owned())?;
                let args = self.edge_args(values);
                self.terminate(block, Terminator::Jump { target, args });
            }
            Exit::Continue => {
                let target = flow
                    .repeat
                    .ok_or_else(|| "aarch64 continue has no selected loop".to_owned())?;
                let args = self.edge_args(values);
                self.terminate(block, Terminator::Jump { target, args });
            }
            Exit::Break => {
                let target = flow
                    .exit
                    .ok_or_else(|| "aarch64 break has no selected loop".to_owned())?;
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

/// Call areas must fit a signed `AArch64` stack displacement.
///
/// Frame layout later checks the outgoing area, spills and saved registers
/// combined.
fn stack_slot(slot: usize) -> Result<Immediate, String> {
    let slot = u32::try_from(slot).map_err(|_| "aarch64 call area is too large")?;
    if slot >= i32::MAX.cast_unsigned() / 8 {
        return Err("aarch64 call area is too large".to_owned());
    }
    Ok(Immediate::Slot(slot))
}

fn append<T: Clone>(pool: &mut Vec<T>, values: &[T]) -> Range {
    let range = Range::of(pool.len(), values.len());
    pool.extend_from_slice(values);
    range
}

/// Darwin system call numbers, for routines whose arguments and results
/// match the kernel's.
///
/// The poller is `kqueue`, which takes no arguments, so the flags that
/// Linux's poller takes are not read.
fn syscall_number(name: &str) -> Option<u64> {
    Some(match name {
        "socket_open!" => 97,
        "socket_accept!" => 30,
        "bind!" => 104,
        "setsockopt!" => 105,
        "socket_listen!" => 106,
        "fd_control!" => 92,
        "sendto!" => 133,
        "socket_close!" | "listener_close!" | "poller_close!" => 6,
        "poller_open!" => 362,
        "sigaction!" => 46,
        _ => return None,
    })
}
