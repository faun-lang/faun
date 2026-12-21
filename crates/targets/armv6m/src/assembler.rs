//! `ARMv6-M` Thumb instructions and their layout in memory.
//!
//! Enter at [`Assembler`]. Branches start short and grow until each reaches
//! its target. A number no instruction encodes is loaded from a pool of
//! literals placed after an unconditional branch, within 1020 bytes of the
//! load.

use faun_machine::targets::bytes::Bytes;
use faun_machine::targets::code::{Code, Label};
use faun_regalloc::Register;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Reg(u8);

impl Reg {
    /// Only these reach every instruction.
    ///
    /// # Panics
    /// If `number` is not below eight.
    pub(crate) const fn low(number: u8) -> Self {
        assert!(number < 8, "a low register");
        Self(number)
    }

    fn bits(self) -> u16 {
        u16::from(self.0)
    }
}

impl Register for Reg {
    fn number(self) -> u8 {
        self.0
    }
}

/// The allocator never assigns this register, so any instruction sequence
/// may overwrite it.
pub(crate) const SCRATCH: Reg = Reg::low(7);
/// This holds [`Reg::low`]'s value while a frame too large for one
/// instruction is addressed.
pub(crate) const HIGH_SCRATCH: Reg = Reg(12);
pub(crate) const STACK: Reg = Reg(13);
/// Where a call leaves the address it returns to.
pub(crate) const LINK: Reg = Reg(14);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Section {
    Data,
    Globals,
    /// The initial bytes of the globals, in flash.
    GlobalsImage,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Literal {
    Number(u32),
    Address {
        section: Section,
        offset: u32,
    },
    /// The target chooses these two once it knows what the stack and the
    /// globals take.
    HeapStart,
    HeapBytes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Cond {
    Equal,
    NotEqual,
    /// An unsigned comparison's carry is set if the left is not below.
    NotBelow,
    Below,
}

impl Cond {
    pub(crate) const fn invert(self) -> Self {
        match self {
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
            Self::NotBelow => Self::Below,
            Self::Below => Self::NotBelow,
        }
    }
}

/// Every one reads and writes its destination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Alu {
    And,
    Xor,
    ShiftUp,
    ShiftDown,
    AddCarry,
    SubtractCarry,
    /// Writes zero minus the source.
    Negate,
    Compare,
    Or,
    Multiply,
    ClearBits,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sum {
    Add,
    Subtract,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Access {
    Load,
    Store,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Size {
    Byte,
    Half,
    Word,
}

impl Size {
    pub(crate) const fn bytes(self) -> u32 {
        match self {
            Self::Byte => 1,
            Self::Half => 2,
            Self::Word => 4,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Inst {
    MoveNumber {
        dst: Reg,
        number: u8,
    },
    /// Leaves the flags alone, so a move may separate a comparison from its
    /// branch.
    Move {
        dst: Reg,
        src: Reg,
    },
    LoadLiteral {
        dst: Reg,
        literal: Literal,
    },
    Sum {
        op: Sum,
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    /// `number` is below eight.
    SumSmall {
        op: Sum,
        dst: Reg,
        left: Reg,
        number: u8,
    },
    SumNumber {
        op: Sum,
        reg: Reg,
        number: u8,
    },
    CompareNumber {
        reg: Reg,
        number: u8,
    },
    Alu {
        op: Alu,
        dst: Reg,
        src: Reg,
    },
    /// `by` is from 1 to 31.
    ShiftUp {
        dst: Reg,
        src: Reg,
        by: u8,
    },
    ShiftDown {
        dst: Reg,
        src: Reg,
        by: u8,
    },
    /// Zero-extends the low byte or half.
    Extend {
        dst: Reg,
        src: Reg,
        size: Size,
    },
    /// `offset` is a multiple of `size` below 32 times `size`.
    Memory {
        access: Access,
        size: Size,
        reg: Reg,
        base: Reg,
        offset: u32,
    },
    MemoryIndexed {
        access: Access,
        size: Size,
        reg: Reg,
        base: Reg,
        index: Reg,
    },
    /// `offset` is a multiple of four up to 1020.
    StackMemory {
        access: Access,
        reg: Reg,
        offset: u32,
    },
    /// `dst` is low, and `offset` a multiple of four up to 1020.
    StackAddress {
        dst: Reg,
        offset: u32,
    },
    /// `bytes` is a multiple of four up to 508.
    MoveStack {
        op: Sum,
        bytes: u32,
    },
    /// Adds without touching the flags. Either register may be high.
    AddAny {
        dst: Reg,
        src: Reg,
    },
    /// The link register is always pushed with `regs`.
    Push {
        regs: LowRegs,
    },
    /// Returns, since the saved link register is popped to the program
    /// counter.
    PopReturn {
        regs: LowRegs,
    },
    PushWithoutLink {
        regs: LowRegs,
    },
    Pop {
        regs: LowRegs,
    },
    Return,
    Jump {
        target: Label,
    },
    JumpIf {
        cond: Cond,
        target: Label,
    },
    Call {
        target: Label,
    },
    /// Finishes every store before the next instruction.
    SyncBarrier,
    /// Keeps a pending interrupt from running its handler.
    MaskInterrupts,
    /// Stops the processor until an interrupt is pending, masked or not.
    WaitForInterrupt,
    Pool {
        literals: Vec<Literal>,
        entered: PoolEntry,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PoolEntry {
    /// Execution never reaches the pool.
    Never,
    /// The pool starts with a branch past itself.
    Skipped,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct LowRegs(u8);

impl LowRegs {
    pub(crate) fn of(regs: &[Reg]) -> Self {
        Self(regs.iter().fold(0, |set, reg| set | 1 << reg.0))
    }

    pub(crate) const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

/// How far a branch is encoded to reach. Each is longer than the last.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reach {
    /// 256 bytes for a conditional branch and 2 KiB for a jump.
    Near,
    /// A conditional branch over a 2 KiB jump.
    Middle,
    /// Through a register, anywhere.
    Far,
}

const FAR_JUMP_BYTES: usize = 10;
const LONGEST_BRANCH_BYTES: usize = 2 + FAR_JUMP_BYTES;
const LITERAL_REACH: usize = 1020;
/// A pool this far from its first load is worth writing at the next place
/// execution does not reach.
const LITERAL_PATIENCE: usize = 400;

#[derive(Debug, Default)]
pub(crate) struct Assembler {
    code: Code<Inst>,
}

#[derive(Debug)]
pub(crate) struct Laid {
    code: Code<Inst>,
    reaches: Vec<Reach>,
    offsets: Vec<usize>,
}

impl Assembler {
    pub(crate) fn label(&mut self) -> Label {
        self.code.label()
    }

    pub(crate) fn bind(&mut self, label: Label) {
        self.code.bind(label);
    }

    pub(crate) fn push(&mut self, inst: Inst) {
        self.code.push(inst);
    }

    /// Whether any instruction loads `literal`.
    pub(crate) fn loads(&self, literal: Literal) -> bool {
        self.code.insts().iter().any(|inst| match inst {
            Inst::LoadLiteral {
                literal: loaded, ..
            } => *loaded == literal,
            Inst::Pool { literals, .. } => literals.contains(&literal),
            _ => false,
        })
    }

    pub(crate) fn number(&mut self, dst: Reg, number: u32) {
        if let Ok(number) = u8::try_from(number) {
            self.push(Inst::MoveNumber { dst, number });
            return;
        }
        let up = number.trailing_zeros();
        match (u8::try_from(number >> up), u8::try_from(up)) {
            (Ok(number), Ok(by)) => {
                self.push(Inst::MoveNumber { dst, number });
                self.push(Inst::ShiftUp { dst, src: dst, by });
            }
            _ => self.literal(dst, Literal::Number(number)),
        }
    }

    /// Unlike [`Self::number`], this leaves the flags alone.
    pub(crate) fn literal(&mut self, dst: Reg, literal: Literal) {
        self.push(Inst::LoadLiteral { dst, literal });
    }

    pub(crate) fn mov(&mut self, dst: Reg, src: Reg) {
        if dst != src {
            self.push(Inst::Move { dst, src });
        }
    }

    pub(crate) fn alu(&mut self, op: Alu, dst: Reg, src: Reg) {
        self.push(Inst::Alu { op, dst, src });
    }

    /// `entered` are the labels reached from outside the code.
    ///
    /// # Panics
    /// If a label something jumps to was never bound.
    pub(crate) fn lay_out(mut self, entered: &[Label]) -> Laid {
        while tidy_jumps(&mut self.code, entered) {}
        place_pools(&mut self.code);
        let mut reaches = vec![Reach::Near; self.code.insts().len()];
        loop {
            let offsets = offsets(self.code.insts(), &reaches);
            let mut changed = false;
            for (at, inst) in self.code.insts().iter().enumerate() {
                let needed = reach_of(&self.code, inst, &offsets, at);
                if rank(needed) > rank(reaches[at]) {
                    reaches[at] = needed;
                    changed = true;
                }
            }
            if !changed {
                return Laid {
                    code: self.code,
                    reaches,
                    offsets,
                };
            }
        }
    }
}

/// Removes what jumps make needless, and returns whether anything changed.
fn tidy_jumps(code: &mut Code<Inst>, entered: &[Label]) -> bool {
    let mut insts = code.insts().to_vec();
    for inst in &mut insts {
        if let Inst::Jump { target } | Inst::JumpIf { target, .. } = inst {
            *target = final_target(code, *target);
        }
    }
    let mut reached = vec![false; insts.len() + 1];
    let targets = insts
        .iter()
        .filter_map(target)
        .chain(entered.iter().copied());
    for label in targets {
        reached[position(code, label)] = true;
    }
    let mut kept = vec![true; insts.len()];
    let mut live = true;
    for at in 0..insts.len() {
        live |= reached[at];
        kept[at] = live;
        if !live {
            continue;
        }
        match (insts[at].clone(), insts.get(at + 1).cloned()) {
            (Inst::Jump { target }, _) if position(code, target) == at + 1 => kept[at] = false,
            (Inst::JumpIf { cond, target }, Some(Inst::Jump { target: other }))
                if position(code, target) == at + 2 && !reached[at + 1] =>
            {
                kept[at] = false;
                insts[at + 1] = Inst::JumpIf {
                    cond: cond.invert(),
                    target: other,
                };
            }
            (inst, _) => live = !ends_path(&inst),
        }
    }
    let changed = insts != code.insts() || kept.contains(&false);
    code.insts_mut().clone_from_slice(&insts);
    code.keep(&kept);
    changed
}

const fn target(inst: &Inst) -> Option<Label> {
    match *inst {
        Inst::Jump { target } | Inst::JumpIf { target, .. } | Inst::Call { target } => Some(target),
        _ => None,
    }
}

/// A chain this long is a loop of jumps, which is already as short as it
/// can be.
const LONGEST_CHAIN: usize = 16;

fn final_target(code: &Code<Inst>, label: Label) -> Label {
    let mut at = label;
    for _ in 0..LONGEST_CHAIN {
        match code.insts().get(position(code, at)) {
            Some(&Inst::Jump { target }) if position(code, target) != position(code, at) => {
                at = target;
            }
            _ => return at,
        }
    }
    label
}

const fn rank(reach: Reach) -> u8 {
    match reach {
        Reach::Near => 0,
        Reach::Middle => 1,
        Reach::Far => 2,
    }
}

fn reach_of(code: &Code<Inst>, inst: &Inst, offsets: &[usize], at: usize) -> Reach {
    let (target, near) = match *inst {
        Inst::Jump { target } => (target, 2046),
        Inst::JumpIf { target, .. } => (target, 254),
        _ => return Reach::Near,
    };
    let distance = distance(offsets[at], offsets[position(code, target)]);
    let within = |most: i64| (-most - 2..=most).contains(&distance);
    if within(near) {
        Reach::Near
    } else if matches!(inst, Inst::JumpIf { .. }) && within(2040) {
        Reach::Middle
    } else {
        Reach::Far
    }
}

fn position(code: &Code<Inst>, label: Label) -> usize {
    code.position(label).expect("every label is bound")
}

/// The program counter reads as four bytes past its instruction.
fn distance(from: usize, to: usize) -> i64 {
    i64::try_from(to).expect("an offset in flash") - i64::try_from(from + 4).expect("the same")
}

fn offsets(insts: &[Inst], reaches: &[Reach]) -> Vec<usize> {
    let mut offsets = Vec::with_capacity(insts.len() + 1);
    let mut offset = 0;
    for (inst, &reach) in insts.iter().zip(reaches) {
        offsets.push(offset);
        offset += length(inst, reach, offset);
    }
    offsets.push(offset);
    offsets
}

const fn length(inst: &Inst, reach: Reach, offset: usize) -> usize {
    match (inst, reach) {
        (Inst::Jump { .. }, Reach::Far) => FAR_JUMP_BYTES,
        (Inst::JumpIf { .. }, Reach::Far) => LONGEST_BRANCH_BYTES,
        (Inst::JumpIf { .. }, Reach::Middle) | (Inst::Call { .. } | Inst::SyncBarrier, _) => 4,
        (Inst::Pool { literals, entered }, _) => {
            let start = offset + pool_branch_bytes(*entered);
            start.next_multiple_of(4) - offset + 4 * literals.len()
        }
        _ => 2,
    }
}

const fn pool_branch_bytes(entered: PoolEntry) -> usize {
    match entered {
        PoolEntry::Never => 0,
        PoolEntry::Skipped => 2,
    }
}

/// Every branch is taken at its longest, so a load reaches its pool whatever
/// the branches between them become.
fn place_pools(code: &mut Code<Inst>) {
    let insts = code.insts().to_vec();
    let mut pending: Vec<Literal> = Vec::new();
    let mut waited = 0;
    let mut pools = Vec::new();
    for (at, inst) in insts.iter().enumerate() {
        if let &Inst::LoadLiteral { literal, .. } = inst
            && !pending.contains(&literal)
        {
            pending.push(literal);
        }
        if pending.is_empty() {
            continue;
        }
        waited += longest(inst);
        let last = at + 1 == insts.len();
        let unreached = ends_path(inst);
        let full = waited + 4 * pending.len() + 2 * LONGEST_BRANCH_BYTES > LITERAL_REACH;
        if last || full || (unreached && waited > LITERAL_PATIENCE) {
            let entered = if unreached {
                PoolEntry::Never
            } else {
                PoolEntry::Skipped
            };
            let literals = std::mem::take(&mut pending);
            pools.push((at, vec![inst.clone(), Inst::Pool { literals, entered }]));
            waited = 0;
        }
    }
    code.replace_all(pools);
}

const fn ends_path(inst: &Inst) -> bool {
    matches!(
        inst,
        Inst::Jump { .. } | Inst::Return | Inst::PopReturn { .. }
    )
}

const fn longest(inst: &Inst) -> usize {
    match inst {
        Inst::Jump { .. } | Inst::JumpIf { .. } => LONGEST_BRANCH_BYTES,
        Inst::Call { .. } | Inst::SyncBarrier => 4,
        _ => 2,
    }
}

impl Laid {
    pub(crate) fn size(&self) -> usize {
        self.offsets.last().copied().unwrap_or(0)
    }

    pub(crate) fn offset(&self, label: Label) -> usize {
        self.offsets[position(&self.code, label)]
    }

    /// `base` is the address the code is at, a multiple of four.
    ///
    /// # Panics
    /// If the code is not within reach of itself, which no flash is large
    /// enough for.
    pub(crate) fn encode(&self, base: u32, address: impl Fn(Literal) -> u32) -> Vec<u8> {
        let mut out = Bytes::default();
        for (at, inst) in self.code.insts().iter().enumerate() {
            assert_eq!(out.len(), self.offsets[at], "each length is as laid out");
            match inst {
                Inst::LoadLiteral { dst, literal } => out.le16(self.load(at, *dst, *literal)),
                Inst::Pool { literals, entered } => {
                    write_pool(&mut out, literals, *entered, &address);
                }
                Inst::Jump { target } => self.jump(&mut out, base, *target, self.reaches[at]),
                Inst::JumpIf { cond, target } => {
                    self.jump_if(&mut out, base, *cond, *target, self.reaches[at]);
                }
                Inst::Call { target } => {
                    let [first, second] = call(distance(out.len(), self.offset(*target)));
                    out.le16(first);
                    out.le16(second);
                }
                Inst::SyncBarrier => {
                    out.le16(0xF3BF);
                    out.le16(0x8F4F);
                }
                inst => out.le16(half_word(inst)),
            }
        }
        out.finish()
    }

    fn load(&self, at: usize, dst: Reg, literal: Literal) -> u16 {
        let (pool, literals, entered) = self.code.insts()[at..]
            .iter()
            .enumerate()
            .find_map(|(ahead, inst)| match inst {
                Inst::Pool { literals, entered } => Some((at + ahead, literals, *entered)),
                _ => None,
            })
            .expect("a pool follows every literal");
        let slot = literals
            .iter()
            .position(|&held| held == literal)
            .expect("the next pool has the literal");
        let start = (self.offsets[pool] + pool_branch_bytes(entered)).next_multiple_of(4);
        let counter = (self.offsets[at] + 4) / 4 * 4;
        let words = (start + 4 * slot - counter) / 4;
        0x4800 | dst.bits() << 8 | u16::from(u8::try_from(words).expect("a pool within reach"))
    }

    fn jump(&self, out: &mut Bytes, base: u32, target: Label, reach: Reach) {
        let to = self.offset(target);
        if reach != Reach::Far {
            out.le16(0xE000 | halves(distance(out.len(), to), 11));
            return;
        }
        let end = out.len() + FAR_JUMP_BYTES;
        // An instruction at an address two past a multiple of four reads the
        // counter rounded down, so a padding half precedes the address.
        let padded = !out.len().is_multiple_of(4);
        out.le16(0x4800 | SCRATCH.bits() << 8 | u16::from(padded));
        out.le16(0x4700 | SCRATCH.bits() << 3);
        if padded {
            out.le16(NOP);
        }
        out.le32(base + u32::try_from(to).expect("an offset in flash") + THUMB);
        if !padded {
            out.le16(NOP);
        }
        assert_eq!(out.len(), end, "a far jump has one length");
    }

    fn jump_if(&self, out: &mut Bytes, base: u32, cond: Cond, target: Label, reach: Reach) {
        if reach == Reach::Near {
            let halves = halves(distance(out.len(), self.offset(target)), 8);
            out.le16(0xD000 | condition(cond) << 8 | halves);
            return;
        }
        let skipped = if reach == Reach::Far {
            FAR_JUMP_BYTES
        } else {
            2
        };
        let over = i64::try_from(skipped).expect("a few bytes") - 2;
        out.le16(0xD000 | condition(cond.invert()) << 8 | halves(over, 8));
        self.jump(out, base, target, reach);
    }
}

const NOP: u16 = 0x46C0;
/// A branch to a register reads its lowest bit as the instruction set.
pub(crate) const THUMB: u32 = 1;

fn write_pool(
    out: &mut Bytes,
    literals: &[Literal],
    entered: PoolEntry,
    address: impl Fn(Literal) -> u32,
) {
    let start = (out.len() + pool_branch_bytes(entered)).next_multiple_of(4);
    if entered == PoolEntry::Skipped {
        out.le16(0xE000 | halves(distance(out.len(), start + 4 * literals.len()), 11));
    }
    if out.len() < start {
        out.le16(NOP);
    }
    for &literal in literals {
        out.le32(address(literal));
    }
}

const fn condition(cond: Cond) -> u16 {
    match cond {
        Cond::Equal => 0,
        Cond::NotEqual => 1,
        Cond::NotBelow => 2,
        Cond::Below => 3,
    }
}

/// Encodes a distance in bytes as a signed count of halves.
fn halves(distance: i64, bits: u32) -> u16 {
    let halves = distance / 2;
    let most = 1i64 << (bits - 1);
    assert!((-most..most).contains(&halves), "a branch within its reach");
    let mask = (1i64 << bits) - 1;
    u16::try_from(halves & mask).expect("at most eleven bits")
}

fn call(distance: i64) -> [u16; 2] {
    let offset = i32::try_from(distance).expect("a call within flash");
    assert!(offset.abs() < 1 << 24, "a call within sixteen megabytes");
    let offset = offset.cast_unsigned();
    let field = |shift: u32, bits: u32| {
        u16::try_from(offset >> shift & ((1 << bits) - 1)).expect("a masked field")
    };
    let sign = field(24, 1);
    let first = !(field(23, 1) ^ sign) & 1;
    let second = !(field(22, 1) ^ sign) & 1;
    [
        0xF000 | sign << 10 | field(12, 10),
        0xD000 | first << 13 | second << 11 | field(1, 11),
    ]
}

fn half_word(inst: &Inst) -> u16 {
    match *inst {
        Inst::MoveNumber { dst, number } => 0x2000 | dst.bits() << 8 | u16::from(number),
        Inst::Move { dst, src } => 0x4600 | any_pair(dst, src),
        Inst::AddAny { dst, src } => 0x4400 | any_pair(dst, src),
        Inst::Sum {
            op,
            dst,
            left,
            right,
        } => 0x1800 | subtracts(op) << 9 | right.bits() << 6 | pair(dst, left),
        Inst::SumSmall {
            op,
            dst,
            left,
            number,
        } => {
            assert!(number < 8, "a number of three bits");
            0x1C00 | subtracts(op) << 9 | u16::from(number) << 6 | pair(dst, left)
        }
        Inst::SumNumber { op, reg, number } => {
            0x3000 | subtracts(op) << 11 | reg.bits() << 8 | u16::from(number)
        }
        Inst::CompareNumber { reg, number } => 0x2800 | reg.bits() << 8 | u16::from(number),
        Inst::Alu { op, dst, src } => 0x4000 | alu_code(op) << 6 | pair(dst, src),
        Inst::ShiftUp { dst, src, by } => shift_distance(by) << 6 | pair(dst, src),
        Inst::ShiftDown { dst, src, by } => 0x0800 | shift_distance(by) << 6 | pair(dst, src),
        Inst::Extend { dst, src, size } => extend_code(size) | pair(dst, src),
        Inst::Push { regs } => 0xB500 | u16::from(regs.0),
        Inst::PushWithoutLink { regs } => 0xB400 | u16::from(regs.0),
        Inst::PopReturn { regs } => 0xBD00 | u16::from(regs.0),
        Inst::Pop { regs } => 0xBC00 | u16::from(regs.0),
        Inst::Return => 0x4770,
        Inst::MaskInterrupts => 0xB672,
        Inst::WaitForInterrupt => 0xBF30,
        Inst::StackAddress { dst, offset } => 0xA800 | dst.bits() << 8 | scaled(offset, 4, 255),
        ref memory => memory_half_word(memory),
    }
}

fn memory_half_word(inst: &Inst) -> u16 {
    match *inst {
        Inst::Memory {
            access,
            size,
            reg,
            base,
            offset,
        } => {
            let opcode = match size {
                Size::Byte => 0x7000,
                Size::Half => 0x8000,
                Size::Word => 0x6000,
            };
            opcode | loads(access) << 11 | scaled(offset, size.bytes(), 31) << 6 | pair(reg, base)
        }
        Inst::MemoryIndexed {
            access,
            size,
            reg,
            base,
            index,
        } => {
            let opcode = match (access, size) {
                (Access::Store, Size::Word) => 0x5000,
                (Access::Store, Size::Half) => 0x5200,
                (Access::Store, Size::Byte) => 0x5400,
                (Access::Load, Size::Word) => 0x5800,
                (Access::Load, Size::Half) => 0x5A00,
                (Access::Load, Size::Byte) => 0x5C00,
            };
            opcode | index.bits() << 6 | pair(reg, base)
        }
        Inst::StackMemory {
            access,
            reg,
            offset,
        } => 0x9000 | loads(access) << 11 | reg.bits() << 8 | scaled(offset, 4, 255),
        Inst::MoveStack { op, bytes } => 0xB000 | subtracts(op) << 7 | scaled(bytes, 4, 127),
        ref inst => unreachable!("{inst:?} is more than one half"),
    }
}

fn scaled(offset: u32, unit: u32, most: u16) -> u16 {
    assert!(offset.is_multiple_of(unit), "an offset aligned to its size");
    let units = u16::try_from(offset / unit).expect("a short offset");
    assert!(units <= most, "an offset within the instruction's reach");
    units
}

fn shift_distance(by: u8) -> u16 {
    assert!((1..32).contains(&by), "a distance of one to thirty-one");
    u16::from(by)
}

/// The two low registers of most instructions.
fn pair(dst: Reg, src: Reg) -> u16 {
    assert!(dst.0 < 8 && src.0 < 8, "two low registers");
    src.bits() << 3 | dst.bits()
}

fn any_pair(dst: Reg, src: Reg) -> u16 {
    (dst.bits() & 8) << 4 | src.bits() << 3 | dst.bits() & 7
}

const fn subtracts(op: Sum) -> u16 {
    match op {
        Sum::Add => 0,
        Sum::Subtract => 1,
    }
}

const fn loads(access: Access) -> u16 {
    match access {
        Access::Store => 0,
        Access::Load => 1,
    }
}

const fn alu_code(op: Alu) -> u16 {
    match op {
        Alu::And => 0x0,
        Alu::Xor => 0x1,
        Alu::ShiftUp => 0x2,
        Alu::ShiftDown => 0x3,
        Alu::AddCarry => 0x5,
        Alu::SubtractCarry => 0x6,
        Alu::Negate => 0x9,
        Alu::Compare => 0xA,
        Alu::Or => 0xC,
        Alu::Multiply => 0xD,
        Alu::ClearBits => 0xE,
    }
}

fn extend_code(size: Size) -> u16 {
    match size {
        Size::Byte => 0xB2C0,
        Size::Half => 0xB280,
        Size::Word => unreachable!("a word is already whole"),
    }
}

#[cfg(test)]
#[path = "assembler_tests.rs"]
mod tests;
