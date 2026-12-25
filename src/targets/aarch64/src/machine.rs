//! The `AArch64` instructions that lowering writes, before they are encoded.
//!
//! Registers are physical ones by now. Labels and the addresses of data are
//! still symbolic until [`crate::encode`] places the code.

use barb::float::Format;
use faun_machine::ir::{DataId, FunctionId};
use faun_machine::targets::code::Code;
use faun_machine::targets::jumps::{self, Flow, Transfer};

pub(crate) use faun_machine::targets::code::Label;

/// A general or vector register, the stack pointer or the zero register.
///
/// The zero register reads as zero and discards writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Reg(u8);

impl Reg {
    pub(crate) const SP: Self = Self(31);
    pub(crate) const ZR: Self = Self(64);
    /// `bl` writes the return address to this register.
    pub(crate) const LR: Self = Self(30);

    pub(crate) const fn x(number: u8) -> Self {
        assert!(number < 31);
        Self(number)
    }

    pub(crate) const fn v(number: u8) -> Self {
        assert!(number < 32);
        Self(32 + number)
    }

    pub(crate) const fn is_vector(self) -> bool {
        self.0 >= 32 && self.0 < 64
    }

    /// Returns the register's number in an instruction. Number 31 is the stack
    /// pointer in some instructions and the zero register in others.
    pub(crate) fn code(self) -> u32 {
        u32::from(match self.0 {
            64 => 31,
            n if n >= 32 => n - 32,
            n => n,
        })
    }
}

impl faun_regalloc::Register for Reg {
    fn number(self) -> u8 {
        debug_assert!(
            self.0 < 64,
            "only general and vector registers are allocated"
        );
        self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Cond {
    Eq = 0,
    Ne = 1,
    Hs = 2,
    Lo = 3,
    Mi = 4,
    Pl = 5,
    Vs = 6,
    Vc = 7,
    Hi = 8,
    Ls = 9,
    Ge = 10,
    Lt = 11,
    Gt = 12,
    Le = 13,
}

impl Cond {
    pub(crate) const fn invert(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Hs => Self::Lo,
            Self::Lo => Self::Hs,
            Self::Mi => Self::Pl,
            Self::Pl => Self::Mi,
            Self::Vs => Self::Vc,
            Self::Vc => Self::Vs,
            Self::Hi => Self::Ls,
            Self::Ls => Self::Hi,
            Self::Ge => Self::Lt,
            Self::Lt => Self::Ge,
            Self::Gt => Self::Le,
            Self::Le => Self::Gt,
        }
    }

    #[expect(clippy::as_conversions, reason = "the discriminant is the encoding")]
    pub(crate) const fn code(self) -> u32 {
        self as u32
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Alu {
    Add,
    Sub,
    Subs,
    And,
    Ands,
    Orr,
    Eor,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum AddOp {
    Add,
    Adds,
    Sub,
    Subs,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ImmediateShift {
    None,
    Twelve,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BitfieldKind {
    Unsigned,
    Signed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ProductOp {
    Add,
    Subtract,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ShiftKind {
    Lsl,
    Lsr,
    Asr,
    Ror,
}

impl ShiftKind {
    pub(crate) const fn code(self) -> u32 {
        match self {
            Self::Lsl => 0,
            Self::Lsr => 1,
            Self::Asr => 2,
            Self::Ror => 3,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RegisterWidth {
    Low32,
    Word,
}

impl RegisterWidth {
    pub(crate) const fn for_bits(bits: u16) -> Self {
        if bits > 32 { Self::Word } else { Self::Low32 }
    }

    pub(crate) const fn size_bit(self) -> u32 {
        match self {
            Self::Low32 => 0,
            Self::Word => 1,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MemWidth {
    B8,
    B16,
    B32,
    B64,
}

impl MemWidth {
    pub(crate) const fn log2(self) -> u8 {
        match self {
            Self::B8 => 0,
            Self::B16 => 1,
            Self::B32 => 2,
            Self::B64 => 3,
        }
    }

    pub(crate) const fn bytes(self) -> i64 {
        1 << self.log2()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FloatOp {
    Add,
    Sub,
    Mul,
    Div,
    Sqrt,
    /// `fneg`, which flips only the sign bit, even of a NaN.
    Negate,
    /// `fabs`, which clears only the sign bit, even of a NaN.
    Absolute,
    /// `fmadd`: `left * right + addend`, rounded once.
    MulAdd {
        addend: Reg,
    },
    /// `fnmsub`: `left * right - subtrahend`, rounded once.
    MulSub {
        subtrahend: Reg,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IndexScale {
    Bytes,
    AccessWidth,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SelectOp {
    Copy,
    IncrementRight,
    /// `csneg`.
    NegateRight,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ZeroTest {
    Zero,
    Nonzero,
}

impl ZeroTest {
    pub(crate) const fn invert(self) -> Self {
        match self {
            Self::Zero => Self::Nonzero,
            Self::Nonzero => Self::Zero,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Address {
    Offset(Reg, i64),
    Indexed {
        base: Reg,
        index: Reg,
        scale: IndexScale,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Inst {
    /// Each register may be a general or a vector register.
    Move {
        dst: Reg,
        src: Reg,
    },
    MoveImm {
        dst: Reg,
        value: u64,
        width: RegisterWidth,
    },
    Alu {
        op: Alu,
        dst: Reg,
        left: Reg,
        right: Reg,
        shift: ShiftKind,
        by: u8,
        width: RegisterWidth,
    },
    /// `dst` and `left` may be the stack pointer.
    AddImm {
        dst: Reg,
        left: Reg,
        immediate: AddImmediate,
        op: AddOp,
        width: RegisterWidth,
    },
    /// `imm` is a bitmask immediate, and `op` is `And`, `Ands`, `Orr` or `Eor`.
    LogicImm {
        op: Alu,
        dst: Reg,
        left: Reg,
        imm: u64,
        width: RegisterWidth,
    },
    /// Encoded as `ubfm` or `sbfm`, which shifts and extensions also use.
    Bitfield {
        kind: BitfieldKind,
        dst: Reg,
        src: Reg,
        immr: u8,
        imms: u8,
        width: RegisterWidth,
    },
    /// Encoded as `extr`, which rotates when `high` and `low` are the same.
    Extract {
        dst: Reg,
        high: Reg,
        low: Reg,
        lsb: u8,
        width: RegisterWidth,
    },
    ShiftReg {
        kind: ShiftKind,
        dst: Reg,
        src: Reg,
        by: Reg,
        width: RegisterWidth,
    },
    /// `dst = add ± left * right`.
    MulAdd {
        dst: Reg,
        left: Reg,
        right: Reg,
        add: Reg,
        op: ProductOp,
        width: RegisterWidth,
    },
    UMulHigh {
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    UDiv {
        dst: Reg,
        left: Reg,
        right: Reg,
        width: RegisterWidth,
    },
    Clz {
        dst: Reg,
        src: Reg,
        width: RegisterWidth,
    },
    Rbit {
        dst: Reg,
        src: Reg,
        width: RegisterWidth,
    },
    /// Reverses the bytes in the lowest `bits` of `src`, which has no bits set
    /// above them.
    SwapBytes {
        dst: Reg,
        src: Reg,
        bits: u16,
    },
    /// `csel`, `csinc` or `csneg`. If `cond` holds, `dst` is `left`. Otherwise
    /// `dst` is `right`, changed as `op` says.
    Select {
        dst: Reg,
        left: Reg,
        right: Reg,
        cond: Cond,
        op: SelectOp,
        width: RegisterWidth,
    },
    Load {
        width: MemWidth,
        dst: Reg,
        address: Address,
    },
    Store {
        width: MemWidth,
        src: Reg,
        address: Address,
    },
    /// `ldp`. As in `StorePair`, `offset` is from the stack pointer.
    LoadPair {
        first: Reg,
        second: Reg,
        offset: i32,
    },
    StorePair {
        first: Reg,
        second: Reg,
        offset: i32,
    },
    /// Encoded as `adrp` and `add`.
    DataAddress {
        dst: Reg,
        data: DataId,
    },
    Float {
        op: FloatOp,
        format: Format,
        dst: Reg,
        left: Reg,
        right: Reg,
    },
    FloatCompare {
        format: Format,
        left: Reg,
        right: Reg,
    },
    PopCount {
        dst: Reg,
        src: Reg,
        scratch: Reg,
        width: RegisterWidth,
    },
    Svc,
    Raw(u32),
    /// Loads 64 bits from a pool that follows the code. `dst` may be a vector
    /// register.
    LoadLiteral {
        dst: Reg,
        value: u64,
    },
    /// Encoded as `adr`, so `target` must be within a megabyte.
    Adr {
        dst: Reg,
        target: Label,
    },
    Call {
        target: Label,
    },
    Return,
    Jump {
        target: Label,
    },
    JumpIf {
        cond: Cond,
        target: Label,
    },
    /// Encoded as `cbz` or `cbnz`.
    JumpZero {
        reg: Reg,
        test: ZeroTest,
        width: RegisterWidth,
        target: Label,
    },
    /// Encoded as `tbz` or `tbnz`.
    TestBit {
        reg: Reg,
        bit: u8,
        test: ZeroTest,
        target: Label,
    },
}

impl Transfer for Inst {
    fn flow(&self) -> Flow {
        match *self {
            Self::Jump { target } => Flow::Jump(target),
            Self::JumpIf { target, .. }
            | Self::JumpZero { target, .. }
            | Self::TestBit { target, .. } => Flow::Branch(target),
            Self::Call { target } | Self::Adr { target, .. } => Flow::Names(target),
            Self::Return => Flow::Leaves,
            _ => Flow::Next,
        }
    }

    fn retarget(&mut self, label: Label) {
        if let Self::Jump { target }
        | Self::JumpIf { target, .. }
        | Self::JumpZero { target, .. }
        | Self::TestBit { target, .. } = self
        {
            *target = label;
        }
    }

    fn invert(&mut self) {
        match self {
            Self::JumpIf { cond, .. } => *cond = cond.invert(),
            Self::JumpZero { test, .. } | Self::TestBit { test, .. } => *test = test.invert(),
            _ => {}
        }
    }
}

#[derive(Debug)]
pub(crate) struct FunctionLabel {
    pub(crate) function: FunctionId,
    pub(crate) label: Label,
}

#[derive(Debug)]
pub(crate) struct Allocated {
    pub(crate) code: Code<Inst>,
    /// Each label is bound to the start of its function's code. The symbol
    /// table uses these.
    pub(crate) functions: Vec<FunctionLabel>,
}

impl Allocated {
    pub(crate) fn instructions(&self) -> &[Inst] {
        self.code.insts()
    }

    pub(crate) fn label_position(&self, label: Label) -> usize {
        self.code.position(label).expect("every label is bound")
    }
}

#[derive(Debug, Default)]
pub(crate) struct Builder {
    pub(crate) code: Code<Inst>,
    functions: Vec<FunctionLabel>,
}

/// The scratch register for an address that one instruction can't reach.
pub(crate) const ADDRESS_SCRATCH: Reg = Reg::x(17);

impl Builder {
    pub(crate) fn label(&mut self) -> Label {
        self.code.label()
    }

    pub(crate) fn bind(&mut self, label: Label) {
        self.code.bind(label);
    }

    pub(crate) fn starts(&mut self, function: FunctionId, label: Label) {
        self.functions.push(FunctionLabel { function, label });
    }

    pub(crate) fn finish(self) -> Result<Allocated, String> {
        if let Some((label, _)) = self.code.labels().find(|(_, position)| position.is_none()) {
            return Err(format!("aarch64 label l{} is not bound", label.index()));
        }
        let mut code = self.code;
        let entered: Vec<Label> = self
            .functions
            .iter()
            .map(|function| function.label)
            .collect();
        jumps::thread(&mut code, &entered);
        Ok(Allocated {
            code,
            functions: self.functions,
        })
    }

    pub(crate) fn push(&mut self, inst: Inst) {
        self.code.push(inst);
    }

    pub(crate) fn last(&self) -> Option<Inst> {
        let len = self.code.insts().len();
        if self.code.labelled_from(len) {
            return None;
        }
        self.code.insts().last().copied()
    }

    pub(crate) fn mov(&mut self, dst: Reg, src: Reg) {
        if dst != src {
            self.push(Inst::Move { dst, src });
        }
    }

    pub(crate) fn mov_imm(&mut self, dst: Reg, value: u64) {
        if dst.is_vector() {
            if value == 0 {
                self.push(Inst::Move { dst, src: Reg::ZR });
            } else if let Some(word) = float_immediate(value) {
                self.push(Inst::Raw(word | dst.code()));
            } else {
                self.push(Inst::LoadLiteral { dst, value });
            }
            return;
        }
        let width = if u32::try_from(value).is_ok() {
            RegisterWidth::Low32
        } else {
            RegisterWidth::Word
        };
        // One load from the pool replaces three or four `movz` and `movk`.
        if crate::encode::immediate_words(value, width) > 2 {
            self.push(Inst::LoadLiteral { dst, value });
        } else {
            self.push(Inst::MoveImm { dst, value, width });
        }
    }

    pub(crate) fn alu(&mut self, op: Alu, dst: Reg, left: Reg, right: Reg, width: RegisterWidth) {
        self.push(Inst::Alu {
            op,
            dst,
            left,
            right,
            shift: ShiftKind::Lsl,
            by: 0,
            width,
        });
    }

    #[expect(clippy::too_many_lines, reason = "one form per size of number")]
    /// Overwrites [`ADDRESS_SCRATCH`] if `value` is too large for immediates.
    pub(crate) fn add_imm(&mut self, dst: Reg, left: Reg, value: i64, width: RegisterWidth) {
        if value == 0 {
            if dst != left {
                if dst == Reg::SP || left == Reg::SP {
                    self.push(Inst::AddImm {
                        dst,
                        left,
                        immediate: AddImmediate {
                            imm: 0,
                            shift: ImmediateShift::None,
                        },
                        op: AddOp::Add,
                        width: RegisterWidth::Word,
                    });
                } else {
                    self.mov(dst, left);
                }
            }
            return;
        }
        let op = if value < 0 { AddOp::Sub } else { AddOp::Add };
        let magnitude = value.unsigned_abs();
        if let Some(immediate) = add_immediate(magnitude) {
            self.push(Inst::AddImm {
                dst,
                left,
                immediate,
                op,
                width,
            });
        } else if magnitude < 1 << 24 {
            let low = u16::try_from(magnitude & 0xFFF).expect("twelve bits");
            let high = u16::try_from(magnitude >> 12).expect("twelve bits");
            self.push(Inst::AddImm {
                dst,
                left,
                immediate: AddImmediate {
                    imm: high,
                    shift: ImmediateShift::Twelve,
                },
                op,
                width,
            });
            self.push(Inst::AddImm {
                dst,
                left: dst,
                immediate: AddImmediate {
                    imm: low,
                    shift: ImmediateShift::None,
                },
                op,
                width,
            });
        } else {
            self.mov_imm(ADDRESS_SCRATCH, magnitude);
            self.alu(
                if value < 0 { Alu::Sub } else { Alu::Add },
                dst,
                left,
                ADDRESS_SCRATCH,
                width,
            );
        }
    }

    pub(crate) fn compare(&mut self, left: Reg, right: Reg, width: RegisterWidth) {
        self.alu(Alu::Subs, Reg::ZR, left, right, width);
    }

    pub(crate) fn compare_imm(&mut self, left: Reg, value: u64, width: RegisterWidth) {
        if let Some(immediate) = add_immediate(value) {
            self.push(Inst::AddImm {
                dst: Reg::ZR,
                left,
                immediate,
                op: AddOp::Subs,
                width,
            });
        } else if let Some(immediate) = add_immediate(value.wrapping_neg() & mask(width)) {
            self.push(Inst::AddImm {
                dst: Reg::ZR,
                left,
                immediate,
                op: AddOp::Adds,
                width,
            });
        } else {
            self.mov_imm(ADDRESS_SCRATCH, value);
            self.compare(left, ADDRESS_SCRATCH, width);
        }
    }

    pub(crate) fn logic_imm(
        &mut self,
        op: Alu,
        dst: Reg,
        left: Reg,
        value: u64,
        width: RegisterWidth,
    ) {
        if logical_immediate(value, width).is_some() {
            self.push(Inst::LogicImm {
                op,
                dst,
                left,
                imm: value,
                width,
            });
        } else {
            self.mov_imm(ADDRESS_SCRATCH, value);
            self.alu(op, dst, left, ADDRESS_SCRATCH, width);
        }
    }

    pub(crate) fn shift(
        &mut self,
        kind: ShiftKind,
        dst: Reg,
        src: Reg,
        by: u8,
        width: RegisterWidth,
    ) {
        let size = if width == RegisterWidth::Word { 64 } else { 32 };
        let by = by % size;
        match kind {
            ShiftKind::Lsl => self.push(Inst::Bitfield {
                kind: BitfieldKind::Unsigned,
                dst,
                src,
                immr: (size - by) % size,
                imms: size - 1 - by,
                width,
            }),
            ShiftKind::Lsr | ShiftKind::Asr => self.push(Inst::Bitfield {
                kind: if kind == ShiftKind::Asr {
                    BitfieldKind::Signed
                } else {
                    BitfieldKind::Unsigned
                },
                dst,
                src,
                immr: by,
                imms: size - 1,
                width,
            }),
            ShiftKind::Ror => self.push(Inst::Extract {
                dst,
                high: src,
                low: src,
                lsb: by,
                width,
            }),
        }
    }

    /// Copies the lowest `bits` bits of `src` to `dst` and clears the others.
    pub(crate) fn narrow(&mut self, dst: Reg, src: Reg, bits: u16) {
        match bits {
            0 => self.mov(dst, Reg::ZR),
            64.. => self.mov(dst, src),
            32 => self.push(Inst::Alu {
                op: Alu::Orr,
                dst,
                left: Reg::ZR,
                right: src,
                shift: ShiftKind::Lsl,
                by: 0,
                width: RegisterWidth::Low32,
            }),
            _ => self.push(Inst::Bitfield {
                kind: BitfieldKind::Unsigned,
                dst,
                src,
                immr: 0,
                imms: u8::try_from(bits - 1).expect("below 64"),
                width: RegisterWidth::for_bits(bits),
            }),
        }
    }

    pub(crate) fn load(&mut self, width: MemWidth, dst: Reg, base: Reg, offset: i64) {
        let address = self.reachable(width, base, offset);
        self.push(Inst::Load {
            width,
            dst,
            address,
        });
    }

    pub(crate) fn store(&mut self, width: MemWidth, src: Reg, base: Reg, offset: i64) {
        let address = self.reachable(width, base, offset);
        self.push(Inst::Store {
            width,
            src,
            address,
        });
    }

    fn reachable(&mut self, width: MemWidth, base: Reg, offset: i64) -> Address {
        if is_offset_reachable(width, offset) {
            return Address::Offset(base, offset);
        }
        self.mov_imm(ADDRESS_SCRATCH, offset.cast_unsigned());
        Address::Indexed {
            base,
            index: ADDRESS_SCRATCH,
            scale: IndexScale::Bytes,
        }
    }

    pub(crate) fn jump(&mut self, target: Label) {
        self.push(Inst::Jump { target });
    }

    pub(crate) fn set_if(&mut self, cond: Cond, dst: Reg) {
        self.push(Inst::Select {
            dst,
            left: Reg::ZR,
            right: Reg::ZR,
            cond: cond.invert(),
            op: SelectOp::IncrementRight,
            width: RegisterWidth::Low32,
        });
    }

    pub(crate) fn svc(&mut self) {
        self.push(Inst::Svc);
    }

    pub(crate) fn data_address(&mut self, dst: Reg, data: DataId) {
        self.push(Inst::DataAddress { dst, data });
    }
}

/// Returns the `fmov` instruction that writes `value`, with its register field
/// left as zero.
///
/// The immediate has eight bits: a sign, three bits of exponent and four of
/// fraction. `value` is the bit pattern of a double, or of a single if it's
/// below 2^32. An `fmov` of a single clears the rest of the register.
fn float_immediate(value: u64) -> Option<u32> {
    let (double, exponent_bits, fraction_bits) = match u32::try_from(value) {
        Ok(_) => (false, 8, 23),
        Err(_) => (true, 11, 52),
    };
    let total = 1 + exponent_bits + fraction_bits;
    // The immediate can hold only the top four bits of the fraction.
    if value & ((1u64 << (fraction_bits - 4)) - 1) != 0 {
        return None;
    }
    let sign = (value >> (total - 1)) & 1;
    let exponent = (value >> fraction_bits) & ((1 << exponent_bits) - 1);
    let fraction = (value >> (fraction_bits - 4)) & 0xF;
    // The exponent has to be NOT(b), then b repeated, then any two bits.
    let b = (exponent >> (exponent_bits - 2)) & 1;
    let top = exponent >> (exponent_bits - 1);
    if top == b {
        return None;
    }
    let repeated = (exponent >> 2) & ((1 << (exponent_bits - 3)) - 1);
    let all_b = if b == 1 {
        (1 << (exponent_bits - 3)) - 1
    } else {
        0
    };
    if repeated != all_b {
        return None;
    }
    let cd = exponent & 3;
    let imm8 = u32::try_from((sign << 7) | (b << 6) | (cd << 4) | fraction).expect("eight bits");
    Some(0x1E20_1000 | (u32::from(double) << 22) | (imm8 << 13))
}

/// The scratch register for a copy between two places in memory, and for a
/// cycle of moves.
pub(crate) const COPY: Reg = Reg::x(16);

pub(crate) const fn mask(width: RegisterWidth) -> u64 {
    match width {
        RegisterWidth::Low32 => 0xFFFF_FFFF,
        RegisterWidth::Word => u64::MAX,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AddImmediate {
    pub(crate) imm: u16,
    pub(crate) shift: ImmediateShift,
}

/// Returns `value` as the immediate of an `add` or `sub`, if it fits. The
/// immediate has twelve bits, optionally shifted left by twelve.
pub(crate) fn add_immediate(value: u64) -> Option<AddImmediate> {
    if value < 1 << 12 {
        Some(AddImmediate {
            imm: u16::try_from(value).ok()?,
            shift: ImmediateShift::None,
        })
    } else if value.trailing_zeros() >= 12 && value < 1 << 24 {
        Some(AddImmediate {
            imm: u16::try_from(value >> 12).ok()?,
            shift: ImmediateShift::Twelve,
        })
    } else {
        None
    }
}

/// Returns whether one load or store can encode `offset`. It takes a multiple
/// of the access's size from zero up to 4095 times the size, or any offset in
/// bytes from -256 to 255.
pub(crate) fn is_offset_reachable(width: MemWidth, offset: i64) -> bool {
    let size = width.bytes();
    (offset >= 0 && offset % size == 0 && offset / size < 4096) || (-256..256).contains(&offset)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BitmaskImmediate {
    pub(crate) n: u32,
    pub(crate) immr: u32,
    pub(crate) imms: u32,
}

/// Returns `value` as a bitmask immediate, if it is one. Such a value is a
/// rotated run of ones that repeats across the register.
pub(crate) fn logical_immediate(value: u64, width: RegisterWidth) -> Option<BitmaskImmediate> {
    let value = if width == RegisterWidth::Word {
        value
    } else {
        let low = value & 0xFFFF_FFFF;
        low | (low << 32)
    };
    if value == 0 || value == u64::MAX {
        return None;
    }
    let size = element_size(value);
    let element_mask = if size == 64 {
        u64::MAX
    } else {
        (1u64 << size) - 1
    };
    let element = value & element_mask;
    let ones = element.count_ones();
    for rotation in 0..size {
        let rotated = if rotation == 0 {
            element
        } else {
            ((element >> rotation) | (element << (size - rotation))) & element_mask
        };
        if rotated == (1u64 << ones) - 1 {
            // `rotated` is `element` rotated right by `rotation`. Rotating it
            // right by a further `size - rotation` gives `element` again.
            let immr = (size - rotation) % size;
            let n = u32::from(size == 64);
            let length = ((!(size * 2 - 1)) & 0x3F) | (ones - 1);
            return Some(BitmaskImmediate {
                n,
                immr,
                imms: length & 0x3F,
            });
        }
    }
    None
}

const fn element_size(value: u64) -> u32 {
    let mut size = 64u32;
    while size > 2 {
        let half = size / 2;
        let mask = (1u64 << half) - 1;
        if (value & mask) != ((value >> half) & mask) {
            break;
        }
        size = half;
    }
    size
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn float_immediates() {
        // fmov d0, #1.0; fmov d0, #0.5; fmov s0, #1.0; fmov d0, #-2.0
        assert_eq!(float_immediate(1.0f64.to_bits()), Some(0x1E6E_1000));
        assert_eq!(float_immediate(0.5f64.to_bits()), Some(0x1E6C_1000));
        assert_eq!(
            float_immediate(u64::from(1.0f32.to_bits())),
            Some(0x1E2E_1000)
        );
        assert_eq!(float_immediate((-2.0f64).to_bits()), Some(0x1E70_1000));
        assert_eq!(float_immediate(0.1f64.to_bits()), None);
    }

    #[test]
    fn bitmask_immediates() {
        assert_eq!(
            logical_immediate(0xFF, RegisterWidth::Word),
            Some(BitmaskImmediate {
                n: 1,
                immr: 0,
                imms: 7
            })
        );
        assert_eq!(
            logical_immediate(0xFF, RegisterWidth::Low32),
            Some(BitmaskImmediate {
                n: 0,
                immr: 0,
                imms: 7
            })
        );
        assert_eq!(
            logical_immediate(0x5555_5555_5555_5555, RegisterWidth::Word),
            Some(BitmaskImmediate {
                n: 0,
                immr: 0,
                imms: 0x3C
            })
        );
        assert_eq!(
            logical_immediate(0x8000_0000_0000_0000, RegisterWidth::Word),
            Some(BitmaskImmediate {
                n: 1,
                immr: 1,
                imms: 0
            })
        );
        assert_eq!(logical_immediate(0x1234, RegisterWidth::Word), None);
    }
}
