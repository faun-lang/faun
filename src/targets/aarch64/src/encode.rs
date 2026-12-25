//! Encodes `AArch64` instructions, and places the code, the labels and the pool
//! of 64-bit constants.
//!
//! A conditional branch or a literal load whose target is out of range takes a
//! longer form, which can push other targets out of range. The layout is
//! therefore repeated until every short form reaches, and the code is written
//! after that.

use barb::float::Format;
use faun_machine::ir::{DataId, FunctionId};
use faun_machine::targets::jumps::Transfer as _;

use crate::machine::{
    AddImmediate, AddOp, Address, Allocated, Alu, BitfieldKind, BitmaskImmediate, FloatOp,
    ImmediateShift, IndexScale, Inst, Label, MemWidth, ProductOp, Reg, RegisterWidth, SelectOp,
    ZeroTest, logical_immediate,
};

pub(crate) struct Reloc {
    pub(crate) word: usize,
    pub(crate) data: DataId,
}

pub(crate) struct FunctionStart {
    pub(crate) function: FunctionId,
    pub(crate) word: usize,
}

/// Machine code whose data addresses are not resolved yet.
pub(crate) struct Code {
    pub(crate) words: Vec<u32>,
    /// Each index is the `adrp` word of an `adrp` and `add` pair.
    pub(crate) relocs: Vec<Reloc>,
    /// Every function and the index of its first word, in order.
    pub(crate) functions: Vec<FunctionStart>,
}

const fn conditional(inst: Inst) -> Option<(Label, u32)> {
    match inst {
        Inst::TestBit { target, .. } => Some((target, 14)),
        Inst::JumpIf { target, .. } | Inst::JumpZero { target, .. } => Some((target, 19)),
        _ => None,
    }
}

fn displacement(target: usize, here: usize) -> i64 {
    i64::try_from(target).expect("a small image") - i64::try_from(here).expect("a small image")
}

fn fits(value: i64, bits: u32) -> bool {
    let limit = 1i64 << (bits - 1);
    (-limit..limit).contains(&value)
}

/// The length of an inline literal: a load, a branch over the data, eight bytes
/// of data that are aligned to eight, and one word of padding.
///
/// The padding goes before or after the data. It's always there, so the length
/// doesn't change when earlier code grows.
const INLINE_LITERAL_WORDS: usize = 5;

struct Layout {
    starts: Vec<usize>,
    expanded: Vec<bool>,
    inline_literals: Vec<bool>,
    /// The index of the literal pool's first word. The pool follows the code
    /// and is aligned to eight bytes.
    pool: usize,
}

/// The instructions whose short forms may not reach.
///
/// A conditional branch is stored with its target and the number of bits in its
/// displacement. A literal load is stored with its constant's word in the pool.
struct Reaches {
    branches: Vec<(usize, usize, u32)>,
    loads: Vec<(usize, usize)>,
}

impl Reaches {
    fn of(allocated: &Allocated, literals: &Literals) -> Self {
        let insts = allocated.instructions().iter().enumerate();
        let branches = insts
            .clone()
            .filter_map(|(at, &inst)| {
                let (target, bits) = conditional(inst)?;
                Some((at, allocated.label_position(target), bits))
            })
            .collect();
        let loads = insts
            .filter_map(|(at, &inst)| match inst {
                Inst::LoadLiteral { value, .. } => Some((at, 2 * literals.at[&value])),
                _ => None,
            })
            .collect();
        Self { branches, loads }
    }

    /// Lengthens each instruction that doesn't reach its target in this layout.
    /// Returns whether there were any.
    fn widen(&self, layout: &mut Layout) -> bool {
        let starts = &layout.starts;
        let mut changed = false;
        for &(from, to, bits) in &self.branches {
            if !layout.expanded[from] && !fits(displacement(starts[to], starts[from]), bits) {
                layout.expanded[from] = true;
                changed = true;
            }
        }
        for &(from, pooled) in &self.loads {
            let distance = displacement(layout.pool + pooled, starts[from]);
            if !layout.inline_literals[from] && !fits(distance, 19) {
                layout.inline_literals[from] = true;
                changed = true;
            }
        }
        changed
    }
}

fn layout(allocated: &Allocated, literals: &Literals) -> Layout {
    let insts = allocated.instructions();
    let sizes: Vec<_> = insts.iter().map(|&inst| words(inst).len()).collect();
    let reaches = Reaches::of(allocated, literals);
    let mut layout = Layout {
        starts: vec![0; insts.len() + 1],
        expanded: vec![false; insts.len()],
        inline_literals: vec![false; insts.len()],
        pool: 0,
    };
    // A lengthened instruction is never shortened again, even if a change in
    // the pool's alignment would let its load reach. A longer branch can move
    // the pool out of reach of an `ldr`, and an inline literal can move a
    // branch's target out of reach. So this repeats until every short
    // instruction reaches.
    loop {
        let mut word = 0;
        for (at, &length) in sizes.iter().enumerate() {
            layout.starts[at] = word;
            word += length
                + usize::from(layout.expanded[at])
                + usize::from(layout.inline_literals[at]) * (INLINE_LITERAL_WORDS - 1);
        }
        layout.starts[insts.len()] = word;
        layout.pool = word.next_multiple_of(2);
        if !reaches.widen(&mut layout) {
            return layout;
        }
    }
}

fn conditional_word(inst: Inst, offset: i64) -> Option<u32> {
    Some(match inst {
        Inst::JumpIf { cond, .. } => 0x5400_0000 | field(offset, 19, 5) | cond.code(),
        Inst::JumpZero {
            reg, test, width, ..
        } => {
            0x3400_0000
                | (width.size_bit() << 31)
                | (u32::from(test == ZeroTest::Nonzero) << 24)
                | field(offset, 19, 5)
                | reg.code()
        }
        Inst::TestBit { reg, bit, test, .. } => {
            0x3600_0000
                | (u32::from(bit >> 5) << 31)
                | (u32::from(test == ZeroTest::Nonzero) << 24)
                | (u32::from(bit & 31) << 19)
                | field(offset, 14, 5)
                | reg.code()
        }
        _ => return None,
    })
}

/// Encodes a conditional branch to a target `distance` words away. If `expand`
/// is set, the inverted condition skips an unconditional `b` to the target.
fn conditional_words(mut inst: Inst, distance: i64, expand: bool, out: &mut Vec<u32>) {
    if expand {
        inst.invert();
        out.extend(conditional_word(inst, 2));
        // The `b` is one word further on, so its displacement is one less.
        out.push(0x1400_0000 | field(distance - 1, 26, 0));
    } else {
        out.extend(conditional_word(inst, distance));
    }
}

fn literal_word(dst: Reg, delta: i64) -> u32 {
    let base = if dst.is_vector() {
        0x5C00_0000
    } else {
        0x5800_0000
    };
    base | field(delta, 19, 5) | dst.code()
}

fn literal_data(value: u64) -> [u32; 2] {
    [
        u32::try_from(value & 0xFFFF_FFFF).expect("low half"),
        u32::try_from(value >> 32).expect("high half"),
    ]
}

fn inline_literal(dst: Reg, value: u64, here: usize) -> [u32; INLINE_LITERAL_WORDS] {
    // The data has to be aligned to eight bytes in the file, not just relative
    // to the code. That holds because the code starts at a multiple of eight.
    const _: () = assert!(crate::macho::CODE_ALIGNMENT.is_multiple_of(8));
    let data_at = 2 + here % 2;
    let mut words = [0; INLINE_LITERAL_WORDS];
    words[0] = literal_word(dst, i64::try_from(data_at).expect("nearby literal"));
    let skip = i64::try_from(INLINE_LITERAL_WORDS - 1).expect("nearby instruction");
    words[1] = 0x1400_0000 | field(skip, 26, 0);
    words[data_at..data_at + 2].copy_from_slice(&literal_data(value));
    words
}

/// The 64-bit constants that the code loads, without duplicates, in order of
/// first use.
#[derive(Default)]
struct Literals {
    values: Vec<u64>,
    at: rustc_hash::FxHashMap<u64, usize>,
}

impl Literals {
    fn of(insts: &[Inst]) -> Self {
        let mut literals = Self::default();
        for inst in insts {
            if let Inst::LoadLiteral { value, .. } = *inst {
                literals.at.entry(value).or_insert_with(|| {
                    literals.values.push(value);
                    literals.values.len() - 1
                });
            }
        }
        literals
    }
}

/// The final layout, with what's needed to encode each instruction.
struct Placed<'a> {
    allocated: &'a Allocated,
    layout: Layout,
    literals: Literals,
}

impl Placed<'_> {
    fn label_word(&self, label: Label) -> usize {
        self.layout.starts[self.allocated.label_position(label)]
    }

    fn instruction(&self, index: usize, inst: Inst, out: &mut Vec<u32>, relocs: &mut Vec<Reloc>) {
        let here = self.layout.starts[index];
        let offset = |label: Label| displacement(self.label_word(label), here);
        match inst {
            Inst::Jump { target } => out.push(0x1400_0000 | field(offset(target), 26, 0)),
            Inst::Call { target } => out.push(0x9400_0000 | field(offset(target), 26, 0)),
            Inst::JumpIf { target, .. }
            | Inst::JumpZero { target, .. }
            | Inst::TestBit { target, .. } => {
                let expand = self.layout.expanded[index];
                conditional_words(inst, offset(target), expand, out);
            }
            Inst::LoadLiteral { dst, value } if self.layout.inline_literals[index] => {
                out.extend(inline_literal(dst, value, here));
            }
            Inst::LoadLiteral { dst, value } => {
                let word = self.layout.pool + 2 * self.literals.at[&value];
                out.push(literal_word(dst, displacement(word, here)));
            }
            Inst::Adr { dst, target } => {
                let bytes = offset(target) * 4;
                let low = u32::try_from(bytes & 3).expect("two bits");
                out.push(0x1000_0000 | (low << 29) | field(bytes >> 2, 19, 5) | dst.code());
            }
            Inst::DataAddress { data, .. } => {
                relocs.push(Reloc {
                    word: out.len(),
                    data,
                });
                out.extend(words(inst));
            }
            _ => out.extend(words(inst)),
        }
    }
}

pub(crate) fn encode(allocated: &Allocated) -> Code {
    let insts = allocated.instructions();
    let literals = Literals::of(insts);
    let layout = layout(allocated, &literals);
    let placed = Placed {
        allocated,
        layout,
        literals,
    };
    let mut words_out = Vec::with_capacity(placed.layout.pool + 2 * placed.literals.values.len());
    let mut relocs = Vec::new();
    for (index, &inst) in insts.iter().enumerate() {
        placed.instruction(index, inst, &mut words_out, &mut relocs);
        debug_assert_eq!(words_out.len(), placed.layout.starts[index + 1]);
    }
    words_out.resize(placed.layout.pool, 0);
    for &value in &placed.literals.values {
        words_out.extend(literal_data(value));
    }
    let functions = allocated
        .functions
        .iter()
        .map(|entry| FunctionStart {
            function: entry.function,
            word: placed.label_word(entry.label),
        })
        .collect();
    Code {
        words: words_out,
        relocs,
        functions,
    }
}

fn field(value: i64, bits: u32, shift: u32) -> u32 {
    assert!(
        fits(value, bits),
        "an aarch64 branch reaches {value} words, past its {bits} bits"
    );
    let mask = (1u32 << bits) - 1;
    (u32::try_from(value & i64::from(mask)).expect("masked")) << shift
}

/// Returns the `adrp` and `add` that put the address `to` in `reg`. The address
/// of the `adrp` itself is `from`.
///
/// The `adrp` encodes the distance from the page of `from` to the page of `to`.
pub(crate) fn address_pair(reg: u32, from: u64, to: u64) -> [u32; 2] {
    let pages = (to >> 12).cast_signed() - (from >> 12).cast_signed();
    let low = u32::try_from(pages & 3).expect("two bits");
    let high = u32::try_from((pages >> 2) & 0x7_FFFF).expect("nineteen bits");
    let adrp = 0x9000_0000 | (low << 29) | (high << 5) | reg;
    let offset = u32::try_from(to & 0xFFF).expect("twelve bits");
    let add = 0x9100_0000 | (offset << 10) | (reg << 5) | reg;
    [adrp, add]
}

const fn sf(width: RegisterWidth) -> u32 {
    width.size_bit() << 31
}

fn rd(reg: Reg) -> u32 {
    reg.code()
}

fn rn(reg: Reg) -> u32 {
    reg.code() << 5
}

fn rm(reg: Reg) -> u32 {
    reg.code() << 16
}

/// Encodes `inst`. A branch gives one placeholder word, because its encoding
/// depends on the address of its label.
#[expect(clippy::too_many_lines, reason = "one encoding per instruction")]
pub(crate) fn words(inst: Inst) -> Vec<u32> {
    match inst {
        Inst::Move { dst, src } => vec![move_word(dst, src)],
        Inst::MoveImm { dst, value, width } => move_immediate(dst, value, width),
        Inst::Alu {
            op,
            dst,
            left,
            right,
            shift,
            by,
            width,
        } => {
            let base = match op {
                Alu::Add => 0x0B00_0000,
                Alu::Sub => 0x4B00_0000,
                Alu::Subs => 0x6B00_0000,
                Alu::And => 0x0A00_0000,
                Alu::Ands => 0x6A00_0000,
                Alu::Orr => 0x2A00_0000,
                Alu::Eor => 0x4A00_0000,
            };
            vec![
                base | sf(width)
                    | (shift.code() << 22)
                    | rm(right)
                    | (u32::from(by) << 10)
                    | rn(left)
                    | rd(dst),
            ]
        }
        Inst::AddImm {
            dst,
            left,
            immediate: AddImmediate { imm, shift },
            op,
            width,
        } => vec![
            0x1100_0000
                | sf(width)
                | (match op {
                    AddOp::Add => 0,
                    AddOp::Adds => 1,
                    AddOp::Sub => 2,
                    AddOp::Subs => 3,
                } << 29)
                | (u32::from(shift == ImmediateShift::Twelve) << 22)
                | (u32::from(imm) << 10)
                | rn(left)
                | rd(dst),
        ],
        Inst::LogicImm {
            op,
            dst,
            left,
            imm,
            width,
        } => {
            let BitmaskImmediate {
                n,
                immr: rotation,
                imms: length,
            } = logical_immediate(imm, width).expect("a checked bitmask immediate");
            let base = match op {
                Alu::And => 0x1200_0000,
                Alu::Orr => 0x3200_0000,
                Alu::Eor => 0x5200_0000,
                Alu::Ands => 0x7200_0000,
                _ => panic!("no immediate form of {op:?}"),
            };
            vec![
                base | sf(width)
                    | (n << 22)
                    | (rotation << 16)
                    | (length << 10)
                    | rn(left)
                    | rd(dst),
            ]
        }
        Inst::Bitfield {
            kind,
            dst,
            src,
            immr,
            imms,
            width,
        } => vec![
            match kind {
                BitfieldKind::Signed => 0x1300_0000,
                BitfieldKind::Unsigned => 0x5300_0000,
            } | sf(width)
                | (width.size_bit() << 22)
                | (u32::from(immr) << 16)
                | (u32::from(imms) << 10)
                | rn(src)
                | rd(dst),
        ],
        Inst::Extract {
            dst,
            high,
            low,
            lsb,
            width,
        } => vec![
            0x1380_0000
                | sf(width)
                | (width.size_bit() << 22)
                | rm(low)
                | (u32::from(lsb) << 10)
                | rn(high)
                | rd(dst),
        ],
        Inst::ShiftReg {
            kind,
            dst,
            src,
            by,
            width,
        } => vec![0x1AC0_2000 | sf(width) | (kind.code() << 10) | rm(by) | rn(src) | rd(dst)],
        Inst::MulAdd {
            dst,
            left,
            right,
            add,
            op,
            width,
        } => vec![
            0x1B00_0000
                | sf(width)
                | rm(right)
                | (u32::from(op == ProductOp::Subtract) << 15)
                | (add.code() << 10)
                | rn(left)
                | rd(dst),
        ],
        Inst::UMulHigh { dst, left, right } => {
            vec![0x9BC0_7C00 | rm(right) | rn(left) | rd(dst)]
        }
        Inst::UDiv {
            dst,
            left,
            right,
            width,
        } => vec![0x1AC0_0800 | sf(width) | rm(right) | rn(left) | rd(dst)],
        Inst::Clz { dst, src, width } => vec![0x5AC0_1000 | sf(width) | rn(src) | rd(dst)],
        Inst::Rbit { dst, src, width } => vec![0x5AC0_0000 | sf(width) | rn(src) | rd(dst)],
        Inst::SwapBytes { dst, src, bits } => {
            let reverse = match bits {
                16 => 0x5AC0_0400,
                32 => 0x5AC0_0800,
                _ => 0xDAC0_0C00,
            };
            vec![reverse | rn(src) | rd(dst)]
        }
        Inst::Select {
            dst,
            left,
            right,
            cond,
            op,
            width,
        } => vec![
            0x1A80_0000
                | sf(width)
                | rm(right)
                | (cond.code() << 12)
                | (u32::from(op != SelectOp::Copy) << 10)
                | (u32::from(op == SelectOp::NegateRight) << 30)
                | rn(left)
                | rd(dst),
        ],
        Inst::Load {
            width,
            dst,
            address,
        } => vec![memory(Transfer::Load, width, dst, address)],
        Inst::Store {
            width,
            src,
            address,
        } => vec![memory(Transfer::Store, width, src, address)],
        Inst::LoadPair {
            first,
            second,
            offset,
        } => vec![pair(Transfer::Load, first, second, offset)],
        Inst::StorePair {
            first,
            second,
            offset,
        } => vec![pair(Transfer::Store, first, second, offset)],
        Inst::DataAddress { dst, .. } => {
            vec![0x9000_0000 | rd(dst), 0x9100_0000 | rn(dst) | rd(dst)]
        }
        Inst::Float {
            op,
            format,
            dst,
            left,
            right,
        } => {
            let kind = if format == Format::Binary64 {
                0x0040_0000
            } else {
                0
            };
            let word = match op {
                FloatOp::Add => 0x1E20_2800 | rm(right),
                FloatOp::Sub => 0x1E20_3800 | rm(right),
                FloatOp::Mul => 0x1E20_0800 | rm(right),
                FloatOp::Div => 0x1E20_1800 | rm(right),
                FloatOp::Sqrt => 0x1E21_C000,
                FloatOp::Negate => 0x1E21_4000,
                FloatOp::Absolute => 0x1E20_C000,
                FloatOp::MulAdd { addend } => 0x1F00_0000 | rm(right) | (addend.code() << 10),
                // With both `o1` and `o0` set, this is `fnmsub`: `n * m - a`.
                FloatOp::MulSub { subtrahend } => {
                    0x1F20_8000 | rm(right) | (subtrahend.code() << 10)
                }
            };
            vec![word | kind | rn(left) | rd(dst)]
        }
        Inst::FloatCompare {
            format,
            left,
            right,
        } => vec![
            0x1E20_2000
                | if format == Format::Binary64 {
                    0x0040_0000
                } else {
                    0
                }
                | rm(right)
                | rn(left),
        ],
        Inst::PopCount {
            dst,
            src,
            scratch,
            width,
        } => vec![
            // fmov d/s, x/w; cnt v.8b; addv b; umov w, v.b[0]
            if width == RegisterWidth::Word {
                0x9E67_0000
            } else {
                0x1E27_0000
            } | rn(src)
                | rd(scratch),
            0x0E20_5800 | rn(scratch) | rd(scratch),
            0x0E31_B800 | rn(scratch) | rd(scratch),
            0x0E01_3C00 | rn(scratch) | rd(dst),
        ],
        Inst::Svc => vec![0xD400_1001],
        Inst::Raw(word) => vec![word],
        Inst::Return => vec![0xD65F_03C0],
        Inst::Call { .. }
        | Inst::Jump { .. }
        | Inst::JumpIf { .. }
        | Inst::JumpZero { .. }
        | Inst::TestBit { .. }
        | Inst::Adr { .. }
        | Inst::LoadLiteral { .. } => vec![0],
    }
}

fn move_word(dst: Reg, src: Reg) -> u32 {
    match (dst.is_vector(), src.is_vector()) {
        // fmov d, d
        (true, true) => 0x1E60_4000 | rn(src) | rd(dst),
        // fmov d, x
        (true, false) => 0x9E67_0000 | rn(src) | rd(dst),
        // fmov x, d
        (false, true) => 0x9E66_0000 | rn(src) | rd(dst),
        (false, false) if dst == Reg::SP || src == Reg::SP => 0x9100_0000 | rn(src) | rd(dst),
        (false, false) => 0xAA00_03E0 | rm(src) | rd(dst),
    }
}

pub(crate) fn immediate_words(value: u64, width: RegisterWidth) -> usize {
    move_immediate(Reg::x(0), value, width).len()
}

fn move_immediate(dst: Reg, value: u64, width: RegisterWidth) -> Vec<u32> {
    let halves: usize = if width == RegisterWidth::Word { 4 } else { 2 };
    let value = value & crate::machine::mask(width);
    let part = |at: usize| u32::try_from((value >> (16 * at)) & 0xFFFF).expect("sixteen bits");
    let zeros = (0..halves).filter(|&at| part(at) == 0).count();
    let ones = (0..halves).filter(|&at| part(at) == 0xFFFF).count();
    let needed = halves - zeros.max(ones);
    if needed > 1
        && let Some(BitmaskImmediate { n, immr, imms }) = logical_immediate(value, width)
    {
        return vec![
            0x3200_0000 | sf(width) | (n << 22) | (immr << 16) | (imms << 10) | (31 << 5) | rd(dst),
        ];
    }
    let inverted = ones > zeros;
    let skip = if inverted { 0xFFFF } else { 0 };
    let mut out = Vec::new();
    for at in 0..halves {
        let piece = part(at);
        let hw = u32::try_from(at).expect("a few");
        if piece == skip {
            continue;
        }
        if out.is_empty() {
            let (base, field) = if inverted {
                (0x1280_0000, !piece & 0xFFFF)
            } else {
                (0x5280_0000, piece)
            };
            out.push(base | sf(width) | (hw << 21) | (field << 5) | rd(dst));
        } else {
            out.push(0x7280_0000 | sf(width) | (hw << 21) | (piece << 5) | rd(dst));
        }
    }
    if out.is_empty() {
        // Every half was skipped, so the value is zero or has every bit set.
        let base = if inverted { 0x1280_0000 } else { 0x5280_0000 };
        out.push(base | sf(width) | rd(dst));
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Transfer {
    Load,
    Store,
}

fn memory(transfer: Transfer, width: MemWidth, reg: Reg, address: Address) -> u32 {
    let size = u32::from(width.log2());
    let vector = reg.is_vector();
    // A 32-bit access uses the `s` form of a vector register, and a 64-bit
    // access uses the `d` form.
    let (size_bits, v) = if vector {
        assert!(matches!(width, MemWidth::B32 | MemWidth::B64));
        (size << 30, 1 << 26)
    } else {
        (size << 30, 0)
    };
    let opc = u32::from(transfer == Transfer::Load) << 22;
    match address {
        Address::Offset(base, offset) => {
            let bytes = width.bytes();
            if offset >= 0 && offset % bytes == 0 && offset / bytes < 4096 {
                let scaled = u32::try_from(offset / bytes).expect("twelve bits");
                0x3900_0000 | size_bits | v | opc | (scaled << 10) | rn(base) | rd(reg)
            } else {
                assert!((-256..256).contains(&offset), "an offset in reach");
                let imm9 = u32::try_from(offset & 0x1FF).expect("nine bits");
                0x3800_0000 | size_bits | v | opc | (imm9 << 12) | rn(base) | rd(reg)
            }
        }
        Address::Indexed { base, index, scale } => {
            0x3820_0800
                | size_bits
                | v
                | opc
                | rm(index)
                | (0b011 << 13)
                | (u32::from(scale == IndexScale::AccessWidth) << 12)
                | rn(base)
                | rd(reg)
        }
    }
}

fn pair(transfer: Transfer, first: Reg, second: Reg, offset: i32) -> u32 {
    assert!(offset % 8 == 0 && (-512..512).contains(&offset));
    let imm7 = u32::try_from((offset / 8) & 0x7F).expect("seven bits");
    let base = match (first.is_vector(), transfer) {
        (false, Transfer::Store) => 0xA900_0000,
        (false, Transfer::Load) => 0xA940_0000,
        (true, Transfer::Store) => 0x6D00_0000,
        (true, Transfer::Load) => 0x6D40_0000,
    };
    base | (imm7 << 15) | (second.code() << 10) | rn(Reg::SP) | rd(first)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::ShiftKind;

    use crate::machine::Cond;
    use faun_machine::targets::code::Code as Instructions;

    const NOP: Inst = Inst::Raw(0xD503_201F);

    fn bit(target: Label) -> Inst {
        Inst::TestBit {
            reg: Reg::x(3),
            bit: 35,
            test: ZeroTest::Zero,
            target,
        }
    }

    fn conditional_image(make: impl FnOnce(Label) -> Inst, from: usize, to: usize) -> Allocated {
        let mut code = Instructions::default();
        let target = code.label();
        for at in 0..=from.max(to) {
            if at == to {
                code.bind(target);
            }
            code.push(NOP);
        }
        code.insts_mut()[from] = make(target);
        Allocated {
            code,
            functions: Vec::new(),
        }
    }

    #[test]
    fn test_bit_keeps_both_signed_range_boundaries() {
        // tbz x3, #35, target. The offset is in instruction words.
        let forward = encode(&conditional_image(bit, 0, 8191));
        assert_eq!(forward.words[0], 0xB61B_FFE3);
        assert_eq!(forward.words[1], 0xD503_201F);

        let backward = encode(&conditional_image(bit, 8192, 0));
        assert_eq!(backward.words[8192], 0xB61C_0003);
        assert_eq!(backward.words[8193], 0);
    }

    #[test]
    fn test_bit_expands_just_outside_both_signed_boundaries() {
        let forward = encode(&conditional_image(bit, 0, 8192));
        // tbnz x3, #35, +8; b +32768
        assert_eq!(&forward.words[..2], &[0xB718_0043, 0x1400_2000]);
        assert_eq!(forward.words[8193], 0xD503_201F);

        let backward = encode(&conditional_image(bit, 8193, 0));
        // The second instruction is at 8194, one word after the branch at 8193.
        assert_eq!(&backward.words[8193..8195], &[0xB718_0043, 0x17FF_DFFE]);
    }

    #[test]
    fn compare_and_flag_branches_invert_without_touching_registers_or_flags() {
        let compare = |target| Inst::JumpZero {
            reg: Reg::x(7),
            width: RegisterWidth::Word,
            test: ZeroTest::Nonzero,
            target,
        };
        let flag = |target| Inst::JumpIf {
            cond: Cond::Gt,
            target,
        };
        let forward = encode(&conditional_image(compare, 0, 262_144));
        assert_eq!(&forward.words[..2], &[0xB400_0047, 0x1404_0000]);
        let backward = encode(&conditional_image(flag, 262_145, 0));
        assert_eq!(
            &backward.words[262_145..262_147],
            &[0x5400_004D, 0x17FB_FFFE]
        );
    }

    #[test]
    fn expansion_rechecks_displacements_and_moves_labels() {
        let mut code = Instructions::default();
        let first = code.label();
        let second = code.label();
        code.push(bit(first)); // Initially exactly +8191.
        code.push(bit(second)); // Initially +8192, so this is expanded first.
        for _ in 2..8191 {
            code.push(NOP);
        }
        code.bind(first);
        code.push(Inst::Return);
        code.push(NOP);
        code.bind(second);
        code.push(Inst::Return);
        let allocated = Allocated {
            code,
            functions: Vec::new(),
        };
        let expanded = layout(&allocated, &Literals::of(allocated.instructions()));
        assert_eq!(&expanded.expanded[..2], &[true, true]);
        let encoded = encode(&allocated);
        assert_eq!(
            &encoded.words[..4],
            &[0xB718_0043, 0x1400_2000, 0xB718_0043, 0x1400_2000]
        );
        assert_eq!(encoded.words[8193], 0xD65F_03C0);
        assert_eq!(encoded.words[8195], 0xD65F_03C0);
    }

    const WIDE_LITERAL: u64 = 0x0123_4567_89AB_CDEF;

    fn large_literal_image(
        len: usize,
        placements: impl FnOnce(&mut Instructions<Inst>),
    ) -> Allocated {
        let mut code = Instructions::default();
        for _ in 0..len {
            code.push(NOP);
        }
        placements(&mut code);
        Allocated {
            code,
            functions: Vec::new(),
        }
    }

    #[test]
    fn distant_gpr_load_is_inline_but_in_range_vector_shares_the_pool() {
        let allocated = large_literal_image(262_144, |code| {
            code.insts_mut()[0] = Inst::LoadLiteral {
                dst: Reg::x(3),
                value: WIDE_LITERAL,
            };
            code.insts_mut()[1] = Inst::LoadLiteral {
                dst: Reg::v(5),
                value: WIDE_LITERAL,
            };
        });
        let image = encode(&allocated);
        assert_eq!(
            &image.words[..7],
            &[
                0x5800_0043,
                0x1400_0004,
                0x89AB_CDEF,
                0x0123_4567,
                0,
                0x5C7F_FFE5,
                0xD503_201F
            ]
        );
        assert_eq!(&image.words[262_148..], &[0x89AB_CDEF, 0x0123_4567]);
    }

    #[test]
    fn distant_vector_load_uses_aligned_inline_data_at_an_odd_instruction() {
        let allocated = large_literal_image(262_146, |code| {
            code.insts_mut()[1] = Inst::LoadLiteral {
                dst: Reg::v(5),
                value: WIDE_LITERAL,
            };
        });
        let image = encode(&allocated);
        assert_eq!(
            &image.words[1..7],
            &[
                0x5C00_0065,
                0x1400_0004,
                0,
                0x89AB_CDEF,
                0x0123_4567,
                0xD503_201F
            ]
        );
    }

    #[test]
    fn inline_literal_can_push_a_short_branch_out_of_range() {
        let mut code = Instructions::default();
        let target = code.label();
        code.push(bit(target));
        code.push(Inst::LoadLiteral {
            dst: Reg::x(3),
            value: WIDE_LITERAL,
        });
        for _ in 2..8191 {
            code.push(NOP);
        }
        code.bind(target);
        code.push(Inst::Return);
        for _ in 8192..262_146 {
            code.push(NOP);
        }
        let allocated = Allocated {
            code,
            functions: Vec::new(),
        };
        let grown = layout(&allocated, &Literals::of(allocated.instructions()));
        assert!(grown.inline_literals[1] && grown.expanded[0]);
        let image = encode(&allocated);
        assert_eq!(&image.words[..2], &[0xB718_0043, 0x1400_2003]);
        assert_eq!(image.words[8196], 0xD65F_03C0);
    }

    #[test]
    fn widening_a_branch_can_push_a_literal_pool_load_out_of_range() {
        let mut code = Instructions::default();
        let target = code.label();
        code.bind(target);
        code.push(NOP);
        code.push(Inst::LoadLiteral {
            dst: Reg::v(5),
            value: WIDE_LITERAL,
        });
        for _ in 2..8193 {
            code.push(NOP);
        }
        code.push(bit(target));
        for _ in 8194..262_144 {
            code.push(NOP);
        }
        let allocated = Allocated {
            code,
            functions: Vec::new(),
        };
        let grown = layout(&allocated, &Literals::of(allocated.instructions()));
        assert!(grown.expanded[8193] && grown.inline_literals[1]);
        let image = encode(&allocated);
        assert_eq!(image.words[1], 0x5C00_0065);
        assert_eq!(image.words[8197], 0xB718_0043);
    }

    fn single_word(inst: Inst) -> u32 {
        let words = words(inst);
        assert_eq!(words.len(), 1);
        words[0]
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "one assertion per encoding family")]
    fn encodings_match_the_assembler() {
        let x = Reg::x;
        // add x0, x1, x2
        assert_eq!(
            single_word(Inst::Alu {
                op: Alu::Add,
                dst: x(0),
                left: x(1),
                right: x(2),
                shift: ShiftKind::Lsl,
                by: 0,
                width: RegisterWidth::Word
            }),
            0x8B02_0020
        );
        // mov x3, x4
        assert_eq!(
            single_word(Inst::Move {
                dst: x(3),
                src: x(4)
            }),
            0xAA04_03E3
        );
        // ldr x0, [sp, #8]
        assert_eq!(
            single_word(Inst::Load {
                width: MemWidth::B64,
                dst: x(0),
                address: Address::Offset(Reg::SP, 8)
            }),
            0xF940_07E0
        );
        // rev16 w1, w2; rev w1, w2; rev x1, x2
        for (bits, word) in [(16, 0x5AC0_0441), (32, 0x5AC0_0841), (64, 0xDAC0_0C41)] {
            let (dst, src) = (x(1), x(2));
            assert_eq!(single_word(Inst::SwapBytes { dst, src, bits }), word);
        }
        // ldrb w1, [x2, x3]
        assert_eq!(
            single_word(Inst::Load {
                width: MemWidth::B8,
                dst: x(1),
                address: Address::Indexed {
                    base: x(2),
                    index: x(3),
                    scale: IndexScale::Bytes
                }
            }),
            0x3863_6841
        );
        // str d0, [sp, #16]
        assert_eq!(
            single_word(Inst::Store {
                width: MemWidth::B64,
                src: Reg::v(0),
                address: Address::Offset(Reg::SP, 16)
            }),
            0xFD00_0BE0
        );
        // movz x0, #1
        assert_eq!(
            move_immediate(x(0), 1, RegisterWidth::Word),
            vec![0xD280_0020]
        );
        // mov x0, #-1 (movn x0, #0)
        assert_eq!(
            move_immediate(x(0), u64::MAX, RegisterWidth::Word),
            vec![0x9280_0000]
        );
        // stp x29, x30, [sp, #16]
        assert_eq!(pair(Transfer::Store, Reg::x(29), Reg::LR, 16), 0xA901_7BFD);
    }
}
