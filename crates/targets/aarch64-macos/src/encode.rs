//! `AArch64` instruction encoding, and the placement of labels and data.
//!
//! An instruction's own fields decide how many words it takes, so the words
//! before each label are counted first and branches are written afterwards,
//! when every position is known.

use barb::float::Format;
use faun_core::ir::{DataId, FunctionId};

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
    /// Word index of each import-slot address calculation.
    pub(crate) nogfx: Vec<usize>,
    /// Each function with its start word, in order.
    pub(crate) functions: Vec<FunctionStart>,
}

#[expect(clippy::too_many_lines, reason = "one placement per kind of branch")]
pub(crate) fn encode(allocated: &Allocated) -> Code {
    let insts = allocated.instructions();
    let mut starts = Vec::with_capacity(insts.len() + 1);
    let mut at = 0;
    let mut literals: Vec<u64> = Vec::new();
    let mut literal_at = rustc_hash::FxHashMap::<u64, usize>::default();
    for inst in insts {
        starts.push(at);
        at += words(*inst).len();
        if let Inst::LoadLiteral { value, .. } = *inst {
            literal_at.entry(value).or_insert_with(|| {
                literals.push(value);
                literals.len() - 1
            });
        }
    }
    starts.push(at);
    // The literal pool follows the code and is aligned to eight bytes.
    let pool = at.next_multiple_of(2);
    let label_word = |label: Label| starts[allocated.label_position(label)];
    let mut words_out = Vec::with_capacity(at);
    let mut relocs = Vec::new();
    let mut nogfx = Vec::new();
    for (index, inst) in insts.iter().enumerate() {
        let here = starts[index];
        let offset = |label: Label| {
            i64::try_from(label_word(label)).expect("a small image")
                - i64::try_from(here).expect("a small image")
        };
        match *inst {
            Inst::Jump { target } => words_out.push(0x1400_0000 | field(offset(target), 26, 0)),
            Inst::Call { target } => words_out.push(0x9400_0000 | field(offset(target), 26, 0)),
            Inst::JumpIf { cond, target } => {
                words_out.push(0x5400_0000 | field(offset(target), 19, 5) | cond.code());
            }
            Inst::JumpZero {
                reg,
                test,
                width,
                target,
            } => words_out.push(
                0x3400_0000
                    | (width.size_bit() << 31)
                    | (u32::from(test == ZeroTest::Nonzero) << 24)
                    | field(offset(target), 19, 5)
                    | reg.code(),
            ),
            Inst::TestBit {
                reg,
                bit,
                test,
                target,
            } => words_out.push(
                0x3600_0000
                    | (u32::from(bit >> 5) << 31)
                    | (u32::from(test == ZeroTest::Nonzero) << 24)
                    | (u32::from(bit & 31) << 19)
                    | field(offset(target), 14, 5)
                    | reg.code(),
            ),
            Inst::LoadLiteral { dst, value } => {
                let word = pool + 2 * literal_at[&value];
                let distance =
                    i64::try_from(word).expect("small") - i64::try_from(here).expect("small");
                let base = if dst.is_vector() {
                    0x5C00_0000
                } else {
                    0x5800_0000
                };
                words_out.push(base | field(distance, 19, 5) | dst.code());
            }
            Inst::Adr { dst, target } => {
                let bytes = offset(target) * 4;
                let low = u32::try_from(bytes & 3).expect("two bits");
                words_out.push(0x1000_0000 | (low << 29) | field(bytes >> 2, 19, 5) | dst.code());
            }
            Inst::DataAddress { data, .. } => {
                relocs.push(Reloc {
                    word: words_out.len(),
                    data,
                });
                words_out.extend(words(*inst));
            }
            Inst::Nogfx => {
                nogfx.push(here + 2);
                words_out.extend(words(*inst));
            }
            _ => words_out.extend(words(*inst)),
        }
        debug_assert_eq!(words_out.len(), starts[index + 1]);
    }
    words_out.resize(pool, 0);
    for value in literals {
        words_out.push(u32::try_from(value & 0xFFFF_FFFF).expect("low half"));
        words_out.push(u32::try_from(value >> 32).expect("high half"));
    }
    let functions = allocated
        .functions
        .iter()
        .map(|entry| FunctionStart {
            function: entry.function,
            word: label_word(entry.label),
        })
        .collect();
    Code {
        words: words_out,
        relocs,
        nogfx,
        functions,
    }
}

fn field(value: i64, bits: u32, shift: u32) -> u32 {
    let limit = 1i64 << (bits - 1);
    assert!(
        (-limit..limit).contains(&value),
        "an aarch64 branch reaches {value} words, past its {bits} bits"
    );
    let mask = (1u32 << bits) - 1;
    (u32::try_from(value & i64::from(mask)).expect("masked")) << shift
}

/// Returns the `adrp` and `add` that put address `to` in `reg`.
///
/// The `adrp` encodes the page of `to` less the page of `from`, its own
/// address.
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

/// Returns one placeholder word for a branch, whose encoding depends on
/// where its label lands.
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
                | (u32::from(op == SelectOp::IncrementRight) << 10)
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
        Inst::Nogfx => vec![
            0xA9BF_7BFD, // stp x29, x30, [sp, #-16]!
            0x9100_03FD, // mov x29, sp
            0,           // adrp x16, import slot page (Mach-O relocation)
            0,           // ldr x16, [x16, import slot page offset] (Mach-O relocation)
            0xD63F_0200, // blr x16
            0xA8C1_7BFD, // ldp x29, x30, [sp], #16
        ],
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
    // A vector register is read or written whole: `s` for 32 bits, `d` for
    // 64.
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
