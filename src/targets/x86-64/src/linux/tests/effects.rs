//! Runs each instruction on the processor to check what
//! [`Inst::effects`](crate::machine::Inst::effects) returns for it.

#![expect(
    clippy::too_many_lines,
    reason = "most functions here are a list of instructions"
)]

use barb::float::{Float, Format, Operation, Rounding};
use faun_machine::ir::Direction;
use faun_machine::ir::byte_lanes::Pairing;
use faun_regalloc::{FrameSlot, RegSet};

use super::floats::{XMMS, capture};
use crate::machine::{
    Address, Against, Alu, Assembler, Bitwise, ByteVector, Condition, FloatTest, Half,
    IndexedAddress, Inst, Joined, LaneBits, Lanes, Memory, MemoryWidth, Packed, Reg, RegisterWidth,
    ScanDirection, ShiftDirection, StringMove, Words,
};

/// Every general register but `rsp`, which a program needs for its frame.
const GENERAL: [Reg; 15] = [
    Reg::Rax,
    Reg::Rcx,
    Reg::Rdx,
    Reg::Rbx,
    Reg::Rbp,
    Reg::Rsi,
    Reg::Rdi,
    Reg::R8,
    Reg::R9,
    Reg::R10,
    Reg::R11,
    Reg::R12,
    Reg::R13,
    Reg::R14,
    Reg::R15,
];

const CONDITIONS: [Condition; 4] = [
    Condition::Equal,
    Condition::Below,
    Condition::Sign,
    Condition::Above,
];

/// `r8` points to memory and `r9` is a small index in every run that has to
/// read them.
const ADDRESS: IndexedAddress = IndexedAddress {
    base: Reg::R8,
    index: Reg::R9,
    scale: 3,
};

const DOUBLE: Format = Format::Binary64;
const SINGLE: Format = Format::Binary32;

/// The size in slots of the memory at `r8`, which starts at slot 0.
const MEMORY: u32 = 8;

/// The slots that one run fills hold the general registers after it, then
/// whether each condition is true, then the vector registers in two slots each,
/// then a copy of the memory. These are the positions of the last two.
const VECTORS_AT: u32 = 15 + 4;
const MEMORY_AT: u32 = VECTORS_AT + 2 * 16;
const RUN: u32 = MEMORY_AT + MEMORY;

#[derive(Clone, Copy)]
enum Start {
    Number(u64),
    /// The address of the memory, plus some bytes.
    Pointer(u32),
}

struct Sample {
    inst: Inst,
    /// Registers that need a certain value so that the instruction can run.
    starts: Vec<(Reg, Start)>,
}

fn samples() -> Vec<Sample> {
    let mut samples: Vec<_> = [scalars(), memory(), floats(), vectors()]
        .into_iter()
        .flatten()
        .map(|inst| Sample {
            inst,
            starts: Vec::new(),
        })
        .collect();
    let word = RegisterWidth::Word;
    let copied = [
        (Reg::Rsi, Start::Pointer(32)),
        (Reg::Rdi, Start::Pointer(0)),
        (Reg::Rcx, Start::Number(5)),
    ];
    samples.extend([
        Sample {
            inst: Inst::Divide {
                divisor: Reg::Rbx,
                width: word,
            },
            starts: vec![(Reg::Rdx, Start::Number(1))],
        },
        Sample {
            inst: Inst::BitScan {
                direction: ScanDirection::Forward,
                dst: Reg::Rsi,
                src: Reg::Rdi,
                width: word,
            },
            starts: vec![(Reg::Rdi, Start::Number(0))],
        },
        Sample {
            inst: Inst::RepeatString(StringMove::Copy),
            starts: copied.to_vec(),
        },
        Sample {
            inst: Inst::RepeatString(StringMove::Fill),
            starts: copied[1..].to_vec(),
        },
        Sample {
            inst: Inst::Cpuid,
            starts: vec![(Reg::Rax, Start::Number(0)), (Reg::Rcx, Start::Number(0))],
        },
        Sample {
            inst: Inst::Xgetbv,
            starts: vec![(Reg::Rcx, Start::Number(0))],
        },
        Sample {
            inst: Inst::Syscall,
            starts: vec![(Reg::Rax, Start::Number(GETPID))],
        },
    ]);
    samples
}

const GETPID: u64 = 39;

fn scalars() -> Vec<Inst> {
    let (dst, src, count) = (Reg::Rsi, Reg::Rdi, Reg::R12);
    let word = RegisterWidth::Word;
    let direction = ShiftDirection::Left;
    let mut insts = vec![
        Inst::XorSelf { dst },
        Inst::Move {
            dst,
            src,
            width: word,
        },
        Inst::Exchange {
            left: dst,
            right: src,
        },
        Inst::MoveImmediate32 { dst, value: 7 },
        Inst::MoveSignExtendedImmediate32 { dst, value: -7 },
        Inst::MoveImmediate64 {
            dst,
            value: 1 << 40,
        },
        Inst::TestLowBits { src, bits: 5 },
        Inst::ShiftByCount { direction, dst },
        Inst::ShiftAnywhere {
            direction,
            dst,
            src,
            count,
        },
        Inst::PopCount {
            dst,
            src,
            width: word,
        },
        Inst::BitScan {
            direction: ScanDirection::Reverse,
            dst,
            src,
            width: word,
        },
        Inst::Multiply { dst, src },
        Inst::MultiplyImmediate {
            dst,
            src,
            immediate: 7,
            bits: 64,
        },
        Inst::Scale {
            dst,
            src,
            times: 5,
            plus: 1,
            bits: 64,
        },
        Inst::Add3 {
            dst,
            base: src,
            index: Some(count),
            plus: 1,
            width: word,
        },
        Inst::ScaledAdd {
            dst,
            address: ADDRESS,
            plus: 1,
            width: word,
        },
        Inst::Increment { dst },
        Inst::SwapBytes { dst, width: word },
        Inst::MultiplyWide,
        Inst::HighProduct { dst, src },
    ];
    for bits in [0, 5, 8, 16, 32, 40, 64] {
        insts.push(Inst::Narrow { dst, bits });
    }
    for bits in [8, 32, 64] {
        for by in [None, Some(3)] {
            insts.push(Inst::RotateLeft {
                dst,
                src: dst,
                bits,
                by,
            });
        }
    }
    insts.push(Inst::RotateLeft {
        dst,
        src,
        bits: 64,
        by: Some(3),
    });
    for by in [0, 1, 9] {
        insts.push(Inst::Shift {
            direction,
            dst,
            by,
            bits: 64,
        });
    }
    for op in [
        Alu::Add,
        Alu::Subtract,
        Alu::AddCarry,
        Alu::SubtractBorrow,
        Alu::And,
        Alu::Or,
        Alu::Xor,
        Alu::Compare,
        Alu::Test,
    ] {
        for bits in [32, 64] {
            insts.push(Inst::Alu { op, dst, src, bits });
            if op != Alu::Test {
                insts.push(Inst::AluImmediate {
                    op,
                    dst,
                    immediate: 9,
                    bits,
                });
            }
        }
    }
    for condition in CONDITIONS {
        insts.push(Inst::SetIf { condition, dst });
        insts.push(Inst::MoveIf {
            condition,
            dst,
            src,
        });
    }
    insts
}

fn memory() -> Vec<Inst> {
    let IndexedAddress { base, index, scale } = ADDRESS;
    let displacement = 4;
    let at = Address {
        base,
        index: Some(index),
        scale,
    };
    let slot = FrameSlot::at(0);
    let mut insts = vec![
        Inst::LoadFrame {
            dst: Reg::Rsi,
            slot,
        },
        Inst::LoadFrame {
            dst: Reg::Xmm4,
            slot,
        },
        Inst::StoreFrame {
            src: Reg::Rsi,
            slot,
        },
        Inst::LoadShared {
            dst: Reg::Rsi,
            base,
        },
        Inst::ExchangeMemory {
            base,
            with: Reg::Rsi,
        },
    ];
    for against in [
        Against::Left(Reg::Rsi),
        Against::Right(Reg::Rsi),
        Against::Immediate(5),
    ] {
        for memory in [Memory::At(at, displacement), Memory::Frame(slot)] {
            insts.push(Inst::CompareMemory {
                width: MemoryWidth::Word,
                memory,
                against,
            });
        }
    }
    for (width, reg) in [
        (MemoryWidth::Byte, Reg::Rsi),
        (MemoryWidth::Bits16, Reg::Rsi),
        (MemoryWidth::Bits32, Reg::Rsi),
        (MemoryWidth::Word, Reg::Rsi),
        (MemoryWidth::Bits32, Reg::Xmm4),
        (MemoryWidth::Word, Reg::Xmm4),
    ] {
        insts.extend([
            Inst::Load {
                width,
                dst: reg,
                base,
                displacement,
            },
            Inst::LoadIndexed {
                width,
                dst: reg,
                base,
                index,
                scale,
                displacement,
            },
            Inst::Store {
                width,
                src: reg,
                base,
                displacement,
            },
            Inst::StoreIndexed {
                width,
                src: reg,
                base,
                index,
                scale,
                displacement,
            },
            Inst::StoreImmediate {
                width,
                base,
                index: Some(index),
                scale,
                displacement,
                immediate: 5,
            },
        ]);
    }
    insts
}

fn floats() -> Vec<Inst> {
    let (dst, left, right) = (Reg::Xmm3, Reg::Xmm5, Reg::Xmm12);
    let address = Address {
        base: ADDRESS.base,
        index: None,
        scale: 0,
    };
    let displacement = 8;
    let mut insts = Vec::new();
    for (format, bits, value) in [
        (SINGLE, 32, u64::from(1.5f32.to_bits())),
        (DOUBLE, 64, 1.5f64.to_bits()),
    ] {
        let float = |operation| Float { format, operation };
        let add = float(Operation::Add);
        for dst in [dst, left] {
            insts.extend([
                Inst::Float {
                    float: add,
                    dst,
                    left,
                    right: Some(right),
                },
                Inst::FloatWithConstant {
                    left,
                    float: add,
                    dst,
                    value,
                },
                Inst::FloatLoad {
                    float: add,
                    dst,
                    left,
                    address,
                    displacement,
                },
                Inst::Float {
                    float: float(Operation::Sqrt),
                    dst,
                    left,
                    right: None,
                },
                Inst::Float {
                    float: float(Operation::Integral(Rounding::Down)),
                    dst,
                    left,
                    right: None,
                },
                Inst::FloatBits {
                    op: Bitwise::Xor,
                    dst,
                    left,
                    right,
                },
            ]);
        }
        insts.extend([
            Inst::Float {
                float: float(Operation::Fma),
                dst,
                left,
                right: Some(right),
            },
            Inst::FloatLoad {
                float: float(Operation::Sqrt),
                dst,
                left: dst,
                address,
                displacement,
            },
            Inst::FloatCompare { left, right, bits },
            Inst::FloatCompareConstant { left, value, bits },
            Inst::FloatCompareLoad {
                left,
                address,
                displacement,
                bits,
            },
            Inst::LoadConstant { dst, value },
            Inst::Truncate {
                dst: Reg::Rsi,
                src: left,
                bits,
            },
            Inst::FloatOfWhole {
                dst,
                src: Reg::Rsi,
                bits,
            },
            Inst::FloatMask {
                test: FloatTest::Above,
                dst,
                left,
                right,
                bits,
            },
            Inst::FloatBlend {
                dst,
                mask: Reg::Xmm7,
                then: left,
                otherwise: right,
                bits,
            },
        ]);
    }
    insts
}

fn vectors() -> Vec<Inst> {
    let (dst, src, left) = (Reg::Xmm3, Reg::Xmm5, Reg::Xmm12);
    let mut packed = vec![
        Packed::LoadWide(ADDRESS, 0),
        Packed::StoreWide(ADDRESS, 0),
        Packed::LoadFloats(ADDRESS, 0),
        Packed::StoreFloats(ADDRESS, 0),
        Packed::Expand(Pairing::Centers, ADDRESS, 0),
        Packed::Expand(Pairing::Neighbors, ADDRESS, 0),
        Packed::ShiftWide(Direction::Up, 3),
        Packed::Shift(Direction::Down, 3),
        Packed::Zero,
        Packed::Extend,
        Packed::Pack,
        Packed::UpperHalf,
        Packed::SwapWords,
    ];
    for bits in [LaneBits::ThirtyTwo, LaneBits::SixtyFour] {
        packed.push(Packed::ShiftLanes {
            direction: Direction::Down,
            bits,
            by: 3,
        });
    }
    for op in [
        Joined::Add32,
        Joined::Add64,
        Joined::PairProducts,
        Joined::Least,
        Joined::Most,
        Joined::And,
        Joined::Or,
        Joined::Xor,
    ] {
        packed.push(Packed::Joined(op, left));
    }
    for format in [SINGLE, DOUBLE] {
        let float = Float {
            format,
            operation: Operation::Mul,
        };
        packed.extend([
            Packed::Positive(format),
            Packed::EvenFloats(format, ADDRESS, 0),
            Packed::FloatMemory(float, ADDRESS, 0),
            Packed::Float(float, left),
            Packed::Broadcast(format),
        ]);
    }
    for wide in [false, true] {
        for op in [
            Words::Copy,
            Words::Add,
            Words::Sub,
            Words::Mul,
            Words::And,
            Words::Or,
            Words::Xor,
            Words::More,
        ] {
            packed.push(Packed::Words { op, wide });
        }
    }
    let mut insts: Vec<_> = packed
        .into_iter()
        .map(|op| Inst::Packed { op, dst, src })
        .collect();
    insts.push(Inst::Packed {
        op: Packed::Broadcast(DOUBLE),
        dst,
        src: Reg::Rsi,
    });
    for wide in [false, true] {
        insts.push(Inst::Packed {
            op: Packed::BroadcastWords { wide },
            dst,
            src: Reg::Rsi,
        });
    }
    for lanes in [Lanes::Sixteen, Lanes::ThirtyTwo] {
        // The narrow forms overwrite their left operand.
        let dst = if lanes == Lanes::Sixteen { left } else { dst };
        let base = ADDRESS.base;
        let ops = [
            ByteVector::Broadcast { dst, src: Reg::Rsi },
            ByteVector::Load {
                dst,
                base,
                offset: 8,
                aligned: false,
            },
            ByteVector::Store { src, base },
            ByteVector::Copy { dst, src },
            ByteVector::Equal {
                dst,
                left,
                right: src,
            },
            ByteVector::Max {
                dst,
                left,
                right: src,
            },
            ByteVector::Min {
                dst,
                left,
                right: src,
            },
            ByteVector::Or {
                dst,
                left,
                right: src,
            },
            ByteVector::Xor {
                dst,
                left,
                right: src,
            },
            ByteVector::MoveMask { dst: Reg::Rsi, src },
        ];
        insts.extend(ops.map(|op| Inst::Bytes { op, lanes }));
    }
    insts.push(Inst::Bytes {
        op: ByteVector::CarrylessProduct {
            dst: left,
            left,
            right: src,
            halves: [Half::Low, Half::High],
        },
        lanes: Lanes::Sixteen,
    });
    insts.push(Inst::Bytes {
        op: ByteVector::ZeroUpper,
        lanes: Lanes::ThirtyTwo,
    });
    insts
}

/// A number that differs for each register and `round`.
fn number(reg: Reg, round: u64) -> u64 {
    (u64::from(u8::from(reg)) + 1 + 32 * round).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

/// Appends a run of `inst`, or of nothing, that fills the slots from `out`.
///
/// Registers in `changed` start with different values than otherwise.
fn append_run(b: &mut Assembler, sample: &Sample, inst: Option<Inst>, changed: RegSet, out: u32) {
    for at in 0..MEMORY {
        // These are floats between one and two.
        b.mov_imm64(Reg::Rax, 0x3FF1_2345_3F9A_BCDE + u64::from(at) * 0x1111);
        b.store_slot(Reg::Rax, FrameSlot::at(at));
    }
    let round = |reg| u64::from(changed.contains(reg));
    b.push(Inst::Bytes {
        op: ByteVector::ZeroUpper,
        lanes: Lanes::ThirtyTwo,
    });
    for xmm in XMMS {
        // Without its two top bits, the number is a double that isn't a NaN.
        b.mov_imm64(Reg::Rax, number(xmm, round(xmm)) >> 2);
        b.push(Inst::Packed {
            op: Packed::Broadcast(DOUBLE),
            dst: xmm,
            src: Reg::Rax,
        });
    }
    b.push(Inst::AluImmediate {
        op: Alu::Compare,
        dst: Reg::Rax,
        immediate: -1,
        bits: 64,
    });
    for reg in GENERAL {
        let start = sample.starts.iter().find(|&&(set, _)| set == reg);
        match start.map(|&(_, start)| start) {
            _ if changed.contains(reg) => b.mov_imm64(reg, number(reg, 1)),
            Some(Start::Number(value)) => b.mov_imm64(reg, value),
            Some(Start::Pointer(bytes)) => point(b, reg, 0, bytes),
            None if reg == ADDRESS.base => point(b, reg, 0, 0),
            None if reg == ADDRESS.index => b.mov_imm64(reg, 1),
            None => b.mov_imm64(reg, number(reg, 0)),
        }
    }
    if let Some(inst) = inst {
        b.push(inst);
    }
    // None of these change the flags or a register that is still to be stored.
    let mut slots = (out..).map(FrameSlot::at);
    for (reg, slot) in GENERAL.into_iter().zip(&mut slots) {
        b.store_slot(reg, slot);
    }
    for (condition, slot) in CONDITIONS.into_iter().zip(&mut slots) {
        b.push(Inst::SetIf {
            condition,
            dst: Reg::Rax,
        });
        b.store_slot(Reg::Rax, slot);
    }
    for (at, xmm) in (0..).zip(XMMS) {
        point(b, Reg::Rax, out + VECTORS_AT + 2 * at, 0);
        b.push(Inst::Bytes {
            op: ByteVector::Store {
                src: xmm,
                base: Reg::Rax,
            },
            lanes: Lanes::Sixteen,
        });
    }
    for at in 0..MEMORY {
        b.load_slot(Reg::Rax, FrameSlot::at(at));
        b.store_slot(Reg::Rax, FrameSlot::at(out + MEMORY_AT + at));
    }
}

fn point(b: &mut Assembler, reg: Reg, slot: u32, bytes: u32) {
    let plus = i32::try_from(slot * 8 + bytes).expect("a small frame");
    b.push(Inst::Add3 {
        dst: reg,
        base: Reg::Rsp,
        index: None,
        plus,
        width: RegisterWidth::Word,
    });
}

/// What one run left in its slots.
struct Run<'a> {
    general: &'a [u64],
    flags: &'a [u64],
    vectors: &'a [u64],
    memory: &'a [u64],
}

impl<'a> Run<'a> {
    fn of(slots: &'a [u64]) -> Self {
        let (general, slots) = slots.split_at(GENERAL.len());
        let (flags, slots) = slots.split_at(CONDITIONS.len());
        let (vectors, memory) = slots.split_at(2 * XMMS.len());
        Self {
            general,
            flags,
            vectors,
            memory,
        }
    }

    fn register(&self, reg: Reg) -> &[u64] {
        if reg.is_xmm() {
            return &self.vectors[2 * (reg.index() - 16)..][..2];
        }
        let at = GENERAL.iter().position(|&general| general == reg);
        &self.general[at.expect("a register that runs store")..][..1]
    }
}

/// Runs each instruction twice, with a different value the second time in
/// every register that it doesn't read. The two results have to be the same.
///
/// Each of the two is also compared with a run that leaves the instruction
/// out. The instruction may only change what the effects list.
///
/// This leaves out the instructions that move `rsp` or go somewhere else, and
/// `LoadThread`, since the program has no thread block. `LoadDataAddress` is
/// left out because this program has no data.
#[test]
fn an_instruction_reads_and_changes_only_what_its_effects_list() {
    if !(std::is_x86_feature_detected!("avx2")
        && std::is_x86_feature_detected!("bmi2")
        && std::is_x86_feature_detected!("fma"))
    {
        return;
    }
    let samples = samples();
    let mut b = Assembler::default();
    let runs = u32::try_from(samples.len() * 4).unwrap();
    let slots = MEMORY + runs * RUN;
    b.open_frame(slots);
    let mut out = MEMORY;
    for sample in &samples {
        let mut unread = RegSet::ALL.without(sample.inst.effects().reads);
        // `ALL` has numbers that no register has.
        unread &= RegSet::numbered(0, 31);
        for changed in [RegSet::EMPTY, unread] {
            for inst in [None, Some(sample.inst)] {
                append_run(&mut b, sample, inst, changed, out);
                out += RUN;
            }
        }
    }
    let words: Vec<_> = capture(b, slots)
        .as_chunks()
        .0
        .iter()
        .map(|&word| u64::from_le_bytes(word))
        .collect();
    let mut runs = words[MEMORY.try_into().unwrap()..]
        .chunks(RUN.try_into().unwrap())
        .map(Run::of);
    for Sample { inst, .. } in &samples {
        let effects = inst.effects();
        let mut run = || runs.next().expect("four runs of each instruction");
        let [idle, first, other_idle, second] = [run(), run(), run(), run()];
        // A system call returns the address of the next instruction in `rcx`,
        // which is different in each run.
        let comparable = !matches!(inst, Inst::Syscall);
        for reg in GENERAL.into_iter().chain(XMMS) {
            if effects.writes.contains(reg) {
                assert!(
                    !comparable || first.register(reg) == second.register(reg),
                    "{inst:?} reads something else to write {reg:?}"
                );
            } else {
                for (before, after) in [(&idle, &first), (&other_idle, &second)] {
                    assert_eq!(
                        before.register(reg),
                        after.register(reg),
                        "{inst:?} writes {reg:?}"
                    );
                }
            }
        }
        assert_eq!(first.flags, second.flags, "{inst:?}");
        assert_eq!(first.memory, second.memory, "{inst:?}");
        assert!(
            effects.changes_flags || idle.flags == first.flags,
            "{inst:?} changes the flags"
        );
        assert!(
            effects.writes_memory || idle.memory == first.memory,
            "{inst:?} writes memory"
        );
    }
}
