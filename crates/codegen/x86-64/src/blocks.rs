//! Copies, fills and searches of a run of bytes on x86-64.
//!
//! A run of at most 16 bytes is two loads and two stores of the widest
//! piece that fits, overlapping in the middle, or three bytes below four.
//! A run below 256 bytes is a loop of words, its last word read before the
//! loop and written after it. Anything longer is `rep movsb` or `rep stosb`,
//! which on processors with fast short strings moves a cache line a cycle
//! but costs some 35 cycles to start: measured on a Ryzen 9950X, the word
//! loop is faster below 256 bytes and `rep movsb` two to five times faster
//! from a kilobyte.
//!
//! Every load of a copy comes before the stores it feeds, and the loop
//! moves up, so a copy to an address at or below its source is right. The
//! direction flag is never set.
//!
//! A copy takes its source in `rsi`, its destination in `rdi` and its count
//! in `rcx`; a fill its destination in `rdi`, its count in `rcx` and its
//! byte in `rax`. Both write those and `r8` to `r11`, as selection declares.
//!
//! A search compares a vector of bytes at a time, 32 from x86-64-v3 and 16
//! below. It reads no page the run does not touch, however close to an
//! unmapped one the run ends. Its first vector starts at the run's start
//! where that vector ends in the same page, and otherwise at the multiple of
//! its width below, with the bits of the bytes before the run shifted out of
//! its mask. Every later vector is at a multiple of its width, so in one
//! page, and starts within the run. An index past the run's end is clamped
//! to it. Starting from the run's start spares a short run a second vector:
//! in the column-sum benchmark, whose searches stop 5 to 12 bytes on, always
//! starting aligned took a sixth longer than words did, and this a tenth less.
//!
//! A search takes its start in `rdi`, its count in `rsi` and its byte in
//! `rdx`, returns in `rax`, and writes `rcx`, `r8` and `xmm0` to `xmm2`.

use super::machine::{
    Alu, Assembler, ByteVector, Condition, IndexedAddress, Label, Lanes, MemoryWidth, Reg,
    RegisterWidth, ScanDirection, ShiftDirection, StringMove,
};
use crate::Level;
use faun_machine::ir::block::{Block, BlockKind, Match, Overlap};

/// Below this, a run is copied by words rather than by `rep movsb`.
const STRING_BYTES: i32 = 256;

/// The two pieces of a short run, reading `rsi` for a copy and the
/// repeated byte in `r8` for a fill.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Copied,
    Filled,
}

pub(crate) fn emit(asm: &mut Assembler, block: Block, level: Level) {
    if let BlockKind::Find(matching) = block.kind {
        let lanes = if level >= Level::V3 {
            Lanes::ThirtyTwo
        } else {
            Lanes::Sixteen
        };
        find(asm, matching, lanes);
        return;
    }
    if block.kind == BlockKind::Copy(Overlap::DisjointShort) {
        let done = asm.label();
        short(asm, Source::Copied, done);
        asm.bind(done);
        return;
    }
    let source = match block.kind {
        BlockKind::Copy(_) => Source::Copied,
        BlockKind::Fill => {
            asm.alu_immediate(Alu::And, Reg::Rax, 0xff, 32);
            asm.mov_imm64(Reg::R8, u64::MAX / 0xff);
            asm.multiply(Reg::R8, Reg::Rax);
            Source::Filled
        }
        BlockKind::Difference | BlockKind::Equal | BlockKind::Find(_) => {
            unreachable!("preparation writes out comparisons")
        }
    };
    let (done, long) = (asm.label(), asm.label());
    asm.alu_immediate(Alu::Compare, Reg::Rcx, 16, 64);
    asm.jump_if(Condition::Above, long);
    short(asm, source, done);
    asm.bind(long);
    words(asm, source, done);
    asm.bind(done);
}

/// At most 16 bytes.
fn short(asm: &mut Assembler, source: Source, done: Label) {
    let (below_eight, below_four) = (asm.label(), asm.label());
    asm.alu_immediate(Alu::Compare, Reg::Rcx, 8, 64);
    asm.jump_if(Condition::Below, below_eight);
    ends(asm, source, MemoryWidth::Word, 8);
    asm.jump(done);
    asm.bind(below_eight);
    asm.alu_immediate(Alu::Compare, Reg::Rcx, 4, 64);
    asm.jump_if(Condition::Below, below_four);
    ends(asm, source, MemoryWidth::Bits32, 4);
    asm.jump(done);
    asm.bind(below_four);
    asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 64);
    asm.jump_if(Condition::Equal, done);
    // One, two or three bytes: the first, the middle and the last cover them.
    asm.mov_reg(Reg::R10, Reg::Rcx, RegisterWidth::Word);
    asm.shift(ShiftDirection::Right, Reg::R10, 1, 64);
    let byte = MemoryWidth::Byte;
    if source == Source::Copied {
        asm.load(byte, Reg::R8, Reg::Rsi, 0);
        asm.load_indexed(byte, Reg::R9, at(Reg::Rsi, Reg::Rcx), -1);
        asm.load_indexed(byte, Reg::R11, at(Reg::Rsi, Reg::R10), 0);
    }
    let [first, last, middle] = match source {
        Source::Copied => [Reg::R8, Reg::R9, Reg::R11],
        Source::Filled => [Reg::R8; 3],
    };
    asm.store(byte, first, Reg::Rdi, 0);
    asm.store_indexed(byte, last, at(Reg::Rdi, Reg::Rcx), -1);
    asm.store_indexed(byte, middle, at(Reg::Rdi, Reg::R10), 0);
    asm.jump(done);
}

/// The first and the last `bytes` of a run between `bytes` and twice that.
fn ends(asm: &mut Assembler, source: Source, width: MemoryWidth, bytes: i32) {
    let (first, last) = match source {
        Source::Copied => {
            asm.load(width, Reg::R8, Reg::Rsi, 0);
            asm.load_indexed(width, Reg::R9, at(Reg::Rsi, Reg::Rcx), -bytes);
            (Reg::R8, Reg::R9)
        }
        Source::Filled => (Reg::R8, Reg::R8),
    };
    asm.store(width, first, Reg::Rdi, 0);
    asm.store_indexed(width, last, at(Reg::Rdi, Reg::Rcx), -bytes);
}

/// More than 16 bytes.
fn words(asm: &mut Assembler, source: Source, done: Label) {
    let (string, next) = (asm.label(), asm.label());
    asm.alu_immediate(Alu::Compare, Reg::Rcx, STRING_BYTES, 64);
    asm.jump_if(Condition::NotBelow, string);
    let word = MemoryWidth::Word;
    let last = match source {
        Source::Copied => {
            asm.load_indexed(word, Reg::R11, at(Reg::Rsi, Reg::Rcx), -8);
            Reg::R11
        }
        Source::Filled => Reg::R8,
    };
    asm.add3(Reg::R9, Reg::Rdi, Some(Reg::Rcx), -8);
    asm.bind(next);
    let value = match source {
        Source::Copied => {
            asm.load(word, Reg::R10, Reg::Rsi, 0);
            asm.alu_immediate(Alu::Add, Reg::Rsi, 8, 64);
            Reg::R10
        }
        Source::Filled => Reg::R8,
    };
    asm.store(word, value, Reg::Rdi, 0);
    asm.alu_immediate(Alu::Add, Reg::Rdi, 8, 64);
    asm.alu_immediate(Alu::Subtract, Reg::Rcx, 8, 64);
    asm.alu_immediate(Alu::Compare, Reg::Rcx, 8, 64);
    asm.jump_if(Condition::Above, next);
    asm.store(word, last, Reg::R9, 0);
    asm.jump(done);
    asm.bind(string);
    asm.repeat_string(match source {
        Source::Copied => StringMove::Copy,
        Source::Filled => StringMove::Fill,
    });
}

/// The bytes of the smallest page an x86-64 system maps.
const PAGE: i32 = 4096;

/// The registers of a search, besides its operands and its result.
pub(crate) const FIND_SCRATCH: [Reg; 5] = [Reg::Rcx, Reg::R8, Reg::Xmm0, Reg::Xmm1, Reg::Xmm2];

/// The index in `rax` of the first byte from `rdi` that matches `dl`, or
/// `rsi` where none of the `rsi` bytes does. `rcx` holds the index of the
/// vector after the one at `r8`.
fn find(asm: &mut Assembler, matching: Match, lanes: Lanes) {
    let width = lanes.bytes();
    let [
        empty,
        aligned,
        next,
        scan,
        found,
        first,
        missed,
        clamp,
        left,
    ] = [(); 9].map(|()| asm.label());
    asm.mov_reg(Reg::Rax, Reg::Rsi, RegisterWidth::Word);
    asm.alu(Alu::Test, Reg::Rsi, Reg::Rsi, 64);
    asm.jump_if(Condition::Equal, empty);
    // A byte is above `dl` where it is at least `dl + 1`: where the larger
    // of the two is the byte itself.
    let key = match matching {
        Match::Equal => Reg::Rdx,
        Match::Above => {
            asm.add3(Reg::Rcx, Reg::Rdx, None, 1);
            Reg::Rcx
        }
    };
    asm.bytes(
        ByteVector::Broadcast {
            dst: Reg::Xmm1,
            src: key,
        },
        lanes,
    );
    // A vector from the run's start that ends in the start's page reads
    // no other page. Its bytes past the run are clamped away.
    asm.mov_reg(Reg::Rcx, Reg::Rdi, RegisterWidth::Low32);
    asm.alu_immediate(Alu::And, Reg::Rcx, PAGE - 1, 32);
    asm.alu_immediate(Alu::Compare, Reg::Rcx, PAGE - width, 32);
    asm.jump_if(Condition::Above, aligned);
    matches(asm, matching, lanes, Reg::Rdi, false);
    asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
    asm.jump_if(Condition::NotEqual, first);
    asm.mov_reg(Reg::R8, Reg::Rdi, RegisterWidth::Word);
    asm.alu_immediate(Alu::And, Reg::R8, -width, 64);
    asm.jump(next);
    asm.bind(aligned);
    asm.mov_reg(Reg::R8, Reg::Rdi, RegisterWidth::Word);
    asm.alu_immediate(Alu::And, Reg::R8, -width, 64);
    asm.mov_reg(Reg::Rcx, Reg::Rdi, RegisterWidth::Low32);
    asm.alu_immediate(Alu::And, Reg::Rcx, width - 1, 32);
    matches(asm, matching, lanes, Reg::R8, true);
    asm.shift_by_count(ShiftDirection::Right, Reg::Rax);
    asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
    asm.jump_if(Condition::NotEqual, first);
    asm.bind(next);
    asm.add3(Reg::Rcx, Reg::R8, None, width);
    asm.alu(Alu::Subtract, Reg::Rcx, Reg::Rdi, 64);
    asm.alu(Alu::Compare, Reg::Rcx, Reg::Rsi, 64);
    asm.jump_if(Condition::NotBelow, missed);
    asm.bind(scan);
    asm.alu_immediate(Alu::Add, Reg::R8, width, 64);
    matches(asm, matching, lanes, Reg::R8, true);
    asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
    asm.jump_if(Condition::NotEqual, found);
    asm.alu_immediate(Alu::Add, Reg::Rcx, width, 64);
    asm.alu(Alu::Compare, Reg::Rcx, Reg::Rsi, 64);
    asm.jump_if(Condition::Below, scan);
    asm.bind(missed);
    asm.mov_reg(Reg::Rax, Reg::Rsi, RegisterWidth::Word);
    asm.jump(left);
    asm.bind(found);
    asm.bit_scan(
        ScanDirection::Forward,
        Reg::Rax,
        Reg::Rax,
        RegisterWidth::Low32,
    );
    asm.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
    asm.jump(clamp);
    asm.bind(first);
    asm.bit_scan(
        ScanDirection::Forward,
        Reg::Rax,
        Reg::Rax,
        RegisterWidth::Low32,
    );
    asm.bind(clamp);
    asm.alu(Alu::Compare, Reg::Rax, Reg::Rsi, 64);
    asm.move_if(Condition::Above, Reg::Rax, Reg::Rsi);
    asm.bind(left);
    if lanes == Lanes::ThirtyTwo {
        asm.bytes(ByteVector::ZeroUpper, lanes);
    }
    asm.bind(empty);
}

/// The mask in `eax` of the bytes at `base` that match the key in `xmm1`.
fn matches(asm: &mut Assembler, matching: Match, lanes: Lanes, base: Reg, aligned: bool) {
    let (loaded, key, larger) = (Reg::Xmm0, Reg::Xmm1, Reg::Xmm2);
    asm.bytes(
        ByteVector::Load {
            dst: loaded,
            base,
            aligned,
        },
        lanes,
    );
    let other = match matching {
        Match::Equal => key,
        Match::Above => {
            let left = if lanes == Lanes::Sixteen {
                asm.bytes(
                    ByteVector::Copy {
                        dst: larger,
                        src: key,
                    },
                    lanes,
                );
                larger
            } else {
                key
            };
            asm.bytes(
                ByteVector::Max {
                    dst: larger,
                    left,
                    right: loaded,
                },
                lanes,
            );
            larger
        }
    };
    asm.bytes(
        ByteVector::Equal {
            dst: loaded,
            left: loaded,
            right: other,
        },
        lanes,
    );
    asm.bytes(
        ByteVector::MoveMask {
            dst: Reg::Rax,
            src: loaded,
        },
        lanes,
    );
}

const fn at(base: Reg, index: Reg) -> IndexedAddress {
    IndexedAddress {
        base,
        index,
        scale: 0,
    }
}
