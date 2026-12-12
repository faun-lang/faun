//! Copies and fills of a run of bytes on x86-64.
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

use super::machine::{
    Alu, Assembler, Condition, IndexedAddress, Label, MemoryWidth, Reg, RegisterWidth,
    ShiftDirection, StringMove,
};
use faun_machine::ir::block::{Block, BlockKind, Overlap};

/// Below this, a run is copied by words rather than by `rep movsb`.
const STRING_BYTES: i32 = 256;

/// The two pieces of a short run, reading `rsi` for a copy and the
/// repeated byte in `r8` for a fill.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Copied,
    Filled,
}

pub(crate) fn emit(asm: &mut Assembler, block: Block) {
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
            unreachable!("preparation writes out comparisons and searches")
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

const fn at(base: Reg, index: Reg) -> IndexedAddress {
    IndexedAddress {
        base,
        index,
        scale: 0,
    }
}
