//! The natural runtime's digit runs on x86-64, one loop each.
//!
//! `adc` and `sbb` keep the carry in the flags from one digit to the next, or
//! add in a product's high word, where the machine IR would recompute each
//! carry from comparisons.
//!
//! Each run takes its four arguments in `rdi`, `rsi`, `rdx` and `rcx`,
//! returns in `rax`, and clobbers those and `r8` to `r10`, as selection
//! declares. Each steps from the ends of its runs by an index in `r8` that
//! counts up to zero, so the index says when to stop.

use super::machine::{
    AllocatedBuilder, Alu, Condition, IndexedAddress, MemoryWidth, Reg, RegisterWidth,
};
use faun_core::ir::natural::Run;

const WORD: MemoryWidth = MemoryWidth::Word;

const SCALE: u8 = 3;

pub(crate) fn emit(asm: &mut AllocatedBuilder, run: Run) {
    match run {
        Run::Add => pairs(asm, Sign::Add),
        Run::Sub => pairs(asm, Sign::Subtract),
        Run::Mul | Run::MulAdd | Run::MulSub => products(asm, run),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sign {
    Add,
    Subtract,
}

const fn at_index(base: Reg) -> IndexedAddress {
    IndexedAddress {
        base,
        index: Reg::R8,
        scale: SCALE,
    }
}

fn point_past_ends(asm: &mut AllocatedBuilder, count: Reg, bases: &[Reg]) {
    asm.mov_reg(Reg::R9, count, RegisterWidth::Word);
    asm.shift(super::machine::ShiftDirection::Left, Reg::R9, SCALE, 64);
    for &base in bases {
        asm.alu(Alu::Add, base, Reg::R9, 64);
    }
    asm.xor_self(Reg::R8);
    asm.alu(Alu::Subtract, Reg::R8, count, 64);
}

fn pair(asm: &mut AllocatedBuilder, op: Alu, at: i32) {
    let disp = at * 8;
    asm.load_indexed(WORD, Reg::R9, at_index(Reg::Rsi), disp);
    asm.load_indexed(WORD, Reg::R10, at_index(Reg::Rdx), disp);
    asm.alu(op, Reg::R9, Reg::R10, 64);
    asm.store_indexed(WORD, Reg::R9, at_index(Reg::Rdi), disp);
}

/// The index steps by `inc`, which leaves the carry alone, because the carry
/// stays in the flags across iterations.
fn pairs(asm: &mut AllocatedBuilder, sign: Sign) {
    let (first, carried) = match sign {
        Sign::Add => (Alu::Add, Alu::AddCarry),
        Sign::Subtract => (Alu::Subtract, Alu::SubtractBorrow),
    };
    let (done, next, finish) = (asm.label(), asm.label(), asm.label());
    asm.xor_self(Reg::Rax);
    asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 64);
    asm.jump_if(Condition::Equal, done);
    point_past_ends(asm, Reg::Rcx, &[Reg::Rsi, Reg::Rdx, Reg::Rdi]);
    // `And` clears the carry, which an even count enters the loop with.
    asm.mov_reg(Reg::R9, Reg::Rcx, RegisterWidth::Word);
    asm.alu_immediate(Alu::And, Reg::R9, 1, 64);
    asm.jump_if(Condition::Equal, next);
    pair(asm, first, 0);
    asm.increment(Reg::R8);
    asm.jump_if(Condition::Equal, finish);
    asm.bind(next);
    pair(asm, carried, 0);
    pair(asm, carried, 1);
    asm.increment(Reg::R8);
    asm.increment(Reg::R8);
    asm.jump_if(Condition::NotEqual, next);
    asm.bind(finish);
    asm.set_if(Condition::Below, Reg::Rax);
    asm.bind(done);
}

/// `x` is in `rcx`, where `mul` wants it.
///
/// No carry passes between digits in the flags; the carry is in `r10`.
fn products(asm: &mut AllocatedBuilder, run: Run) {
    let (done, next) = (asm.label(), asm.label());
    asm.xor_self(Reg::R10);
    asm.alu(Alu::Test, Reg::Rdx, Reg::Rdx, 64);
    asm.jump_if(Condition::Equal, done);
    point_past_ends(asm, Reg::Rdx, &[Reg::Rsi, Reg::Rdi]);
    asm.alu_immediate(Alu::And, Reg::Rdx, 1, 64);
    asm.jump_if(Condition::Equal, next);
    product(asm, run, 0);
    asm.increment(Reg::R8);
    asm.jump_if(Condition::Equal, done);
    asm.bind(next);
    product(asm, run, 0);
    product(asm, run, 1);
    asm.increment(Reg::R8);
    asm.increment(Reg::R8);
    asm.jump_if(Condition::NotEqual, next);
    asm.bind(done);
    asm.mov_reg(Reg::Rax, Reg::R10, RegisterWidth::Word);
}

/// The carry in and the carry out are both in `r10`.
fn product(asm: &mut AllocatedBuilder, run: Run, at: i32) {
    let disp = at * 8;
    asm.load_indexed(WORD, Reg::Rax, at_index(Reg::Rsi), disp);
    asm.multiply_wide();
    asm.alu(Alu::Add, Reg::Rax, Reg::R10, 64);
    asm.alu_immediate(Alu::AddCarry, Reg::Rdx, 0, 64);
    let written = match run {
        Run::MulAdd => {
            asm.load_indexed(WORD, Reg::R10, at_index(Reg::Rdi), disp);
            asm.alu(Alu::Add, Reg::Rax, Reg::R10, 64);
            asm.alu_immediate(Alu::AddCarry, Reg::Rdx, 0, 64);
            Reg::Rax
        }
        Run::MulSub => {
            asm.load_indexed(WORD, Reg::R10, at_index(Reg::Rdi), disp);
            asm.alu(Alu::Subtract, Reg::R10, Reg::Rax, 64);
            asm.alu_immediate(Alu::AddCarry, Reg::Rdx, 0, 64);
            Reg::R10
        }
        _ => Reg::Rax,
    };
    asm.store_indexed(WORD, written, at_index(Reg::Rdi), disp);
    asm.mov_reg(Reg::R10, Reg::Rdx, RegisterWidth::Word);
}
