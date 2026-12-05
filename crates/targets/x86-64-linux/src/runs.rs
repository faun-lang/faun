//! The natural runtime's digit runs, as this machine runs them: one loop
//! each, the carry kept in the flags from one digit to the next by `adc`
//! and `sbb`, or a product's high word added in by them, where the machine
//! IR would work each carry out again from comparisons.
//!
//! Each takes its four values where a call hands them on, `rdi`, `rsi`,
//! `rdx` and `rcx`, answers in `rax`, and overwrites those and `r8` to
//! `r10`, as selection declares. Each steps through its runs from their
//! ends by an index in `r8` going up to nought, which says when to stop as
//! it goes, each address scaled from it by the load or store reading it.

use super::machine::{
    AllocatedBuilder, Alu, Condition, IndexedAddress, MemoryWidth, Reg, RegisterWidth,
};
use faun_core::ir::natural::Run;

const WORD: MemoryWidth = MemoryWidth::Word;

/// A digit's bytes, as the index into a run is shifted up.
const SCALE: u8 = 3;

/// The loop `run` is.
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

/// The digit of the run at `base` that the index in `r8` reaches.
const fn at_index(base: Reg) -> IndexedAddress {
    IndexedAddress {
        base,
        index: Reg::R8,
        scale: SCALE,
    }
}

/// Each of `bases` moved past the `count` digits of its run, and `r8` the
/// index of the first of them from there: their number, negated.
fn point_past_ends(asm: &mut AllocatedBuilder, count: Reg, bases: &[Reg]) {
    asm.mov_reg(Reg::R9, count, RegisterWidth::Word);
    asm.shift(super::machine::ShiftDirection::Left, Reg::R9, SCALE, 64);
    for &base in bases {
        asm.alu(Alu::Add, base, Reg::R9, 64);
    }
    asm.xor_self(Reg::R8);
    asm.alu(Alu::Subtract, Reg::R8, count, 64);
}

/// One digit of a sum or difference, at the index in `r8` and `at` digits
/// past it.
fn pair(asm: &mut AllocatedBuilder, op: Alu, at: i32) {
    let disp = at * 8;
    asm.load_indexed(WORD, Reg::R9, at_index(Reg::Rsi), disp);
    asm.load_indexed(WORD, Reg::R10, at_index(Reg::Rdx), disp);
    asm.alu(op, Reg::R9, Reg::R10, 64);
    asm.store_indexed(WORD, Reg::R9, at_index(Reg::Rdi), disp);
}

/// `out = a ± c` over `n` digits, `(rdi, rsi, rdx, rcx)`, two digits a time
/// round, after one on its own where `n` is odd. The carry stays in the
/// flags round the loop, so the index goes up by `inc`, which leaves the
/// carry alone.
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
    // Clears the carry, which an even count goes round the loop with.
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

/// `out = a * x`, `out += a * x` or `out -= a * x` over `n` digits,
/// `(rdi, rsi, rdx, rcx)` with `x` in `rcx`, where `mul` wants it, two
/// digits a time round after one on its own where `n` is odd. Nothing
/// carries in the flags from one digit to the next: what carries is in
/// `r10`.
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

/// One digit of a product run, at the index in `r8` and `at` digits past
/// it, what carried into it in `r10` and what carries out left there.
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
