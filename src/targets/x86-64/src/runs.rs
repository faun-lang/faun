//! The loops that add, subtract and multiply natural numbers of many digits.
//! A digit has 64 bits.
//!
//! These use `adc` and `sbb`, which add or subtract the carry of the digit
//! before. The machine IR has no such operation and would need a comparison
//! for each carry.
//!
//! The arguments are in `rdi`, `rsi`, `rdx` and `rcx`, and the result is in
//! `rax`. The code overwrites those and `r8` to `r10`. The loops count `r8` up
//! to zero and add it to addresses just past the digits, so the same `inc`
//! moves to the next digit and shows whether it was the last.

use super::machine::{Alu, Assembler, Condition, IndexedAddress, MemoryWidth, Reg, RegisterWidth};
use faun_machine::ir::natural::Run;

const WORD: MemoryWidth = MemoryWidth::Word;

const SCALE: u8 = 3;

pub(crate) fn emit(asm: &mut Assembler, run: Run) {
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

fn point_past_ends(asm: &mut Assembler, count: Reg, bases: &[Reg]) {
    asm.mov_reg(Reg::R9, count, RegisterWidth::Word);
    asm.shift(super::machine::ShiftDirection::Left, Reg::R9, SCALE, 64);
    for &base in bases {
        asm.alu(Alu::Add, base, Reg::R9, 64);
    }
    asm.xor_self(Reg::R8);
    asm.alu(Alu::Subtract, Reg::R8, count, 64);
}

fn pair(asm: &mut Assembler, op: Alu, at: i32) {
    let disp = at * 8;
    asm.load_indexed(WORD, Reg::R9, at_index(Reg::Rsi), disp);
    asm.load_indexed(WORD, Reg::R10, at_index(Reg::Rdx), disp);
    asm.alu(op, Reg::R9, Reg::R10, 64);
    asm.store_indexed(WORD, Reg::R9, at_index(Reg::Rdi), disp);
}

/// Adds or subtracts the `rcx` digits at `rsi` and `rdx` into those at `rdi`,
/// and returns the last carry.
///
/// The carry flag holds the carry from one iteration to the next. The loop
/// steps by `inc` because `add` would change that flag.
fn pairs(asm: &mut Assembler, sign: Sign) {
    let (first, carried) = match sign {
        Sign::Add => (Alu::Add, Alu::AddCarry),
        Sign::Subtract => (Alu::Subtract, Alu::SubtractBorrow),
    };
    let (done, next, finish) = (asm.label(), asm.label(), asm.label());
    asm.xor_self(Reg::Rax);
    asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 64);
    asm.jump_if(Condition::Equal, done);
    point_past_ends(asm, Reg::Rcx, &[Reg::Rsi, Reg::Rdx, Reg::Rdi]);
    // The loop does two digits at a time, so an odd digit goes first. For an
    // even count, `and` has cleared the carry for the loop.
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

/// Multiplies the `rdx` digits at `rsi` by the digit in `rcx`. The products go
/// to the digits at `rdi`, or are added to them or subtracted from them.
///
/// Each step changes the flags, so `r10` holds the carry between digits.
fn products(asm: &mut Assembler, run: Run) {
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

/// Writes the product for the digit `at` places after the index. It adds the
/// carry in `r10` and leaves the next one there.
fn product(asm: &mut Assembler, run: Run, at: i32) {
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
