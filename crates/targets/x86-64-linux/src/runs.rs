//! The natural runtime's digit runs, as this machine runs them: one loop
//! each, the carry kept in the flags from one digit to the next by `adc`
//! and `sbb`, or a product's high word added in by them, where the machine
//! IR would work each carry out again from comparisons.
//!
//! Each takes its four values where a call hands them on, `rdi`, `rsi`,
//! `rdx` and `rcx`, answers in `rax`, and overwrites those and `r8` to
//! `r10`, as selection declares.

use super::machine::{AllocatedBuilder, Alu, Condition, MemoryWidth, Reg, RegisterWidth};
use faun_core::ir::natural::Run;

const WORD: MemoryWidth = MemoryWidth::Word;

/// The loop `run` is.
pub(crate) fn emit(asm: &mut AllocatedBuilder, run: Run) {
    match run {
        Run::Add => pairs(asm, Alu::AddCarry),
        Run::Sub => pairs(asm, Alu::SubtractBorrow),
        Run::Mul | Run::MulAdd | Run::MulSub => products(asm, run),
    }
}

/// `out = a ± c` over `n` digits, `(rdi, rsi, rdx, rcx)`: the carry stays in
/// the flags round the loop, so it is counted down by `dec`, which leaves
/// the carry alone, and stepped along by `lea`, which leaves every flag.
fn pairs(asm: &mut AllocatedBuilder, op: Alu) {
    let (done, next) = (asm.label(), asm.label());
    asm.xor_self(Reg::Rax);
    asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 64);
    asm.jump_if(Condition::Equal, done);
    // Clears the carry too.
    asm.xor_self(Reg::R8);
    asm.bind(next);
    asm.load_indexed(WORD, Reg::R9, (Reg::Rsi, Reg::R8), 0);
    asm.load_indexed(WORD, Reg::R10, (Reg::Rdx, Reg::R8), 0);
    asm.alu(op, Reg::R9, Reg::R10, 64);
    asm.store_indexed(WORD, Reg::R9, (Reg::Rdi, Reg::R8), 0);
    asm.add3(Reg::R8, Reg::R8, None, 8);
    asm.decrement(Reg::Rcx);
    asm.jump_if(Condition::NotEqual, next);
    asm.set_if(Condition::Below, Reg::Rax);
    asm.bind(done);
}

/// `out = a * x`, `out += a * x` or `out -= a * x` over `n` digits,
/// `(rdi, rsi, rdx, rcx)` with `x` in `rcx`, where `mul` wants it. Nothing
/// carries in the flags from one digit to the next, so the runs are
/// stepped through from their ends by an index going up to nought, which
/// says when to stop as it goes. What carries is in `r10`.
fn products(asm: &mut AllocatedBuilder, run: Run) {
    let (done, next) = (asm.label(), asm.label());
    asm.xor_self(Reg::R10);
    asm.mov_reg(Reg::R9, Reg::Rdx, RegisterWidth::Word);
    asm.shift(super::machine::ShiftDirection::Left, Reg::R9, 3, 64);
    asm.jump_if(Condition::Equal, done);
    asm.alu(Alu::Add, Reg::Rsi, Reg::R9, 64);
    asm.alu(Alu::Add, Reg::Rdi, Reg::R9, 64);
    asm.xor_self(Reg::R8);
    asm.alu(Alu::Subtract, Reg::R8, Reg::R9, 64);
    asm.bind(next);
    asm.load_indexed(WORD, Reg::Rax, (Reg::Rsi, Reg::R8), 0);
    asm.multiply_wide();
    asm.alu(Alu::Add, Reg::Rax, Reg::R10, 64);
    asm.alu_immediate(Alu::AddCarry, Reg::Rdx, 0, 64);
    let written = match run {
        Run::MulAdd => {
            asm.load_indexed(WORD, Reg::R10, (Reg::Rdi, Reg::R8), 0);
            asm.alu(Alu::Add, Reg::Rax, Reg::R10, 64);
            asm.alu_immediate(Alu::AddCarry, Reg::Rdx, 0, 64);
            Reg::Rax
        }
        Run::MulSub => {
            asm.load_indexed(WORD, Reg::R10, (Reg::Rdi, Reg::R8), 0);
            asm.alu(Alu::Subtract, Reg::R10, Reg::Rax, 64);
            asm.alu_immediate(Alu::AddCarry, Reg::Rdx, 0, 64);
            Reg::R10
        }
        _ => Reg::Rax,
    };
    asm.store_indexed(WORD, written, (Reg::Rdi, Reg::R8), 0);
    asm.mov_reg(Reg::R10, Reg::Rdx, RegisterWidth::Word);
    asm.alu_immediate(Alu::Add, Reg::R8, 8, 64);
    asm.jump_if(Condition::NotEqual, next);
    asm.bind(done);
    asm.mov_reg(Reg::Rax, Reg::R10, RegisterWidth::Word);
}
