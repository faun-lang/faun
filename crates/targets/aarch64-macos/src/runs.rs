//! The natural runtime's digit runs, as this machine runs them: one loop
//! each, the carry kept in the flags from one digit to the next by `adcs`
//! and `sbcs`, or a product's high word added in by `adc`, where the
//! machine IR would work each carry out again from comparisons.
//!
//! Each takes its four values where a call hands them on, x0 to x3, and
//! answers in x0, overwriting x0 to x7, as selection declares. Each walks
//! its runs from their starts with post-indexed loads and stores, and
//! counts down with `sub` and `cbnz`, which leave the carry alone.

use crate::machine::{Builder, Inst, Reg};
use faun_core::ir::natural::Run;

/// The loop `run` is.
pub(crate) fn emit(asm: &mut Builder, run: Run) {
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

fn code(reg: Reg) -> u32 {
    reg.code()
}

/// `ldr dst, [base], #8`.
fn load_next(dst: Reg, base: Reg) -> Inst {
    Inst::Raw(0xF840_8400 | (code(base) << 5) | code(dst))
}

/// `str src, [base], #8`.
fn store_next(src: Reg, base: Reg) -> Inst {
    Inst::Raw(0xF800_8400 | (code(base) << 5) | code(src))
}

/// `adcs` or `sbcs`.
fn carried(sign: Sign, dst: Reg, left: Reg, right: Reg) -> Inst {
    let base = match sign {
        Sign::Subtract => 0xFA00_0000,
        Sign::Add => 0xBA00_0000,
    };
    Inst::Raw(base | (code(right) << 16) | (code(left) << 5) | code(dst))
}

/// `adds` or `subs`.
fn flagged(sign: Sign, dst: Reg, left: Reg, right: Reg) -> Inst {
    let base = match sign {
        Sign::Subtract => 0xEB00_0000,
        Sign::Add => 0xAB00_0000,
    };
    Inst::Raw(base | (code(right) << 16) | (code(left) << 5) | code(dst))
}

/// `sub reg, reg, #1` and `cbnz reg, again`.
fn count_down(asm: &mut Builder, reg: Reg, again: crate::machine::Label) {
    asm.add_imm(reg, reg, -1, true);
    asm.push(Inst::JumpZero {
        reg,
        nonzero: true,
        wide: true,
        target: again,
    });
}

/// `out = a ± c` over `n` digits, `(x0, x1, x2, x3)`, answering what carries
/// out, or the borrow. A subtraction's carry is set where nothing is
/// borrowed, so it starts set.
fn pairs(asm: &mut Builder, sign: Sign) {
    let (out, a, c, n) = (Reg::x(0), Reg::x(1), Reg::x(2), Reg::x(3));
    let (left, right) = (Reg::x(4), Reg::x(5));
    let (again, none, done) = (asm.label(), asm.label(), asm.label());
    asm.push(Inst::JumpZero {
        reg: n,
        nonzero: false,
        wide: true,
        target: none,
    });
    asm.push(flagged(sign, Reg::ZR, Reg::ZR, Reg::ZR));
    asm.bind(again);
    asm.push(load_next(left, a));
    asm.push(load_next(right, c));
    asm.push(carried(sign, left, left, right));
    asm.push(store_next(left, out));
    count_down(asm, n, again);
    // cset x0, hs, or lo for a borrow.
    asm.push(Inst::Raw(match sign {
        Sign::Subtract => 0x9A9F_27E0,
        Sign::Add => 0x9A9F_37E0,
    }));
    asm.jump(done);
    asm.bind(none);
    asm.mov_imm(Reg::x(0), 0);
    asm.bind(done);
}

/// `out = a * x`, `out += a * x` or `out -= a * x` over `n` digits,
/// `(x0, x1, x2, x3)`, answering the word that carries out, or is
/// borrowed: what carries from one digit to the next is in x6.
#[expect(
    clippy::too_many_lines,
    reason = "one step per instruction of the loop"
)]
fn products(asm: &mut Builder, run: Run) {
    let (out, a, n, x) = (Reg::x(0), Reg::x(1), Reg::x(2), Reg::x(3));
    let (high, low, carry, old) = (Reg::x(4), Reg::x(5), Reg::x(6), Reg::x(7));
    let (again, done) = (asm.label(), asm.label());
    asm.mov_imm(carry, 0);
    asm.push(Inst::JumpZero {
        reg: n,
        nonzero: false,
        wide: true,
        target: done,
    });
    asm.bind(again);
    asm.push(load_next(high, a));
    asm.push(Inst::MulAdd {
        dst: low,
        left: high,
        right: x,
        add: Reg::ZR,
        sub: false,
        wide: true,
    });
    asm.push(Inst::UMulHigh {
        dst: high,
        left: high,
        right: x,
    });
    asm.push(flagged(Sign::Add, low, low, carry));
    // adc carry, high, xzr
    asm.push(Inst::Raw(0x9A1F_0000 | (code(high) << 5) | code(carry)));
    let written = match run {
        Run::MulAdd => {
            asm.load(crate::machine::MemWidth::B64, old, out, 0);
            asm.push(flagged(Sign::Add, low, low, old));
            asm.push(Inst::Raw(0x9A1F_0000 | (code(carry) << 5) | code(carry)));
            low
        }
        Run::MulSub => {
            asm.load(crate::machine::MemWidth::B64, old, out, 0);
            asm.push(flagged(Sign::Subtract, old, old, low));
            // cinc carry, carry, lo: one more where it borrowed.
            asm.push(Inst::Raw(
                0x9A80_2400 | (code(carry) << 16) | (code(carry) << 5) | code(carry),
            ));
            old
        }
        _ => low,
    };
    asm.push(store_next(written, out));
    count_down(asm, n, again);
    asm.bind(done);
    asm.mov(Reg::x(0), carry);
}
