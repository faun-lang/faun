//! A descriptor's bytes move where they lie.

use faun_x86_64::{Alu, Condition, Effect, MemoryWidth, Plan, Reg, RegisterWidth, Routine, Site};

use super::{Linux, SYS_WRITE};

const SYS_READ: u64 = 0;
const SYS_CLOSE: u64 = 3;
const SYS_FSTAT: u64 = 5;
/// `struct stat` on x86-64, and where in it the size is.
const STAT_BYTES: i32 = 144;
const STAT_SIZE: i32 = 48;
const SYS_OPENAT2: u64 = 437;
const AT_FDCWD: u64 = (-100i64).cast_unsigned();
/// The kernel rejects a path that escapes the directory by `..`, from the
/// root, or through a link.
const RESOLVE_BENEATH: i8 = 0x08;
const OPEN_HOW_BYTES: u64 = 24;

/// The count, or `-errno`, is already where the kernel left it.
fn transfer(site: &mut Site, call: u64) {
    site.out.materialize(Reg::Rax, call);
    site.out.asm.syscall();
    site.out.forget_all();
}

pub(super) fn write(_: &mut Linux, site: &mut Site) {
    transfer(site, SYS_WRITE);
}

pub(super) fn read(_: &mut Linux, site: &mut Site) {
    transfer(site, SYS_READ);
}

pub(super) fn close(_: &mut Linux, site: &mut Site) {
    transfer(site, SYS_CLOSE);
}

/// The path comes first, where `openat2` reads it, and the rest goes to the
/// stack from any register.
pub(super) const OPEN: Routine<Linux> = Routine {
    body: open,
    plan: Plan {
        operands: &[Some(Reg::Rsi)],
        result: Some(Reg::Rax),
        clobbers: &[Reg::Rax, Reg::Rcx, Reg::R11, Reg::Rdi, Reg::Rdx, Reg::R10],
        scratch: &[Reg::Rdi, Reg::Rdx, Reg::R10],
        effect: Effect::None,
    },
};

/// `openat2`'s `how` holds the flags, the mode for a created file, and that
/// the path resolves beneath the working directory. Pushing each first
/// leaves its source unchanged.
fn open(_: &mut Linux, site: &mut Site) {
    let (flags, mode) = (site.operand(2), site.operand(3));
    let out = &mut *site.out;
    out.asm.push_imm8(RESOLVE_BENEATH);
    out.asm.push_reg(mode);
    out.asm.push_reg(flags);
    out.asm.mov_reg(Reg::Rdx, Reg::Rsp, RegisterWidth::Word);
    out.materialize(Reg::Rdi, AT_FDCWD);
    out.materialize(Reg::R10, OPEN_HOW_BYTES);
    out.materialize(Reg::Rax, SYS_OPENAT2);
    out.asm.syscall();
    out.forget_all();
    for _ in 0..3 {
        out.asm.pop(Reg::Rcx);
    }
}

/// `fstat` fills a `struct stat` on the stack, and the routine returns the
/// size it holds, or `-errno`. `rsi` is kept.
pub(super) fn size(_: &mut Linux, site: &mut Site) {
    let out = &mut *site.out;
    let done = out.asm.label();
    out.asm.push_reg(Reg::Rsi);
    out.asm
        .alu_immediate(Alu::Subtract, Reg::Rsp, STAT_BYTES, 64);
    out.asm.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
    out.materialize(Reg::Rax, SYS_FSTAT);
    out.asm.syscall();
    out.forget_all();
    out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    out.asm.jump_if(Condition::NotEqual, done);
    out.asm
        .load(MemoryWidth::Word, Reg::Rax, Reg::Rsp, STAT_SIZE);
    out.asm.bind(done);
    out.asm.alu_immediate(Alu::Add, Reg::Rsp, STAT_BYTES, 64);
    out.asm.pop(Reg::Rsi);
    out.forget_all();
}
