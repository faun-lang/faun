//! What Linux reads from outside the program: its clocks and its entropy.

use faun_x86_64::{Alu, Reg, RegisterWidth, Site};

use super::Linux;
use crate::vdso;

const SYS_GETRANDOM: u64 = 318;
const SYS_CLOCK_GETTIME: u64 = 228;
const SYS_CLOCK_NANOSLEEP: u64 = 230;
const TIMER_ABSTIME: u64 = 1;
const NANOS_PER_SECOND: u64 = 1_000_000_000;

/// No flags selects the urandom source, which blocks only until the
/// kernel's generator is first ready.
pub(super) fn random(_: &mut Linux, site: &mut Site) {
    let out = &mut *site.out;
    out.materialize(Reg::Rdx, 0);
    out.materialize(Reg::Rax, SYS_GETRANDOM);
    out.asm.syscall();
    out.forget_all();
}

/// The `timespec` starts as zeros, so a clock the kernel cannot read gives
/// zero. Where the start found the vDSO's `clock_gettime`, it is called
/// instead to avoid the kernel.
pub(super) fn clock(linux: &mut Linux, site: &mut Site) {
    let out = &mut *site.out;
    let joined = out.asm.label();
    if let Some(slot) = linux.vdso {
        vdso::call_vdso_clock(out, slot, joined);
    }
    out.materialize(Reg::Rax, 0);
    out.asm.push_reg(Reg::Rax);
    out.asm.push_reg(Reg::Rax);
    out.asm.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
    out.materialize(Reg::Rax, SYS_CLOCK_GETTIME);
    out.asm.syscall();
    out.forget_all();
    out.forget(Reg::Rsi);
    out.asm.pop(Reg::Rax);
    out.materialize(Reg::Rcx, NANOS_PER_SECOND);
    out.asm.multiply(Reg::Rax, Reg::Rcx);
    out.asm.pop(Reg::Rcx);
    out.asm.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
    out.asm.bind(joined);
    out.forget_all();
}

/// With `TIMER_ABSTIME` the clock sleeps until it reads the deadline, so a
/// deadline already past wakes at once, and a sleep a signal interrupts is
/// requested again unchanged.
pub(super) fn sleep(_: &mut Linux, site: &mut Site) {
    let out = &mut *site.out;
    out.materialize(Reg::Rdx, 0);
    out.materialize(Reg::Rcx, NANOS_PER_SECOND);
    out.asm.divide(RegisterWidth::Word);
    out.asm.push_reg(Reg::Rdx);
    out.asm.push_reg(Reg::Rax);
    out.asm.mov_reg(Reg::Rdx, Reg::Rsp, RegisterWidth::Word);
    out.materialize(Reg::Rsi, TIMER_ABSTIME);
    out.materialize(Reg::R10, 0);
    out.materialize(Reg::Rax, SYS_CLOCK_NANOSLEEP);
    out.asm.syscall();
    out.forget_all();
    out.asm.pop(Reg::Rcx);
    out.asm.pop(Reg::Rcx);
    out.forget(Reg::Rcx);
    out.forget(Reg::Rdx);
    out.forget(Reg::Rsi);
    out.forget(Reg::R10);
}
