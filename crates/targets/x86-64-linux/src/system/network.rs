//! What a server asks of Linux beyond its numbered calls.

use faun_x86_64::{Alu, Condition, Reg, RegisterWidth, Site};

use super::Linux;

const SYS_RT_SIGPROCMASK: u64 = 14;
/// The system module's buffer holds `EPOLL_EVENTS` events.
const SYS_EPOLL_WAIT: u64 = 232;
const EPOLL_EVENTS: u64 = 64;
const EPOLL_EVENT_BYTES: u32 = 12;

/// The kernel takes where to write the old set before the new set's size,
/// and zero says not to write it.
pub(super) fn signal_mask(_: &mut Linux, site: &mut Site) {
    let out = &mut *site.out;
    out.asm.push_reg(Reg::Rdx);
    out.asm.push_reg(Reg::R10);
    out.mov_reg(Reg::R10, Reg::Rdx, RegisterWidth::Word);
    out.asm.xor_self(Reg::Rdx);
    out.forget_all();
    out.materialize(Reg::Rax, SYS_RT_SIGPROCMASK);
    out.asm.syscall();
    out.asm.pop(Reg::R10);
    out.asm.pop(Reg::Rdx);
    out.forget_all();
}

/// The buffer always holds `EPOLL_EVENTS` packed events of twelve bytes. The
/// result is the bytes filled, so a read of them is as long as they are. A
/// `-errno` result stays.
pub(super) fn events(_: &mut Linux, site: &mut Site) {
    let out = &mut *site.out;
    let done = out.asm.label();
    out.materialize(Reg::Rdx, EPOLL_EVENTS);
    out.materialize(Reg::Rax, SYS_EPOLL_WAIT);
    out.asm.syscall();
    out.forget_all();
    out.forget(Reg::Rdx);
    out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    out.asm.jump_if(Condition::Sign, done);
    out.asm.mov_imm32(Reg::Rcx, EPOLL_EVENT_BYTES);
    out.asm.multiply(Reg::Rax, Reg::Rcx);
    out.asm.bind(done);
    out.forget(Reg::Rcx);
}
