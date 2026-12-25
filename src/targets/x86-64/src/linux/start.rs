//! What runs before a program: Linux's answers to a broken pipe and to a
//! stack that runs out.

use crate::machine::Assembler;
use crate::machine::{Address, Alu, Condition, MemoryWidth, Reg, RegisterWidth, ShiftDirection};

use super::system::{SYS_WRITE, SignalStack};

const SYS_RT_SIGACTION: u64 = 13;
const SIGPIPE: u64 = 13;
const SIGCHLD: u64 = 17;
const SIG_DFL: i8 = 0;
const SIG_IGN: i8 = 1;
const SIGSET_BYTES: u64 = 8;
const SYS_SIGALTSTACK: u64 = 131;
const SIGSEGV: u64 = 11;
/// x86-64 needs `sa_restorer` even for a handler that never returns.
const SA_SIGINFO_ONSTACK_RESTORER: u64 = 0x4 | 0x0800_0000 | 0x0400_0000;
/// This has room for the kernel's signal frame, which holds every register
/// state the processor saves, and for the handler's two words.
pub(crate) const SIGNAL_STACK_BYTES: u32 = 16 * 1024;
/// These are offsets of the fault address in `siginfo_t` and of the `rsp`
/// it faulted at in `ucontext_t`.
const SIGINFO_ADDRESS: i32 = 16;
const UCONTEXT_RSP: i32 = 160;
/// A fault up to this power of two above `rsp` still counts as the stack
/// running out, because a frame's slots lie above where `rsp` was moved to.
const STACK_FAULT_REACH_BITS: u8 = 16;
/// The exit status is the one after the heap's, which is 2.
const STACK_OVERFLOW_MESSAGE: &[u8; 16] = b"stack overflow\n\0";
const STACK_OVERFLOW_STATUS: u64 = 3;
const STDERR: u64 = 2;

/// Ignoring `SIGPIPE` makes a write to a pipe nobody reads return `EPIPE`.
///
/// A child inherits this, so its parent must restore the default in it.
pub(crate) fn ignore_broken_pipes(asm: &mut Assembler) {
    set_signal(asm, SIGPIPE, SIG_IGN);
}

fn set_signal(asm: &mut Assembler, signal: u64, action: i8) {
    // Zero also says no old action is to be written.
    asm.materialize(Reg::Rdx, 0);
    for _ in 0..3 {
        asm.push_reg(Reg::Rdx);
    }
    asm.push_imm8(action);
    asm.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
    asm.materialize(Reg::Rdi, signal);
    asm.materialize(Reg::R10, SIGSET_BYTES);
    asm.materialize(Reg::Rax, SYS_RT_SIGACTION);
    asm.syscall();
    // The words stay on the stack, and it stays aligned.
}

/// How a program this one starts ended is kept until it is asked for only
/// where `SIGCHLD` is not ignored, as it is where whoever ran this program
/// ignored it.
pub(crate) fn keep_ended_programs(asm: &mut Assembler) {
    set_signal(asm, SIGCHLD, SIG_DFL);
}

/// This reports a stack overflow rather than end with a bare `SIGSEGV`, and
/// ends the program with the system call `exit`.
pub(crate) fn report_stack_overflow(asm: &mut Assembler, stack: &SignalStack, exit: u64) {
    // Zero is the flags, and also says no old stack is to be written.
    asm.materialize(Reg::Rsi, 0);
    match *stack {
        SignalStack::Global(data) => {
            // The eight words pushed here keep the stack aligned.
            asm.push_reg(Reg::Rsi);
            asm.materialize(Reg::Rax, u64::from(SIGNAL_STACK_BYTES));
            asm.push_reg(Reg::Rax);
            asm.push_reg(Reg::Rsi);
            asm.load_data_address(Reg::Rax, data);
            asm.push_reg(Reg::Rax);
        }
        SignalStack::Frame => {
            asm.open_frame(SIGNAL_STACK_BYTES / 8 - 1);
            asm.materialize(Reg::Rax, u64::from(SIGNAL_STACK_BYTES));
            asm.push_reg(Reg::Rax);
            asm.push_reg(Reg::Rsi);
            asm.push_reg(Reg::Rsp);
        }
    }
    asm.mov_reg(Reg::Rdi, Reg::Rsp, RegisterWidth::Word);
    asm.materialize(Reg::Rax, SYS_SIGALTSTACK);
    asm.syscall();

    // The mask and the restorer are the zero `rsi` still holds, which
    // `syscall` leaves alone.
    asm.push_reg(Reg::Rsi);
    asm.push_reg(Reg::Rsi);
    asm.materialize(Reg::Rax, SA_SIGINFO_ONSTACK_RESTORER);
    asm.push_reg(Reg::Rax);
    let install = asm.label();
    // The call steps over the handler, so it pushes the handler's address.
    asm.call(install);
    handle_stack_fault(asm, exit);
    asm.bind(install);
    asm.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
    asm.materialize(Reg::Rdi, SIGSEGV);
    // Zero also says no old action is to be written.
    asm.materialize(Reg::Rdx, 0);
    asm.materialize(Reg::R10, SIGSET_BYTES);
    asm.materialize(Reg::Rax, SYS_RT_SIGACTION);
    asm.syscall();
}

/// On any other fault the handler faults in turn, with `SIGSEGV` held back
/// while it runs, so the kernel ends the program with it as before.
fn handle_stack_fault(asm: &mut Assembler, exit: u64) {
    let other = asm.label();
    asm.load(
        MemoryWidth::Word,
        Reg::Rax,
        Address::at(Reg::Rsi, SIGINFO_ADDRESS),
    );
    asm.load(
        MemoryWidth::Word,
        Reg::Rcx,
        Address::at(Reg::Rdx, UCONTEXT_RSP),
    );
    asm.alu(Alu::Subtract, Reg::Rax, Reg::Rcx, 64);
    asm.alu_immediate(Alu::Add, Reg::Rax, 8, 64);
    asm.shift(ShiftDirection::Right, Reg::Rax, STACK_FAULT_REACH_BITS, 64);
    asm.jump_if(Condition::NotEqual, other);
    let (first, second) = STACK_OVERFLOW_MESSAGE.split_at(8);
    for word in [second, first] {
        let word = u64::from_le_bytes(word.try_into().expect("eight bytes"));
        asm.materialize(Reg::Rax, word);
        asm.push_reg(Reg::Rax);
    }
    asm.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
    asm.materialize(Reg::Rdi, STDERR);
    let length = STACK_OVERFLOW_MESSAGE.len() - 1;
    asm.materialize(Reg::Rdx, u64::try_from(length).expect("a short message"));
    asm.materialize(Reg::Rax, SYS_WRITE.into());
    asm.syscall();
    asm.materialize(Reg::Rdi, STACK_OVERFLOW_STATUS);
    asm.materialize(Reg::Rax, exit);
    asm.syscall();
    asm.bind(other);
    asm.halt();
}
