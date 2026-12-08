//! What Linux does for a program: how it starts, its system calls and how it
//! ends.

use faun_core::ir::{DataId, Program};
use faun_x86_64::{
    Alu, Condition, Emitter, MemoryWidth, Operation, ProgramUses, Reg, RegisterWidth,
    ShiftDirection, System,
};

use crate::vdso;

/// These are no system calls, and no system call has their numbers.
const ARGUMENT_COUNT: u64 = u64::MAX;
const ARGUMENT_ARRAY: u64 = u64::MAX - 1;
const SIGNAL_MASK: u64 = u64::MAX - 2;
const REMAP: u64 = u64::MAX - 3;
const FILE_SIZE: u64 = u64::MAX - 4;
const SYS_FSTAT: u64 = 5;
/// `struct stat` on x86-64, and where in it the size is.
const STAT_BYTES: i32 = 144;
const STAT_SIZE: i32 = 48;
const RESERVE: u64 = u64::MAX - 5;
const COMMIT: u64 = u64::MAX - 6;
const DECOMMIT: u64 = u64::MAX - 7;
const SYS_MPROTECT: u64 = 10;
/// Pages reserved this way are charged to no limit until they are made
/// writable, and given back by mapping them so again.
const MAP_RESERVED: u64 = MAP_PRIVATE_ANONYMOUS | 0x4000;
const MAP_FIXED: u64 = 0x10;
const SYS_MUNMAP: u64 = 11;
const SYS_BRK: u64 = 12;
const SYS_MREMAP: u64 = 25;
const MREMAP_MAYMOVE: u64 = 1;
const SYS_RT_SIGPROCMASK: u64 = 14;
const SYS_READ: u64 = 0;
const SYS_WRITE: u64 = 1;
const SYS_CLOSE: u64 = 3;
const SYS_OPENAT2: u64 = 437;
const SYS_GETRANDOM: u64 = 318;
const SYS_CLOCK_GETTIME: u64 = 228;
const NANOS_PER_SECOND: u64 = 1_000_000_000;
/// The system module's buffer holds `EPOLL_EVENTS` events.
const SYS_EPOLL_WAIT: u64 = 232;
const EPOLL_EVENTS: u64 = 64;
const EPOLL_EVENT_BYTES: u32 = 12;
const SYS_CLOCK_NANOSLEEP: u64 = 230;
const TIMER_ABSTIME: u64 = 1;
const AT_FDCWD: u64 = (-100i64).cast_unsigned();
/// The kernel rejects a path that escapes the directory by `..`, from the
/// root, or through a link.
const RESOLVE_BENEATH: i8 = 0x08;
const OPEN_HOW_BYTES: u64 = 24;
const SYS_MMAP: u64 = 9;
const SYS_RT_SIGACTION: u64 = 13;
const SIGPIPE: u64 = 13;
const SIGSET_BYTES: u64 = 8;
const SYS_SIGALTSTACK: u64 = 131;
const SIGSEGV: u64 = 11;
/// x86-64 needs `sa_restorer` even for a handler that never returns.
const SA_SIGINFO_ONSTACK_RESTORER: u64 = 0x4 | 0x0800_0000 | 0x0400_0000;
/// This has room for the kernel's signal frame, which holds every register
/// state the processor saves, and for the handler's two words.
const SIGNAL_STACK_BYTES: u32 = 16 * 1024;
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
const SYS_EXIT: u64 = 60;
const STDERR: u64 = 2;
const PROT_READ_WRITE: u64 = 0x3;
const MAP_PRIVATE_ANONYMOUS: u64 = 0x22;

pub(crate) struct Linux {
    /// Where the start writes the address of the vDSO's `clock_gettime`.
    pub(crate) vdso: Option<DataId>,
    /// The start keeps what `rsp` was in `rbx`: the address of the argument
    /// count, with the arguments' addresses above it.
    pub(crate) reads_arguments: bool,
    /// Where the handler of a stack overflow runs. In the globals its pages
    /// are touched only by an overflow; in the start's frame they would push
    /// every other frame a page further from the top of the stack.
    pub(crate) signal_stack: SignalStack,
}

pub(crate) enum SignalStack {
    Global(DataId),
    /// A program without globals is not given a writable mapping for it.
    Frame,
}

impl SignalStack {
    pub(crate) fn in_program(program: &mut Program) -> Self {
        if program.globals().is_empty() {
            Self::Frame
        } else {
            let bytes = usize::try_from(SIGNAL_STACK_BYTES).expect("a small stack");
            Self::Global(program.global(&vec![0; bytes]))
        }
    }
}

impl System for Linux {
    fn number(&self, routine: &str) -> Option<u64> {
        number(routine)
    }

    fn start(&mut self, uses: ProgramUses, out: &mut Emitter) {
        if self.reads_arguments {
            out.mov_reg(Reg::Rbx, Reg::Rsp, RegisterWidth::Word);
        }
        if uses.clock
            && let Some(slot) = self.vdso
        {
            vdso::find_vdso_clock(out, slot);
        }
        if uses.recursion {
            report_stack_overflow(out, &self.signal_stack);
        }
        if uses.writes {
            ignore_broken_pipes(out);
        }
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each operation")]
    fn perform(&mut self, operation: Operation, out: &mut Emitter) {
        match operation {
            Operation::WriteFd | Operation::ReadFd | Operation::CloseFd => {
                let call = match operation {
                    Operation::WriteFd => SYS_WRITE,
                    Operation::ReadFd => SYS_READ,
                    _ => SYS_CLOSE,
                };
                out.materialize(Reg::Rax, call);
                out.asm.syscall();
                out.forget_all();
                // The count, or `-errno`, is already where the kernel left it.
            }
            Operation::Random => {
                // No flags selects the urandom source, which blocks only
                // until the kernel's generator is first ready.
                out.materialize(Reg::Rdx, 0);
                out.materialize(Reg::Rax, SYS_GETRANDOM);
                out.asm.syscall();
                out.forget_all();
            }
            Operation::Clock => {
                // The `timespec` starts as zeros, so a clock the kernel cannot
                // read gives zero. Where the start found the vDSO's
                // `clock_gettime`, it is called instead to avoid the kernel.
                let joined = out.asm.label();
                if let Some(slot) = self.vdso {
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
            Operation::Numbered(ARGUMENT_COUNT) => {
                out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rbx, 0);
                out.forget(Reg::Rax);
            }
            Operation::Numbered(ARGUMENT_ARRAY) => {
                out.asm.add3(Reg::Rax, Reg::Rbx, None, 8);
                out.forget(Reg::Rax);
            }
            Operation::Numbered(SIGNAL_MASK) => {
                // The kernel takes where to write the old set before the new
                // set's size, and zero says not to write it.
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
            Operation::Numbered(REMAP) => {
                // The kernel may move the pages wherever the mapping cannot
                // grow where it lies.
                out.asm.push_reg(Reg::R10);
                out.materialize(Reg::R10, MREMAP_MAYMOVE);
                out.materialize(Reg::Rax, SYS_MREMAP);
                out.asm.syscall();
                out.asm.pop(Reg::R10);
                out.forget_all();
            }
            Operation::Numbered(FILE_SIZE) => {
                // `fstat` fills a `struct stat` on the stack, and the routine
                // returns the size it holds, or `-errno`. `rsi` is kept.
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
            Operation::Numbered(RESERVE) => {
                keeping(
                    out,
                    &[Reg::Rsi, Reg::Rdx, Reg::R10, Reg::R8, Reg::R9],
                    |out| {
                        out.asm.mov_reg(Reg::Rsi, Reg::Rdi, RegisterWidth::Word);
                        out.forget_all();
                        out.materialize(Reg::Rdi, 0);
                        map_none(out, MAP_RESERVED);
                    },
                );
            }
            Operation::Numbered(COMMIT) => {
                out.asm.push_reg(Reg::Rdx);
                out.materialize(Reg::Rdx, PROT_READ_WRITE);
                out.materialize(Reg::Rax, SYS_MPROTECT);
                out.asm.syscall();
                out.asm.pop(Reg::Rdx);
                out.forget_all();
            }
            Operation::Numbered(DECOMMIT) => {
                // A fresh mapping in their place drops the pages and their
                // charge at once, where `madvise` would keep the charge.
                keeping(out, &[Reg::Rdx, Reg::R10, Reg::R8, Reg::R9], |out| {
                    map_none(out, MAP_RESERVED | MAP_FIXED);
                });
            }
            Operation::Numbered(number) => {
                // The arguments are already where the kernel reads them.
                out.materialize(Reg::Rax, number);
                out.asm.syscall();
                out.forget_all();
            }
            Operation::EpollWait => {
                // The buffer always holds `EPOLL_EVENTS` packed events of
                // twelve bytes. The result is the bytes filled, so a read of
                // them is as long as they are. A `-errno` result stays.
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
            Operation::Sleep => {
                // With `TIMER_ABSTIME` the clock sleeps until it reads the
                // deadline, so a deadline already past wakes at once, and a
                // sleep a signal interrupts is requested again unchanged.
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
            Operation::OpenAt { flags, mode, .. } => {
                // `openat2`'s `how` holds the flags, the mode for a created
                // file, and that the path resolves beneath the working
                // directory. Pushing each first leaves its source unchanged.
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
            Operation::Grow => {
                out.materialize(Reg::Rax, SYS_MMAP);
                out.materialize(Reg::Rdi, 0);
                out.materialize(Reg::Rdx, PROT_READ_WRITE);
                out.materialize(Reg::R10, MAP_PRIVATE_ANONYMOUS);
                out.materialize(Reg::R8, u64::MAX);
                out.materialize(Reg::R9, 0);
                out.asm.syscall();
                out.forget_all();
            }
        }
    }

    fn exit(&mut self, out: &mut Emitter) {
        out.materialize(Reg::Rax, SYS_EXIT);
        out.asm.syscall();
    }

    fn finish(&mut self, _: &mut Emitter) {}
}

/// Perform `operation` and leave the registers `kept` as they were.
fn keeping(out: &mut Emitter, kept: &[Reg], operation: impl FnOnce(&mut Emitter)) {
    for &reg in kept {
        out.asm.push_reg(reg);
    }
    operation(out);
    for &reg in kept.iter().rev() {
        out.asm.pop(reg);
    }
    out.forget_all();
}

/// Map the `rsi` bytes at `rdi` with no access, with `flags`.
fn map_none(out: &mut Emitter, flags: u64) {
    out.materialize(Reg::Rdx, 0);
    out.materialize(Reg::R10, flags);
    out.materialize(Reg::R8, u64::MAX);
    out.materialize(Reg::R9, 0);
    out.materialize(Reg::Rax, SYS_MMAP);
    out.asm.syscall();
}

/// Ignoring `SIGPIPE` makes a write to a pipe nobody reads return `EPIPE`.
///
/// A child inherits this, so its parent must restore the default in it.
fn ignore_broken_pipes(out: &mut Emitter) {
    // Zero also says no old action is to be written.
    out.materialize(Reg::Rdx, 0);
    for _ in 0..3 {
        out.asm.push_reg(Reg::Rdx);
    }
    out.asm.push_imm8(1);
    out.asm.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
    out.materialize(Reg::Rdi, SIGPIPE);
    out.materialize(Reg::R10, SIGSET_BYTES);
    out.materialize(Reg::Rax, SYS_RT_SIGACTION);
    out.asm.syscall();
    // The words stay on the stack, and it stays aligned.
    out.forget_all();
}

/// This reports a stack overflow rather than end with a bare `SIGSEGV`.
fn report_stack_overflow(out: &mut Emitter, stack: &SignalStack) {
    // Zero is the flags, and also says no old stack is to be written.
    out.materialize(Reg::Rsi, 0);
    match *stack {
        SignalStack::Global(data) => {
            // The eight words pushed here keep the stack aligned.
            out.asm.push_reg(Reg::Rsi);
            out.materialize(Reg::Rax, u64::from(SIGNAL_STACK_BYTES));
            out.asm.push_reg(Reg::Rax);
            out.asm.push_reg(Reg::Rsi);
            out.load_data_address(Reg::Rax, data);
            out.asm.push_reg(Reg::Rax);
        }
        SignalStack::Frame => {
            out.asm.open_frame(SIGNAL_STACK_BYTES / 8 - 1);
            out.materialize(Reg::Rax, u64::from(SIGNAL_STACK_BYTES));
            out.asm.push_reg(Reg::Rax);
            out.asm.push_reg(Reg::Rsi);
            out.asm.push_reg(Reg::Rsp);
        }
    }
    out.asm.mov_reg(Reg::Rdi, Reg::Rsp, RegisterWidth::Word);
    out.materialize(Reg::Rax, SYS_SIGALTSTACK);
    out.asm.syscall();
    out.forget_all();

    // The mask and the restorer are the zero `rsi` still holds, which
    // `syscall` leaves alone.
    out.asm.push_reg(Reg::Rsi);
    out.asm.push_reg(Reg::Rsi);
    out.materialize(Reg::Rax, SA_SIGINFO_ONSTACK_RESTORER);
    out.asm.push_reg(Reg::Rax);
    let install = out.asm.label();
    // The call steps over the handler, so it pushes the handler's address.
    out.asm.call(install);
    handle_stack_fault(out);
    out.asm.bind(install);
    out.forget_all();
    out.asm.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
    out.materialize(Reg::Rdi, SIGSEGV);
    // Zero also says no old action is to be written.
    out.materialize(Reg::Rdx, 0);
    out.materialize(Reg::R10, SIGSET_BYTES);
    out.materialize(Reg::Rax, SYS_RT_SIGACTION);
    out.asm.syscall();
    out.forget_all();
}

/// On any other fault the handler faults in turn, with `SIGSEGV` held back
/// while it runs, so the kernel ends the program with it as before.
fn handle_stack_fault(out: &mut Emitter) {
    out.forget_all();
    let other = out.asm.label();
    out.asm
        .load(MemoryWidth::Word, Reg::Rax, Reg::Rsi, SIGINFO_ADDRESS);
    out.asm
        .load(MemoryWidth::Word, Reg::Rcx, Reg::Rdx, UCONTEXT_RSP);
    out.asm.alu(Alu::Subtract, Reg::Rax, Reg::Rcx, 64);
    out.asm.alu_immediate(Alu::Add, Reg::Rax, 8, 64);
    out.asm
        .shift(ShiftDirection::Right, Reg::Rax, STACK_FAULT_REACH_BITS, 64);
    out.asm.jump_if(Condition::NotEqual, other);
    let (first, second) = STACK_OVERFLOW_MESSAGE.split_at(8);
    for word in [second, first] {
        let word = u64::from_le_bytes(word.try_into().expect("eight bytes"));
        out.materialize(Reg::Rax, word);
        out.asm.push_reg(Reg::Rax);
    }
    out.asm.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
    out.materialize(Reg::Rdi, STDERR);
    let length = STACK_OVERFLOW_MESSAGE.len() - 1;
    out.materialize(Reg::Rdx, u64::try_from(length).expect("a short message"));
    out.materialize(Reg::Rax, SYS_WRITE);
    out.asm.syscall();
    out.forget_all();
    out.materialize(Reg::Rdi, STACK_OVERFLOW_STATUS);
    out.materialize(Reg::Rax, SYS_EXIT);
    out.asm.syscall();
    out.asm.bind(other);
    out.asm.halt();
}

pub(crate) fn number(routine: &str) -> Option<u64> {
    match routine {
        "argument_count" => Some(ARGUMENT_COUNT),
        "argument_array" => Some(ARGUMENT_ARRAY),
        "signal_mask!" => Some(SIGNAL_MASK),
        "remap" => Some(REMAP),
        "size!" => Some(FILE_SIZE),
        "unmap" => Some(SYS_MUNMAP),
        "set_heap_end" => Some(SYS_BRK),
        "reserve" => Some(RESERVE),
        "commit" => Some(COMMIT),
        "decommit" => Some(DECOMMIT),
        _ => syscall_number(routine),
    }
}

/// Each routine listed passes its words as the kernel reads them and returns
/// what the kernel returns.
fn syscall_number(name: &str) -> Option<u64> {
    Some(match name {
        "write_pieces!" => 20,
        "socket!" => 41,
        "bind!" => 49,
        "listen!" => 50,
        "option!" => 54,
        "control!" => 72,
        "watch!" => 233,
        "accept_from!" => 288,
        "signal_fd!" => 289,
        "poller!" => 291,
        _ => return None,
    })
}
