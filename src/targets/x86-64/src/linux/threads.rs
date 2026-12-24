//! Threads that share the program's code and constants and nothing it writes.
//!
//! Everything a Faun program writes lies in its globals, on its stack or in
//! mappings its allocator asked for, whose heads are in the globals. So a
//! thread with its own copy of the globals has its own heap, and no
//! allocation or count is ever seen by two threads. In a program that starts
//! threads each address of a global is found through `fs`, which points at a
//! block of the thread's own. In any other program nothing changes.

use crate::emitter::Emitter;
use crate::machine::{Alu, Condition, MemoryWidth, Reg, RegisterWidth};
use crate::system::Builder;
use faun_machine::ir::{DataId, Origin, Program, Width};
use faun_regalloc::registers::VReg;

const SYS_MPROTECT: u16 = 10;
const SYS_MUNMAP: u16 = 11;
const SYS_MMAP: u16 = 9;
const SYS_CLONE: u64 = 56;
const SYS_EXIT: u32 = 60;
const SYS_SIGALTSTACK: u64 = 131;
const SYS_ARCH_PRCTL: u64 = 158;
const ARCH_SET_FS: u64 = 0x1002;
const PROT_READ_WRITE: u64 = 0x3;
/// Private, anonymous and without swap set aside for a stack never used.
const MAP_STACK: u64 = 0x4022;
/// `VM | FS | FILES | SIGHAND | THREAD | SYSVSEM | SETTLS`.
const CLONE_FLAGS: u64 = 0xD_0F00;

/// The number the bytes every thread's globals start as are kept under.
pub(super) const TEMPLATE: u8 = 4;
/// The number the words that every thread shares are kept under: the threads
/// that wait for another function to run.
pub(super) const IDLE: u8 = 5;
pub(super) const IDLE_BYTES: usize = 32 * 8;

/// A thread's mapping: a page no one may touch, its stack, the stack of its
/// fault handler, its globals and its block.
const GUARD_BYTES: u64 = 4096;
/// As large as Linux gives a program's first thread. A page is in memory only
/// once it is touched.
const STACK_BYTES: u64 = 8 * 1024 * 1024;
const SIGNAL_STACK_BYTES: u64 = 16 * 1024;
const GLOBALS_AT: u64 = GUARD_BYTES + STACK_BYTES + SIGNAL_STACK_BYTES;

/// A thread's block: where its globals are, then its desk, which another thread
/// may write while this one waits: which worker it is, zero for the first
/// thread, what it was started with, and a word for the library. Its `stack_t`
/// is last.
const BLOCK_BYTES: usize = 64;
const GLOBALS: u8 = 0;
const WORKER: u8 = 8;
const PARCEL: u8 = 16;
const SIGNAL_STACK: u8 = 32;

pub(super) struct Threads {
    /// The first thread's block, after the globals it says where they are.
    block: DataId,
    /// How many bytes of the globals each thread has its own of.
    own: usize,
    pub(super) template: DataId,
}

/// The bytes of the program's globals, which end on a word, and how many come
/// before the zeros at their end.
fn own_globals(program: &Program) -> (usize, usize) {
    let globals = program.globals();
    let written = globals.iter().rposition(|&byte| byte != 0);
    (
        globals.len().next_multiple_of(16),
        written.map_or(0, |at| at + 1),
    )
}

impl Threads {
    pub(super) fn in_program(program: &mut Program) -> Self {
        let (own, written) = own_globals(program);
        let template = program.globals()[..written].to_vec();
        let template = program.intern(&template);
        let padding = own - program.globals().len();
        if padding != 0 {
            program.global(&vec![0; padding]);
        }
        let block = program.global(&[0; BLOCK_BYTES]);
        Self {
            block,
            own,
            template,
        }
    }

    pub(super) fn offset(&self, program: &Program, data: DataId) -> Option<i32> {
        let span = program.datum(data);
        let start = usize::try_from(span.start).ok()?;
        (span.origin == Origin::Globals && start < self.own)
            .then(|| i32::try_from(start).expect("globals within 2 GiB"))
    }

    /// The first thread uses the globals where the image has them.
    pub(super) fn start_first(&self, out: &mut Emitter) {
        let own = i32::try_from(self.own).expect("globals within 2 GiB");
        out.load_data_address(Reg::Rsi, self.block);
        out.asm.add3(Reg::Rax, Reg::Rsi, None, -own);
        out.asm.store(MemoryWidth::Word, Reg::Rax, Reg::Rsi, 0);
        out.materialize(Reg::Rdi, ARCH_SET_FS);
        out.materialize(Reg::Rax, SYS_ARCH_PRCTL);
        out.asm.syscall();
        out.forget_all();
    }
}

/// Starts a thread at the program's entry, as the worker of the first operand
/// with the second as its parcel. Returns its number or `-errno`.
pub(super) fn start_thread(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (own, _) = own_globals(builder.program());
    let own = u64::try_from(own).expect("globals fit");
    let bytes = GLOBALS_AT + own + u64::try_from(BLOCK_BYTES).expect("a small block");
    let anywhere = builder.word(0);
    let size = builder.word(bytes);
    let protection = builder.word(PROT_READ_WRITE);
    let flags = builder.word(MAP_STACK);
    let no_file = builder.word(u64::MAX);
    let offset = builder.word(0);
    let base = builder.system_call(
        SYS_MMAP,
        &[anywhere, size, protection, flags, no_file, offset],
    );
    let failed = builder.shift_down(base, 63);
    let (failed, mapped) = builder.branch(failed);

    builder.enter(mapped);
    let (block, stack) = lay_out(builder, base, args);
    let flags = builder.word(CLONE_FLAGS);
    let none = builder.word(0);
    let started = builder.clone_thread(&[flags, stack, none, none, block]);
    let refused = builder.shift_down(started, 63);
    let (refused, running) = builder.branch(refused);

    builder.enter(refused);
    let size = builder.word(bytes);
    builder.system_call(SYS_MUNMAP, &[base, size]);
    let refused = builder.block();
    builder.join(&[(failed, base), (refused, started), (running, started)])
}

/// Fills the mapping at `base` for a thread that `args` start, and returns its
/// block and where its stack ends.
fn lay_out(builder: &mut Builder, base: VReg, args: &[VReg]) -> (VReg, VReg) {
    let (worker, parcel) = (args[0], args[1]);
    let (own, written) = own_globals(builder.program());
    let own = u64::try_from(own).expect("globals fit");
    let page = builder.word(GUARD_BYTES);
    let nothing = builder.word(0);
    builder.system_call(SYS_MPROTECT, &[base, page, nothing]);
    let globals_at = builder.word(GLOBALS_AT);
    let globals = builder.add(base, globals_at);
    if written != 0 {
        let template = builder.kept(TEMPLATE);
        let written = builder.word(u64::try_from(written).expect("globals fit"));
        builder.copy(template, globals, written);
    }
    let own = builder.word(own);
    let block = builder.add(globals, own);
    builder.store(Width::Word, block, GLOBALS.into(), globals);
    builder.store(Width::Word, block, WORKER.into(), worker);
    builder.store(Width::Word, block, PARCEL.into(), parcel);
    let stack_ends = builder.word(GUARD_BYTES + STACK_BYTES);
    let stack = builder.add(base, stack_ends);
    builder.store(Width::Word, block, SIGNAL_STACK.into(), stack);
    let signal_bytes = builder.word(SIGNAL_STACK_BYTES);
    builder.store(
        Width::Word,
        block,
        i32::from(SIGNAL_STACK) + 16,
        signal_bytes,
    );
    (block, stack)
}

/// Which worker this thread is, or zero for the program's first thread.
pub(super) fn worker(builder: &mut Builder, _: &[VReg]) -> VReg {
    builder.thread_word(WORKER)
}

/// What this thread was started with.
pub(super) fn parcel(builder: &mut Builder, _: &[VReg]) -> VReg {
    builder.thread_word(PARCEL)
}

/// Where the thread's desk is.
pub(super) fn desk(builder: &mut Builder, _: &[VReg]) -> VReg {
    let globals = builder.thread_word(GLOBALS);
    let (own, _) = own_globals(builder.program());
    let desk = own + usize::from(WORKER);
    let desk = builder.word(u64::try_from(desk).expect("globals fit"));
    builder.add(globals, desk)
}

pub(super) fn idle(builder: &mut Builder, _: &[VReg]) -> VReg {
    builder.kept(IDLE)
}

/// Has the thread start again at the program's entry, as the worker its desk
/// says, with the heap it has.
pub(super) fn restart(builder: &mut Builder, _: &[VReg]) -> VReg {
    let globals = builder.thread_word(GLOBALS);
    let below = builder.word(SIGNAL_STACK_BYTES);
    let stack = builder.subtract(globals, below);
    builder.restart_thread(stack);
    stack
}

/// Unmaps the thread's heap, its globals and its stack, and ends it alone.
pub(super) fn end(builder: &mut Builder, _: &[VReg]) -> VReg {
    let heap = builder.program().thread_heap();
    if let Some(newest) = heap.arenas {
        let newest = builder.data(newest);
        let arena = builder.load(Width::Word, newest, 0);
        let (round, state) = builder.repeat(&[arena]);
        let (more, done) = builder.branch(state[0]);
        builder.enter(more);
        let before = builder.load(Width::Word, state[0], 0);
        // Linux unmaps the whole of the last page.
        let bytes = builder.load(Width::Word, state[0], 8);
        builder.system_call(SYS_MUNMAP, &[state[0], bytes]);
        builder.jump(round, &[before]);
        builder.enter(done);
    }
    if let Some(slots) = heap.kept_pages {
        for slot in 0..heap.kept_runs {
            let slots = builder.data(slots);
            let at = i32::try_from(16 * slot).expect("a few slots");
            let base = builder.load(Width::Word, slots, at);
            let bytes = builder.load(Width::Word, slots, at + 8);
            // An empty slot asks for no bytes, which Linux refuses.
            builder.system_call(SYS_MUNMAP, &[base, bytes]);
        }
    }
    let (own, _) = own_globals(builder.program());
    let bytes = GLOBALS_AT + u64::try_from(own + BLOCK_BYTES).expect("globals fit");
    let globals = builder.thread_word(GLOBALS);
    let before = builder.word(GLOBALS_AT);
    let base = builder.subtract(globals, before);
    let bytes = builder.word(bytes);
    builder.end_thread(base, bytes);
    base
}

pub(super) fn load(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.load_shared(args[0])
}

pub(super) fn store(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.store(Width::Word, args[0], 0, args[1]);
    args[0]
}

pub(super) fn exchange(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.exchange(args[0], args[1])
}

/// Gives up one end of the channel at the address, and returns whether the other
/// was given up before.
pub(super) fn release(builder: &mut Builder, args: &[VReg]) -> VReg {
    let one = builder.word(1);
    builder.exchange(args[0], one)
}

/// Copies the bytes to the address.
pub(super) fn copy_out(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.copy(args[1], args[0], args[2]);
    args[0]
}

/// Fills the room with the bytes at the address, and returns how many.
pub(super) fn copy_in(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.copy(args[0], args[1], args[2]);
    args[2]
}

pub(super) const fn size_in_bytes(_: &mut Builder, args: &[VReg]) -> VReg {
    args[1]
}

/// How many numbers of `1 << BYTES` bytes the bytes are.
pub(super) fn count_numbers<const BYTES: u8>(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.shift_down(args[1], BYTES)
}

/// Fills the room with what is passed, and returns how many elements it has.
pub(super) fn copy_numbers(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.copy(args[0], args[2], args[1]);
    args[3]
}

/// The new thread has nothing of the old one's but `r8`, its block, which
/// `fs` points at too. `rbp` is zero, which ends a chain of frames.
pub(crate) fn clone_thread(out: &mut Emitter, entry: crate::machine::Label) {
    let old = out.asm.label();
    out.materialize(Reg::Rax, SYS_CLONE);
    out.asm.syscall();
    out.forget_all();
    out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    out.asm.jump_if(Condition::NotEqual, old);
    out.asm
        .add3(Reg::Rdi, Reg::R8, None, i32::from(SIGNAL_STACK));
    out.materialize(Reg::Rsi, 0);
    out.materialize(Reg::Rax, SYS_SIGALTSTACK);
    out.asm.syscall();
    out.materialize(Reg::Rbp, 0);
    out.asm.jump(entry);
    out.asm.bind(old);
    out.forget_all();
}

/// The stack starts at `rdi` again.
pub(crate) fn restart_thread(out: &mut Emitter, entry: crate::machine::Label) {
    out.asm.mov_reg(Reg::Rsp, Reg::Rdi, RegisterWidth::Word);
    out.materialize(Reg::Rbp, 0);
    out.asm.jump(entry);
    out.forget_all();
}

/// Neither call may touch the stack, which the first unmaps.
pub(crate) fn end_thread(out: &mut Emitter) {
    out.asm.mov_imm32(Reg::Rax, SYS_MUNMAP.into());
    out.asm.syscall();
    out.asm.xor_self(Reg::Rdi);
    out.asm.mov_imm32(Reg::Rax, SYS_EXIT);
    out.asm.syscall();
    out.forget_all();
}
