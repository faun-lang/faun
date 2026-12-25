//! Starting another program.
//!
//! Linux starts one in two steps, a copy of this process and then `execve`
//! in the copy, and what the program is started with is set up between them.
//! The copy shares this process's memory and stack, and the kernel holds
//! this process until the copy has started the program or ended, so nothing
//! of this process is copied however large it is.
//!
//! What runs in the copy must overwrite nothing this process goes on with,
//! which code from selection could, as its registers are allocated for one
//! process. So the routine writes out a list of system calls beforehand, and
//! [`make_child_calls`], which touches no memory but the list and the
//! error, makes them.

use crate::emitter::Emitter;
use crate::linux::system::SYS_EXIT;
use crate::machine::{Alu, Condition, MemoryWidth, Reg, RegisterWidth};
use crate::system::Builder;
use faun_machine::ir::Width;
use faun_regalloc::registers::VReg;

const SYS_CLOSE: u16 = 3;
const SYS_RT_SIGACTION: u64 = 13;
const SYS_RT_SIGPROCMASK: u64 = 14;
const SYS_DUP2: u64 = 33;
pub(crate) const SYS_CLONE: u64 = 56;
const SYS_EXECVE: u64 = 59;
const SYS_WAIT4: u16 = 61;
const SYS_CHDIR: u64 = 80;
const SYS_CLOSE_RANGE: u64 = 436;

/// `CLONE_VM | CLONE_VFORK | CLONE_PIDFD | SIGCHLD`.
const CLONE_FLAGS: u64 = 0x100 | 0x4000 | 0x1000 | SIGCHLD;
const SIGCHLD: u64 = 0x11;
const SIGPIPE: u64 = 13;
const SIG_SETMASK: u64 = 2;
const SIGSET_BYTES: u64 = 8;

/// A call in the list: its number, or [`UNMADE`], four arguments, and where its
/// error goes, or zero where the child goes on without it.
const CALL_WORDS: u32 = 6;
const CALLS: u32 = 8;
const UNMADE: u64 = u64::MAX;
const CALLS_BYTES: u32 = CALLS * CALL_WORDS * 8;
/// After the calls, the error, the handle of the new process, and a
/// `struct sigaction` of zeros, whose first word is also an empty signal set.
const ERROR_AT: u32 = CALLS_BYTES;
const HANDLE_AT: u32 = ERROR_AT + 8;
const ZEROS_AT: u32 = HANDLE_AT + 8;
const ROOM_BYTES: u32 = ZEROS_AT + 32;

/// Starts the program that `text` and `words` describe, and returns a pidfd
/// of it or `-errno`, where the error may be of any step up to the program's
/// first instruction.
///
/// `text` holds the strings, each ended by a zero, and `words` the place of
/// each in it: the program's path, the directory to start in, its arguments
/// and its environment, where a place past any text is none, and ends the
/// arguments and the environment. The room, as long as `words`, is for their
/// addresses. The last three descriptors become the program's standard
/// streams, each its own number or above them all.
pub(super) fn start_program(builder: &mut Builder, args: &[VReg]) -> VReg {
    let &[
        text,
        _,
        words,
        words_bytes,
        arguments,
        input,
        output,
        errors,
        room,
        _,
    ] = args
    else {
        unreachable!("a program is started from its description");
    };
    write_addresses(builder, text, words, words_bytes, room);

    let calls = builder.local(ROOM_BYTES);
    let zero = builder.word(0);
    for at in (ERROR_AT..ROOM_BYTES).step_by(8) {
        builder.store(Width::Word, calls, at.cast_signed(), zero);
    }
    let mut list = ChildCalls { builder, count: 0 };
    list.reset_signals();
    list.place_streams([input, output, errors]);
    list.execute(room, arguments);
    assert_eq!(list.count, CALLS, "the list has room for its calls");

    start(builder)
}

/// Writes the address of each string at the place `words` says, or zero
/// where it says none.
fn write_addresses(builder: &mut Builder, text: VReg, words: VReg, bytes: VReg, room: VReg) {
    let first = builder.word(0);
    let (again, at) = builder.repeat(&[first]);
    let at = at[0];
    let from = builder.add(words, at);
    let place = builder.load(Width::Word, from, 0);
    let address = builder.add(text, place);
    let none = builder.word(u64::MAX);
    let none = builder.equal(place, none);
    let zero = builder.word(0);
    let address = builder.select(none, zero, address);
    let to = builder.add(room, at);
    builder.store(Width::Word, to, 0, address);
    let eight = builder.word(8);
    let next = builder.add(at, eight);
    let more = builder.below(next, bytes);
    let (more, done) = builder.branch(more);
    builder.enter(more);
    builder.jump(again, &[next]);
    builder.enter(done);
}

/// Has a child make the listed calls. Where one failed the child has ended,
/// so it is waited for here, and its handle closed.
fn start(builder: &mut Builder) -> VReg {
    let flags = builder.word(CLONE_FLAGS);
    let same_stack = builder.word(0);
    let handle = builder.local_at(ROOM_BYTES, HANDLE_AT);
    let unused = builder.word(0);
    let calls = builder.local(ROOM_BYTES);
    let process = builder.child(&[flags, same_stack, handle, unused, calls]);
    let room = builder.local(ROOM_BYTES);
    let error = builder.load(Width::Word, room, ERROR_AT.cast_signed());
    let handle = builder.load(Width::Bits32, room, HANDLE_AT.cast_signed());
    let unmade = builder.shift_down(process, 63);
    let answer = builder.select(unmade, process, handle);
    let (failed, started) = builder.branch(error);

    builder.enter(failed);
    let no_status = builder.word(0);
    let options = builder.word(0);
    let no_usage = builder.word(0);
    builder.system_call(SYS_WAIT4, &[process, no_status, options, no_usage]);
    builder.system_call(SYS_CLOSE, &[handle]);
    let failed = builder.block();
    builder.join(&[(failed, error), (started, answer)])
}

enum Argument {
    Fixed(u64),
    Is(VReg),
}
use Argument::{Fixed, Is};

/// Whether the child ends where the call fails.
#[derive(Clone, Copy)]
enum Failure {
    Needed,
    Skipped,
}
use Failure::{Needed, Skipped};

struct ChildCalls<'b, 's, 'a> {
    builder: &'b mut Builder<'s, 'a>,
    count: u32,
}

impl ChildCalls<'_, '_, '_> {
    /// The target ignores `SIGPIPE`, and a program may hold back `SIGINT`.
    /// Both would outlast `execve`.
    fn reset_signals(&mut self) {
        let action = self.builder.local_at(ROOM_BYTES, ZEROS_AT);
        self.add(
            SYS_RT_SIGACTION,
            &[Fixed(SIGPIPE), Is(action), Fixed(0), Fixed(SIGSET_BYTES)],
            Needed,
        );
        let none = self.builder.local_at(ROOM_BYTES, ZEROS_AT);
        self.add(
            SYS_RT_SIGPROCMASK,
            &[Fixed(SIG_SETMASK), Is(none), Fixed(0), Fixed(SIGSET_BYTES)],
            Needed,
        );
    }

    /// Makes the descriptors the standard streams. One that is already in
    /// place may also be closed, which `dup2` would report.
    fn place_streams(&mut self, descriptors: [VReg; 3]) {
        for (number, descriptor) in (0..).zip(descriptors) {
            let target = self.builder.word(number);
            let in_place = self.builder.equal(descriptor, target);
            self.add_unless(in_place, SYS_DUP2, &[Is(descriptor), Fixed(number)]);
        }
    }

    /// Enters the directory, closes everything but the streams and starts the
    /// program, whose strings' addresses are in `room`.
    fn execute(&mut self, room: VReg, arguments: VReg) {
        let directory = self.builder.load(Width::Word, room, 8);
        let none = self.builder.word(0);
        let stays = self.builder.equal(directory, none);
        self.add_unless(stays, SYS_CHDIR, &[Is(directory)]);
        // What this program opened closes itself. What this program was
        // started with may not. A kernel before 5.9 has no such call.
        self.add(
            SYS_CLOSE_RANGE,
            &[Fixed(3), Fixed(u32::MAX.into()), Fixed(0)],
            Skipped,
        );
        let path = self.builder.load(Width::Word, room, 0);
        let sixteen = self.builder.word(16);
        let argument_addresses = self.builder.add(room, sixteen);
        let one = self.builder.word(1);
        let with_end = self.builder.add(arguments, one);
        let past = self.builder.shift_up(with_end, 3);
        let environment = self.builder.add(argument_addresses, past);
        self.add(
            SYS_EXECVE,
            &[Is(path), Is(argument_addresses), Is(environment)],
            Needed,
        );
    }

    fn add(&mut self, number: u64, arguments: &[Argument], failure: Failure) {
        let number = self.builder.word(number);
        self.add_numbered(number, arguments, failure);
    }

    /// Adds the call, which is not made where `needless` is one.
    fn add_unless(&mut self, needless: VReg, number: u64, arguments: &[Argument]) {
        let number = self.builder.word(number);
        let unmade = self.builder.word(UNMADE);
        let number = self.builder.select(needless, unmade, number);
        self.add_numbered(number, arguments, Needed);
    }

    fn add_numbered(&mut self, number: VReg, arguments: &[Argument], failure: Failure) {
        let call = self
            .builder
            .local_at(ROOM_BYTES, self.count * CALL_WORDS * 8);
        self.builder.store(Width::Word, call, 0, number);
        for (offset, argument) in (1..).map(|at| at * 8).zip(arguments) {
            let value = match *argument {
                Fixed(value) => self.builder.word(value),
                Is(value) => value,
            };
            self.builder.store(Width::Word, call, offset, value);
        }
        let error = match failure {
            Needed => self.builder.local_at(ROOM_BYTES, ERROR_AT),
            Skipped => self.builder.word(0),
        };
        self.builder.store(Width::Word, call, 40, error);
        self.count += 1;
    }
}

/// What the child does, after the `clone` that returned zero in it: it makes
/// the calls `r8` lists until one that is needed fails, writes that one's
/// error and ends. The last starts the program, and so returns only where it
/// fails. Nothing is written to the stack, which is the parent's too.
pub(crate) fn make_child_calls(out: &mut Emitter) {
    let [parent, next] = [(); 2].map(|()| out.asm.label());
    out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    out.asm.jump_if(Condition::NotEqual, parent);
    out.asm.bind(next);
    for (offset, register) in
        (0..)
            .step_by(8)
            .zip([Reg::Rax, Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::R10, Reg::R9])
    {
        out.asm.load(MemoryWidth::Word, register, Reg::R8, offset);
    }
    out.asm.alu_immediate(Alu::Add, Reg::R8, 48, 64);
    out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    out.asm.jump_if(Condition::Sign, next);
    out.asm.syscall();
    out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    out.asm.jump_if(Condition::NotSign, next);
    out.asm.alu(Alu::Test, Reg::R9, Reg::R9, 64);
    out.asm.jump_if(Condition::Equal, next);
    out.asm.store(MemoryWidth::Word, Reg::Rax, Reg::R9, 0);
    out.asm.mov_reg(Reg::Rdi, Reg::Rax, RegisterWidth::Word);
    out.forget_all();
    out.materialize(Reg::Rax, SYS_EXIT);
    out.asm.syscall();
    out.asm.bind(parent);
    out.forget_all();
}
