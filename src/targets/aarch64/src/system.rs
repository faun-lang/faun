//! The system routines for macOS, such as `write!`.
//!
//! [`ROUTINES`] is the only list of them, and the compiler checks a program's
//! routines against it. Selection builds a routine where the program calls it,
//! from the same instructions as any other code. Only [`Extra::SystemCall`],
//! [`Extra::Errno`], [`Extra::Counter`], [`Extra::Arguments`],
//! [`Extra::ForeignCall`] and [`Extra::ForeignAddress`] are specific to
//! routines. Registers are then allocated for the routine as for the code
//! around it.
//!
//! The start of the program depends on which of these instructions were
//! selected. It ignores `SIGPIPE` if any of them writes, and saves the
//! arguments if any of them reads the arguments.

mod objc;

use crate::ARG_COUNT;
use crate::import::Import;
use crate::machine::Reg;
use crate::select::{Arm64, Counter, Extra, Foreign, Opcode};
use faun_machine::ir::{Offset, Width};
use faun_regalloc::registers::{BlockId, Terminator, VReg};
use faun_regalloc::selection::{Immediate, Selector};

pub(crate) const SYS_EXIT: u64 = 1;
pub(crate) const SYS_WRITE: u64 = 4;
pub(crate) const SYS_SIGACTION: u64 = 46;
/// The system call that `write_pieces!` makes.
pub(crate) const SYS_WRITEV: u64 = 121;

/// The registers that hold a system call's arguments. The compiler assumes that
/// a call overwrites all six, even if it has fewer arguments.
pub(crate) const KERNEL: [Reg; 6] = [
    Reg::x(0),
    Reg::x(1),
    Reg::x(2),
    Reg::x(3),
    Reg::x(4),
    Reg::x(5),
];

/// Returns the register for a system call's argument at the index `at`.
///
/// # Panics
/// Panics if `at` is above five. No routine passes more than six arguments.
pub(crate) const fn argument(at: usize) -> Reg {
    KERNEL[at]
}

/// Builds a routine at the place where the program calls it. Takes the operands
/// of the call and returns the register that holds the result.
pub(crate) type Body = fn(&mut Builder<'_, '_>, &[VReg]) -> VReg;

/// Every routine by name, with the function that builds it. The names are from
/// the target's Faun package, or are ones that the compiler itself calls.
pub(crate) const ROUTINES: &[(&str, Body)] = &[
    ("write!", write),
    ("read!", checked::<3>),
    ("close!", checked::<6>),
    ("read_at!", read_at),
    ("write_at!", write_at),
    ("open!", open),
    ("sync!", checked::<95>),
    ("rename_in!", rename_in),
    ("remove_in!", remove_in),
    ("size!", size),
    ("write_pieces!", checked::<SYS_WRITEV>),
    ("random!", random),
    ("clock!", clock),
    ("wait!", wait),
    ("exit!", exit),
    ("grow", grow),
    ("argument_count!", argument_count),
    ("argument_byte!", argument_byte),
    ("has_environment_entry!", has_environment_entry),
    ("environment_byte!", environment_byte),
    ("socket!", checked::<97>),
    ("accept_from!", checked::<30>),
    ("control!", checked::<92>),
    ("bind!", checked::<104>),
    ("option!", checked::<105>),
    ("listen!", checked::<106>),
    ("connect!", checked::<98>),
    ("shut!", checked::<134>),
    ("poll!", poll),
    ("wait_readable!", wait_for::<POLLIN>),
    ("wait_writable!", wait_for::<POLLOUT>),
    ("connection_error!", connection_error),
    ("address!", address::<SYS_GETSOCKNAME>),
    ("peer_address!", address::<SYS_GETPEERNAME>),
    ("send_to!", send_to),
    ("receive_from!", receive_from),
    ("poller!", checked::<362>),
    ("watch!", watch),
    ("events!", events),
    ("signal_action!", signal_action),
    ("is_tried!", is_tried),
    ("set_tried!", set_tried),
    ("class!", objc::class),
    ("selector!", objc::selector),
    ("send!", objc::send),
    ("send_rect!", objc::send_rect),
    ("send_bytes!", objc::send_bytes),
    ("measure!", objc::measure),
    ("copy_text!", objc::copy_text),
    ("pool!", objc::pool),
    ("drain!", objc::drain),
    ("release!", objc::release),
    ("bitmap!", objc::bitmap),
    ("draw!", objc::draw),
    ("waker!", objc::waker),
    ("arm!", objc::arm),
    ("invalidate!", objc::invalidate),
];

/// Passes the operands to the system call `NUMBER` in the same order. Returns
/// the call's result or `-errno`.
fn checked<const NUMBER: u64>(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.checked_call(NUMBER, args)
}

/// Appends a routine's instructions to a block of the program.
pub(crate) struct Builder<'s, 'a> {
    selector: &'s mut Selector<'a, Arm64>,
    block: BlockId,
}

impl<'s, 'a> Builder<'s, 'a> {
    pub(crate) const fn new(selector: &'s mut Selector<'a, Arm64>, block: BlockId) -> Self {
        Self { selector, block }
    }

    /// Returns the block that the routine ends in. Selection continues there.
    pub(crate) const fn block(&self) -> BlockId {
        self.block
    }

    fn emit(&mut self, opcode: Opcode, operands: &[VReg], immediate: Immediate) -> VReg {
        let result = self.selector.temporary(crate::WORD_BITS);
        self.selector
            .emit_vregs(self.block, opcode, Some(result), operands, immediate);
        result
    }

    /// Writes a constant to a new register. A caller usually asks for the same
    /// number again for its next use. Lowering can then write each one just
    /// before its reader, or make it an immediate.
    fn word(&mut self, value: u64) -> VReg {
        self.emit(Opcode::Constant, &[], Immediate::Integer(value))
    }

    pub(super) fn binary(&mut self, opcode: Opcode, left: VReg, right: VReg) -> VReg {
        self.emit(opcode, &[left, right], Immediate::Bits(crate::WORD_BITS))
    }

    fn add(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Add, left, right)
    }

    fn subtract(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Subtract, left, right)
    }

    /// The value, or `most` where it is more, which `subs` and `csel` find.
    fn at_most(&mut self, value: VReg, most: u64) -> VReg {
        if self.constant(value).is_some_and(|value| value <= most) {
            return value;
        }
        let most = self.word(most);
        let past = self.binary(Opcode::Monus, value, most);
        self.subtract(value, past)
    }

    fn multiply(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Multiply, left, right)
    }

    fn multiply_by(&mut self, left: VReg, right: u64) -> VReg {
        let right = self.word(right);
        self.multiply(left, right)
    }

    fn divide(&mut self, left: VReg, right: VReg) -> VReg {
        self.binary(Opcode::Divide, left, right)
    }

    fn shift_up(&mut self, value: VReg, by: u64) -> VReg {
        let by = self.word(by);
        self.binary(Opcode::ShiftUp, value, by)
    }

    fn shift_down(&mut self, value: VReg, by: u64) -> VReg {
        let by = self.word(by);
        self.binary(Opcode::ShiftDown, value, by)
    }

    /// Returns `then` if `condition` isn't zero, and `otherwise` if it is.
    fn select(&mut self, condition: VReg, then: VReg, otherwise: VReg) -> VReg {
        self.emit(
            Opcode::Select,
            &[condition, then, otherwise],
            Immediate::None,
        )
    }

    fn load(&mut self, width: Width, address: VReg, offset: i32) -> VReg {
        let bits = match width {
            Width::Bits32 => 32,
            _ => crate::WORD_BITS,
        };
        let result = self.selector.temporary(bits);
        let immediate = Immediate::Memory {
            width,
            offset: Offset::Bytes(offset),
            scale: 0,
        };
        self.selector.emit_vregs(
            self.block,
            Opcode::Load,
            Some(result),
            &[address],
            immediate,
        );
        result
    }

    /// Loads from `base` plus `index` shifted left by `scale`.
    fn load_indexed(&mut self, width: Width, base: VReg, index: VReg, scale: u8) -> VReg {
        let bits = match width {
            Width::Bits32 => 32,
            _ => crate::WORD_BITS,
        };
        let result = self.selector.temporary(bits);
        let immediate = Immediate::Memory {
            width,
            offset: Offset::Bytes(0),
            scale,
        };
        self.selector.emit_vregs(
            self.block,
            Opcode::Load,
            Some(result),
            &[base, index],
            immediate,
        );
        result
    }

    fn store(&mut self, address: VReg, offset: i32, value: VReg) {
        let immediate = Immediate::Memory {
            width: Width::Word,
            offset: Offset::Bytes(offset),
            scale: 0,
        };
        self.selector.emit_vregs(
            self.block,
            Opcode::Store,
            None,
            &[address, value],
            immediate,
        );
    }

    /// Returns the address of `bytes` bytes in the calling function's frame,
    /// for use while the routine runs.
    ///
    /// Every call returns the same bytes. A routine calls this again after a
    /// system call, because adding to the stack pointer is cheaper than keeping
    /// the address across the call.
    fn local(&mut self, bytes: u32) -> VReg {
        let offset = self.selector.routine_bytes(bytes);
        self.emit(Opcode::FrameAddress, &[], Immediate::Integer(offset.into()))
    }

    /// Makes the system call `number` and returns its result, which is in x0.
    /// If the call fails, that is the error number and the carry flag is set.
    fn call(&mut self, number: u64, args: &[VReg]) -> VReg {
        self.emit(
            Opcode::Target(Extra::SystemCall),
            args,
            Immediate::Integer(number),
        )
    }

    /// Makes the system call `number`. Returns its result or `-errno`.
    fn checked_call(&mut self, number: u64, args: &[VReg]) -> VReg {
        let answer = self.call(number, args);
        self.emit(Opcode::Target(Extra::Errno), &[answer], Immediate::None)
    }

    /// Returns the number in `value`, if a constant instruction defines it.
    fn constant(&self, value: VReg) -> Option<u64> {
        let &(_, Some(inst)) = self.selector.machine.definitions.get(&value)? else {
            return None;
        };
        match self.selector.draft.instructions[inst] {
            faun_regalloc::selection::Inst {
                opcode: Opcode::Constant,
                immediate: Immediate::Integer(number),
                ..
            } => Some(number),
            _ => None,
        }
    }

    /// Calls `import` under the C convention. The `integers` are passed in
    /// registers from x0 and the bit patterns of the `floats` in registers from
    /// d0. Returns the result in x0.
    ///
    /// # Panics
    /// If there are more than eight of either.
    fn foreign(&mut self, import: Import, integers: &[VReg], floats: &[VReg]) -> VReg {
        self.foreign_storing(import, integers, floats, None)
    }

    /// Calls `import` as [`Self::foreign`] does. If `results` is a count and an
    /// address, also stores that many floats from d0 onwards at the address.
    fn foreign_storing(
        &mut self,
        import: Import,
        integers: &[VReg],
        floats: &[VReg],
        results: Option<(u8, VReg)>,
    ) -> VReg {
        // C passes the rest on the stack, which no routine needs yet.
        assert!(integers.len() <= ARG_COUNT && floats.len() <= ARG_COUNT);
        let count = |values: &[VReg]| u8::try_from(values.len()).expect("at most eight");
        let foreign = Foreign {
            import,
            integers: count(integers),
            floats: count(floats),
            float_results: results.map_or(0, |(count, _)| count),
        };
        let mut operands = [integers, floats].concat();
        operands.extend(results.map(|(_, at)| at));
        self.emit(
            Opcode::Target(Extra::ForeignCall(foreign)),
            &operands,
            Immediate::None,
        )
    }

    /// Returns the address of `import`, to pass to a library as a callback.
    fn foreign_address(&mut self, import: Import) -> VReg {
        self.emit(
            Opcode::Target(Extra::ForeignAddress(import)),
            &[],
            Immediate::None,
        )
    }

    fn counter(&mut self, counter: Counter) -> VReg {
        self.emit(
            Opcode::Target(Extra::Counter(counter)),
            &[],
            Immediate::None,
        )
    }

    /// Returns the address of the words that the program saved as it started:
    /// the argument count, the address of the arguments and the address of the
    /// environment.
    fn arguments(&mut self) -> VReg {
        self.emit(Opcode::Target(Extra::Arguments), &[], Immediate::None)
    }

    /// Ends the current block with a branch. Returns the block for when
    /// `condition` isn't zero, then the block for when it is.
    fn branch(&mut self, condition: VReg) -> (BlockId, BlockId) {
        let then_target = self.selector.split(self.block, &[]);
        let else_target = self.selector.split(self.block, &[]);
        self.selector.terminate(
            self.block,
            Terminator::Branch {
                condition,
                allowed: crate::select::GPRS,
                then_target,
                then_args: barb::index::Range::EMPTY,
                else_target,
                else_args: barb::index::Range::EMPTY,
            },
        );
        (then_target, else_target)
    }

    /// Continues building in `block`.
    const fn enter(&mut self, block: BlockId) {
        self.block = block;
    }

    /// Ends each of the `arms` with a jump to one new block, and continues
    /// building there. Returns a register that holds the value of whichever arm
    /// ran.
    fn join(&mut self, arms: &[(BlockId, VReg)]) -> VReg {
        let value = self.selector.temporary(crate::WORD_BITS);
        let join = self.selector.split(self.block, &[value]);
        for &(arm, computed) in arms {
            let args =
                faun_regalloc::selection::append(&mut self.selector.draft.operands, &[computed]);
            self.selector
                .terminate(arm, Terminator::Jump { target: join, args });
        }
        self.block = join;
        value
    }
}

const SYS_MMAP: u64 = 197;
const PROT_READ_WRITE: u64 = 3;
const MAP_PRIVATE_ANONYMOUS: u64 = 0x1002;

fn exit(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.call(SYS_EXIT, &[args[0]])
}

/// Maps new memory at any address. Returns its address or `-errno`.
fn grow(builder: &mut Builder, args: &[VReg]) -> VReg {
    let anywhere = builder.word(0);
    let protection = builder.word(PROT_READ_WRITE);
    let flags = builder.word(MAP_PRIVATE_ANONYMOUS);
    let no_file = builder.word(u64::MAX);
    let offset = builder.word(0);
    builder.checked_call(
        SYS_MMAP,
        &[anywhere, args[0], protection, flags, no_file, offset],
    )
}

fn argument_count(builder: &mut Builder, _: &[VReg]) -> VReg {
    let kept = builder.arguments();
    builder.load(Width::Word, kept, 0)
}

/// Returns one byte of an argument, given the argument's index and the byte's.
/// The argument vector follows the count in what the program saved.
fn argument_byte(builder: &mut Builder, args: &[VReg]) -> VReg {
    let kept = builder.arguments();
    let array = builder.load(Width::Word, kept, 8);
    let argument = builder.load_indexed(Width::Word, array, args[0], 3);
    builder.load_indexed(Width::Byte, argument, args[1], 0)
}

/// Whether the environment has an entry at the operand's place, as its
/// address, or the zero after the last entry's.
fn has_environment_entry(builder: &mut Builder, args: &[VReg]) -> VReg {
    let kept = builder.arguments();
    let entries = builder.load(Width::Word, kept, 16);
    builder.load_indexed(Width::Word, entries, args[0], 3)
}

/// The byte at the second operand's place in the environment's entry at the
/// first's.
fn environment_byte(builder: &mut Builder, args: &[VReg]) -> VReg {
    let entry = has_environment_entry(builder, args);
    builder.load_indexed(Width::Byte, entry, args[1], 0)
}

/// Where, after the words of the arguments, the word is that says whether a test answers in
/// the system's place.
const TRIED_AT: i32 = 24;

fn is_tried(builder: &mut Builder, _: &[VReg]) -> VReg {
    let kept = builder.arguments();
    builder.load(Width::Word, kept, TRIED_AT)
}

fn set_tried(builder: &mut Builder, args: &[VReg]) -> VReg {
    let kept = builder.arguments();
    builder.store(kept, TRIED_AT, args[0]);
    args[0]
}

const SYS_SELECT: u64 = 93;
const SYS_GETTIMEOFDAY: u64 = 116;
const SYS_GETENTROPY: u64 = 500;
const NANOS_PER_SECOND: u64 = 1_000_000_000;
/// `getentropy` fills at most this many bytes in one call.
const ENTROPY_MAX_BYTES: u64 = 256;

/// Fills at most 256 bytes and returns how many, or `-errno`. `getentropy`
/// returns zero after it fills all the bytes that it was asked for.
fn random(builder: &mut Builder, args: &[VReg]) -> VReg {
    let bytes = builder.at_most(args[1], ENTROPY_MAX_BYTES);
    let answer = builder.checked_call(SYS_GETENTROPY, &[args[0], bytes]);
    builder.select(answer, answer, bytes)
}

/// Returns the time in nanoseconds. Clock 0 is the wall clock, counted from the
/// Unix epoch. Any other number is the monotonic clock.
fn clock(builder: &mut Builder, args: &[VReg]) -> VReg {
    // The host passes a constant here, so most calls need only one clock.
    match builder.constant(args[0]) {
        Some(0) => return wall_clock(builder),
        Some(_) => return monotonic_clock(builder),
        None => {}
    }
    let (monotonic, wall) = builder.branch(args[0]);
    builder.enter(monotonic);
    let ticks = monotonic_clock(builder);
    let monotonic = builder.block();
    builder.enter(wall);
    let since_epoch = wall_clock(builder);
    let wall = builder.block();
    builder.join(&[(monotonic, ticks), (wall, since_epoch)])
}

/// Divides the system counter by its frequency, to get nanoseconds.
///
/// Programs on macOS may read the counter without a system call. The whole
/// seconds and the remainder are converted separately so that no product
/// overflows.
fn monotonic_clock(builder: &mut Builder) -> VReg {
    let ticks = builder.counter(Counter::Ticks);
    let frequency = builder.counter(Counter::Frequency);
    let seconds = builder.divide(ticks, frequency);
    let whole = builder.multiply(seconds, frequency);
    let rest = builder.subtract(ticks, whole);
    // Both products use the same register for this large constant.
    let billion = builder.word(NANOS_PER_SECOND);
    let rest = builder.multiply(rest, billion);
    let rest = builder.divide(rest, frequency);
    let seconds = builder.multiply(seconds, billion);
    builder.add(seconds, rest)
}

/// Returns the time from `gettimeofday`, in nanoseconds. It only gives
/// microseconds, but Darwin's realtime clock isn't any more precise.
fn wall_clock(builder: &mut Builder) -> VReg {
    let time = builder.local(16);
    let no_zone = builder.word(0);
    let unused = builder.word(0);
    builder.call(SYS_GETTIMEOFDAY, &[time, no_zone, unused]);
    let time = builder.local(16);
    let seconds = builder.load(Width::Word, time, 0);
    let micros = builder.load(Width::Bits32, time, 8);
    let seconds = builder.multiply_by(seconds, NANOS_PER_SECOND);
    let micros = builder.multiply_by(micros, 1000);
    builder.add(seconds, micros)
}

/// Sleeps for at most a number of seconds and microseconds. This is `select`
/// without any descriptors. Returns zero or `-errno`.
fn wait(builder: &mut Builder, args: &[VReg]) -> VReg {
    let time = builder.local(16);
    builder.store(time, 0, args[0]);
    builder.store(time, 8, args[1]);
    let none = [
        builder.word(0),
        builder.word(0),
        builder.word(0),
        builder.word(0),
    ];
    let time = builder.local(16);
    builder.checked_call(SYS_SELECT, &[none[0], none[1], none[2], none[3], time])
}

const SYS_KEVENT: u64 = 363;
/// A `struct kevent` is 32 bytes.
const KEVENT_SHIFT: u64 = 5;

/// Applies a list of changes to the poller. Returns zero or `-errno`.
///
/// The call is `kevent(kq, changes, changes / 32, NULL, 0, NULL)`. On Linux,
/// the routine's operation and descriptor are arguments of the system call.
/// Here they are ignored, because each change contains its own.
fn watch(builder: &mut Builder, args: &[VReg]) -> VReg {
    let changes = builder.shift_down(args[4], KEVENT_SHIFT);
    let none = [builder.word(0), builder.word(0), builder.word(0)];
    builder.checked_call(
        SYS_KEVENT,
        &[args[0], args[3], changes, none[0], none[1], none[2]],
    )
}

/// Waits on the poller for at most a number of nanoseconds, and writes the
/// events to the buffer. Returns the size of the events in bytes, or `-errno`.
fn events(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (poller, timeout, buffer, bytes) = (args[0], args[1], args[2], args[3]);
    let billion = builder.word(NANOS_PER_SECOND);
    let seconds = builder.divide(timeout, billion);
    let whole = builder.multiply(seconds, billion);
    let nanos = builder.subtract(timeout, whole);
    let time = builder.local(16);
    builder.store(time, 0, seconds);
    builder.store(time, 8, nanos);
    // kevent(kq, NULL, 0, buffer, bytes / 32, &timeout)
    let room = builder.shift_down(bytes, KEVENT_SHIFT);
    let none = [builder.word(0), builder.word(0)];
    let time = builder.local(16);
    let answer = builder.checked_call(SYS_KEVENT, &[poller, none[0], none[1], buffer, room, time]);
    // The answer is negative only if the call failed.
    let failed = builder.shift_down(answer, 63);
    let filled = builder.shift_up(answer, KEVENT_SHIFT);
    builder.select(failed, answer, filled)
}

/// Sets the action of a signal from a `sigaction` structure.
///
/// The routine's third operand is the length of the structure. Darwin's call
/// has a pointer there instead, for the old action. Passing zero skips that.
fn signal_action(builder: &mut Builder, args: &[VReg]) -> VReg {
    let no_old = builder.word(0);
    builder.checked_call(SYS_SIGACTION, &[args[0], args[1], no_old])
}

const SYS_RECVFROM: u64 = 29;
const SYS_GETPEERNAME: u64 = 31;
const SYS_GETSOCKNAME: u64 = 32;
const SYS_GETSOCKOPT: u64 = 118;
const SYS_SENDTO: u64 = 133;
const SYS_POLL: u64 = 230;
const SOL_SOCKET: u64 = 0xffff;
const SO_ERROR: u64 = 0x1007;
/// The size of the longest address, a `struct sockaddr_in6`.
const ADDRESS_BYTES: u64 = 28;

/// Waits until the descriptor is ready, for at most a number of milliseconds.
///
/// The second operand is the set of events to wait for. A `struct pollfd` is a
/// 32-bit descriptor followed by the events in 16 bits.
fn poll(builder: &mut Builder, args: &[VReg]) -> VReg {
    let ways = builder.shift_up(args[1], 32);
    let word = builder.add(args[0], ways);
    let polled = builder.local(8);
    builder.store(polled, 0, word);
    let polled = builder.local(8);
    let one = builder.word(1);
    builder.checked_call(SYS_POLL, &[polled, one, args[2]])
}

const POLLIN: u64 = 1;
const POLLOUT: u64 = 4;

/// Waits until the descriptor may be ready in one way, however long that takes.
fn wait_for<const WAY: u64>(builder: &mut Builder, args: &[VReg]) -> VReg {
    let way = builder.word(WAY);
    let forever = builder.word(u64::MAX);
    poll(builder, &[args[0], way, forever])
}

/// Returns the error number of a failed connection, or zero. Reading it clears
/// it.
fn connection_error(builder: &mut Builder, args: &[VReg]) -> VReg {
    let length_at: i32 = 8;
    let room = builder.local(16);
    let none = builder.word(0);
    builder.store(room, 0, none);
    let four = builder.word(4);
    builder.store(room, length_at, four);
    let room = builder.local(16);
    let past = builder.word(length_at.cast_unsigned().into());
    let length = builder.add(room, past);
    let level = builder.word(SOL_SOCKET);
    let name = builder.word(SO_ERROR);
    let answer = builder.checked_call(SYS_GETSOCKOPT, &[args[0], level, name, room, length]);
    let room = builder.local(16);
    let error = builder.load(Width::Word, room, 0);
    builder.select(answer, answer, error)
}

/// Writes a socket's own address or its peer's to the buffer, depending on the
/// system call `NUMBER`. Returns the buffer's size or `-errno`.
fn address<const NUMBER: u64>(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (socket, room, size) = (args[0], args[1], args[2]);
    let length = builder.local(8);
    builder.store(length, 0, size);
    let length = builder.local(8);
    let answer = builder.checked_call(NUMBER, &[socket, room, length]);
    builder.select(answer, answer, size)
}

/// Sends bytes to an address. Both are passed as a pointer and a length.
fn send_to(builder: &mut Builder, args: &[VReg]) -> VReg {
    let flags = builder.word(0);
    builder.checked_call(
        SYS_SENDTO,
        &[args[0], args[1], args[2], flags, args[3], args[4]],
    )
}

/// Receives a message. The buffer gets the sender's address, padded to
/// `ADDRESS_BYTES`, and then the message. Returns the size of both or `-errno`.
fn receive_from(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (socket, room, size) = (args[0], args[1], args[2]);
    let address_bytes = builder.word(ADDRESS_BYTES);
    let bytes = builder.add(room, address_bytes);
    let count = builder.subtract(size, address_bytes);
    let length = builder.local(8);
    builder.store(length, 0, address_bytes);
    let length = builder.local(8);
    let flags = builder.word(0);
    let answer = builder.checked_call(SYS_RECVFROM, &[socket, bytes, count, flags, room, length]);
    let filled = builder.add(answer, address_bytes);
    let failed = builder.shift_down(answer, 63);
    builder.select(failed, answer, filled)
}

const SYS_OPENAT: u64 = 463;
const SYS_FSTAT64: u64 = 339;
/// The size of Darwin's `struct stat64`, and the offset of the file's size in
/// it.
const STAT64_BYTES: u32 = 144;
const STAT64_SIZE: i32 = 96;
/// Darwin uses this descriptor for the current working directory.
const AT_FDCWD: u64 = (-2i64).cast_unsigned();

/// Opens a path. A relative path starts from the working directory.
///
/// The flags and the mode are the third and fourth operands. The second is the
/// path's length, which isn't used because `openat` reads the path up to its
/// zero byte.
fn open(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (path, flags, mode) = (args[0], args[2], args[3]);
    let directory = builder.word(AT_FDCWD);
    builder.checked_call(SYS_OPENAT, &[directory, path, flags, mode])
}

const SYS_RENAMEAT: u64 = 465;
const SYS_UNLINKAT: u64 = 472;

/// The lengths of the names aren't passed on, because Darwin reads each name up
/// to its zero byte.
fn rename_in(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.checked_call(SYS_RENAMEAT, &[args[0], args[1], args[3], args[4]])
}

/// Without flags, `unlinkat` doesn't remove directories.
fn remove_in(builder: &mut Builder, args: &[VReg]) -> VReg {
    let flags = builder.word(0);
    builder.checked_call(SYS_UNLINKAT, &[args[0], args[1], flags])
}

/// The most bytes Darwin writes at once. It rejects a call asking for more,
/// where Linux writes a part.
const MOST_BYTES: u64 = 0x7FFF_FFFF;

fn write(builder: &mut Builder, args: &[VReg]) -> VReg {
    let bytes = builder.at_most(args[2], MOST_BYTES);
    builder.checked_call(SYS_WRITE, &[args[0], args[1], bytes])
}

const SYS_PWRITE: u64 = 154;

fn write_at(builder: &mut Builder, args: &[VReg]) -> VReg {
    let bytes = builder.at_most(args[2], MOST_BYTES);
    builder.checked_call(SYS_PWRITE, &[args[0], args[1], bytes, args[3]])
}

const SYS_PREAD: u64 = 153;

/// Reads from a file at the offset in the second operand.
fn read_at(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (file, place, room, size) = (args[0], args[1], args[2], args[3]);
    builder.checked_call(SYS_PREAD, &[file, room, size, place])
}

/// Returns the size of a file or `-errno`. `fstat64` writes the whole
/// `struct stat64` to the frame.
fn size(builder: &mut Builder, args: &[VReg]) -> VReg {
    let stat = builder.local(STAT64_BYTES);
    let answer = builder.checked_call(SYS_FSTAT64, &[args[0], stat]);
    let stat = builder.local(STAT64_BYTES);
    let size = builder.load(Width::Word, stat, STAT64_SIZE);
    builder.select(answer, answer, size)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn routines_match_declarations() {
        let names = ROUTINES.iter().map(|&(name, _)| name);
        faun_driver::test_support::check_routines(&crate::Aarch64Macos, names);
    }
}
