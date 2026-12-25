//! The routines macOS performs for a program.
//!
//! [`ROUTINES`] is the only list of them: acceptance asks it for a routine by
//! name, and selection builds each call of one where the program makes it,
//! from the same instructions it selects for everything else, around the
//! few that only a routine needs: [`Extra::SystemCall`], [`Extra::Errno`],
//! [`Extra::Counter`] and [`Extra::Arguments`]. Registers are then allocated
//! for a routine as for any code, and nothing later knows it was one. The
//! start learns what the program needs from the instructions selected: it
//! ignores `SIGPIPE` where one writes, and keeps the arguments where one
//! reads them.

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
/// What `write_pieces!` calls.
pub(crate) const SYS_WRITEV: u64 = 121;

/// The registers a system call is passed words in, all of which it is taken
/// to overwrite, conservatively.
pub(crate) const KERNEL: [Reg; 6] = [
    Reg::x(0),
    Reg::x(1),
    Reg::x(2),
    Reg::x(3),
    Reg::x(4),
    Reg::x(5),
];

/// The register a system call reads its word at `at` in.
///
/// # Panics
/// Past the sixth word, which no routine passes.
pub(crate) const fn argument(at: usize) -> Reg {
    KERNEL[at]
}

/// What performs a system routine: it builds the routine where the program
/// calls it, from the call's operands, and returns what holds its result.
pub(crate) type Body = fn(&mut Builder<'_, '_>, &[VReg]) -> VReg;

/// Each routine's name, in the target's Faun package or as the compiler
/// calls it, and what builds it.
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

/// Passes the call's words to the system call `NUMBER`, where it reads
/// them, and returns what it returns, or `-errno`.
fn checked<const NUMBER: u64>(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.checked_call(NUMBER, args)
}

/// What a routine is built with: selection's own instructions, appended
/// where the program calls the routine.
pub(crate) struct Builder<'s, 'a> {
    selector: &'s mut Selector<'a, Arm64>,
    block: BlockId,
}

impl<'s, 'a> Builder<'s, 'a> {
    pub(crate) const fn new(selector: &'s mut Selector<'a, Arm64>, block: BlockId) -> Self {
        Self { selector, block }
    }

    /// The block the routine ends in, where selection goes on.
    pub(crate) const fn block(&self) -> BlockId {
        self.block
    }

    fn emit(&mut self, opcode: Opcode, operands: &[VReg], immediate: Immediate) -> VReg {
        let result = self.selector.temporary(crate::WORD_BITS);
        self.selector
            .emit_vregs(self.block, opcode, Some(result), operands, immediate);
        result
    }

    /// A word. Each read of a constant is its own, so that each may be
    /// written where it is read, or folded into its reader.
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

    /// `then` where `condition` is not zero, and `otherwise` where it is.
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

    /// The `width` at `base` plus `index` shifted up by `scale`.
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

    /// The address of `bytes` in the calling function's frame, which the
    /// routine may use while it runs. Each call gives the same bytes a new
    /// address, which is one addition to the stack pointer, rather than
    /// keep one across a system call.
    fn local(&mut self, bytes: u32) -> VReg {
        let offset = self.selector.routine_bytes(bytes);
        self.emit(Opcode::FrameAddress, &[], Immediate::Integer(offset.into()))
    }

    /// The system call `number` with `args`, in order, answering in x0, with
    /// the carry flag set where it fails.
    fn call(&mut self, number: u64, args: &[VReg]) -> VReg {
        self.emit(
            Opcode::Target(Extra::SystemCall),
            args,
            Immediate::Integer(number),
        )
    }

    /// The system call `number` with `args`, answering what it returns or
    /// `-errno`.
    fn checked_call(&mut self, number: u64, args: &[VReg]) -> VReg {
        let answer = self.call(number, args);
        self.emit(Opcode::Target(Extra::Errno), &[answer], Immediate::None)
    }

    /// The number `value` is where a constant defines it.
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

    /// Calls `import` under the C convention with `integers` in x0 up and
    /// the patterns of `floats` in d0 up, answering in x0.
    ///
    /// # Panics
    /// If there are more than eight of either.
    fn foreign(&mut self, import: Import, integers: &[VReg], floats: &[VReg]) -> VReg {
        self.foreign_storing(import, integers, floats, None)
    }

    /// Calls `import` as [`Self::foreign`] does, and where `results` is the
    /// count and an address, stores that many floats from d0 up there.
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

    /// The address of `import`, for a library to call.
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

    /// The address of the words where the start keeps the argument count,
    /// the arguments' addresses and the environment's.
    fn arguments(&mut self) -> VReg {
        self.emit(Opcode::Target(Extra::Arguments), &[], Immediate::None)
    }

    /// Ends the routine's block on whether `condition` is not zero, and
    /// returns the two blocks it goes on in, which the routine then builds.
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

    /// Goes on building in `block`.
    const fn enter(&mut self, block: BlockId) {
        self.block = block;
    }

    /// Ends each of `arms`, with the value each computed, in one block where
    /// the routine goes on with that value, and returns it.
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

// How a program ends, asks for memory and reads its arguments.

const SYS_MMAP: u64 = 197;
const PROT_READ_WRITE: u64 = 3;
const MAP_PRIVATE_ANONYMOUS: u64 = 0x1002;

/// Ends the program with the status it is passed.
fn exit(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.call(SYS_EXIT, &[args[0]])
}

/// Maps the bytes it is passed, anywhere, and returns their address or
/// `-errno`.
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

/// The byte at the second operand's place in the argument at the first's,
/// whose addresses are in the vector the start kept after the count.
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

// Clocks, waiting and random bytes.

const SYS_SELECT: u64 = 93;
const SYS_GETTIMEOFDAY: u64 = 116;
const SYS_GETENTROPY: u64 = 500;
const NANOS_PER_SECOND: u64 = 1_000_000_000;
/// `getentropy` fills at most this many bytes in one call.
const ENTROPY_MAX_BYTES: u64 = 256;

/// Fills at most 256 bytes and returns how many, or `-errno`, as
/// `getentropy` fills all it is asked for and returns zero.
fn random(builder: &mut Builder, args: &[VReg]) -> VReg {
    let bytes = builder.at_most(args[1], ENTROPY_MAX_BYTES);
    let answer = builder.checked_call(SYS_GETENTROPY, &[args[0], bytes]);
    builder.select(answer, answer, bytes)
}

/// The clock its operand names, in nanoseconds: 0 is the wall clock,
/// counted from the Unix epoch, and any other value the monotonic one.
fn clock(builder: &mut Builder, args: &[VReg]) -> VReg {
    // The host names its clock by a constant, so one is all most calls read.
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

/// The counter, which a program may read on macOS, over its frequency, in
/// nanoseconds. Whole seconds and the rest are computed apart so that
/// nothing overflows.
fn monotonic_clock(builder: &mut Builder) -> VReg {
    let ticks = builder.counter(Counter::Ticks);
    let frequency = builder.counter(Counter::Frequency);
    let seconds = builder.divide(ticks, frequency);
    let whole = builder.multiply(seconds, frequency);
    let rest = builder.subtract(ticks, whole);
    // Both products read one register holding a second's nanoseconds.
    let billion = builder.word(NANOS_PER_SECOND);
    let rest = builder.multiply(rest, billion);
    let rest = builder.divide(rest, frequency);
    let seconds = builder.multiply(seconds, billion);
    builder.add(seconds, rest)
}

/// `gettimeofday`, in nanoseconds: it gives microseconds, which is all the
/// precision Darwin's realtime clock has.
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

/// Waits the seconds and microseconds it is passed at most, as `select` on
/// no descriptors does, and returns zero or `-errno`.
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

// Pollers and signals.

const SYS_KEVENT: u64 = 363;
/// A `struct kevent` is 32 bytes.
const KEVENT_SHIFT: u64 = 5;

/// Applies the changes in the bytes it is passed to the poller, and returns
/// zero or `-errno`.
///
/// Linux's call reads an operation and a descriptor, which the changes
/// carry here: kevent(kq, changes, changes / 32, NULL, 0, NULL).
fn watch(builder: &mut Builder, args: &[VReg]) -> VReg {
    let changes = builder.shift_down(args[4], KEVENT_SHIFT);
    let none = [builder.word(0), builder.word(0), builder.word(0)];
    builder.checked_call(
        SYS_KEVENT,
        &[args[0], args[3], changes, none[0], none[1], none[2]],
    )
}

/// Waits on the poller at most the nanoseconds it is passed, and returns
/// the bytes the events it writes to the buffer fill, or `-errno`.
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
    // The sign bit says it failed.
    let failed = builder.shift_down(answer, 63);
    let filled = builder.shift_up(answer, KEVENT_SHIFT);
    builder.select(failed, answer, filled)
}

/// Sets what a signal does, from the bytes it is passed.
///
/// The kernel takes where to write the old action in place of the length
/// of the new one, and zero says not to write it.
fn signal_action(builder: &mut Builder, args: &[VReg]) -> VReg {
    let no_old = builder.word(0);
    builder.checked_call(SYS_SIGACTION, &[args[0], args[1], no_old])
}

// Sockets.

const SYS_RECVFROM: u64 = 29;
const SYS_GETPEERNAME: u64 = 31;
const SYS_GETSOCKNAME: u64 = 32;
const SYS_GETSOCKOPT: u64 = 118;
const SYS_SENDTO: u64 = 133;
const SYS_POLL: u64 = 230;
const SOL_SOCKET: u64 = 0xffff;
const SO_ERROR: u64 = 0x1007;
/// The bytes of the longest address, a `struct sockaddr_in6`.
const ADDRESS_BYTES: u64 = 28;

/// Waits until the descriptor is ready the ways the second operand says, for
/// at most the milliseconds of the third. A `struct pollfd` is the descriptor,
/// then the ways in the half word after it.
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

/// The number of the error a connection met, or zero, which reading clears.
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

/// Fills the room with the address that the system call `NUMBER` reads, the
/// socket's own or its peer's, and returns the room's size or `-errno`.
fn address<const NUMBER: u64>(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (socket, room, size) = (args[0], args[1], args[2]);
    let length = builder.local(8);
    builder.store(length, 0, size);
    let length = builder.local(8);
    let answer = builder.checked_call(NUMBER, &[socket, room, length]);
    builder.select(answer, answer, size)
}

/// Sends the bytes to an address, both passed as an address and a length.
fn send_to(builder: &mut Builder, args: &[VReg]) -> VReg {
    let flags = builder.word(0);
    builder.checked_call(
        SYS_SENDTO,
        &[args[0], args[1], args[2], flags, args[3], args[4]],
    )
}

/// Fills the room with the sender's address, `ADDRESS_BYTES` long, then what it
/// sent, and returns the bytes of both or `-errno`.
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

// Opening files and asking their size.

const SYS_OPENAT: u64 = 463;
const SYS_FSTAT64: u64 = 339;
/// Darwin's `struct stat64`, and where in it the size is.
const STAT64_BYTES: u32 = 144;
const STAT64_SIZE: i32 = 96;
/// Darwin uses this descriptor for the current working directory.
const AT_FDCWD: u64 = (-2i64).cast_unsigned();

/// Opens the path with the flags and the mode, from the working directory.
/// The path is passed as its address and length, and `openat` reads it to
/// its zero byte, so the length is not passed on.
fn open(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (path, flags, mode) = (args[0], args[2], args[3]);
    let directory = builder.word(AT_FDCWD);
    builder.checked_call(SYS_OPENAT, &[directory, path, flags, mode])
}

const SYS_RENAMEAT: u64 = 465;
const SYS_UNLINKAT: u64 = 472;

/// Gives the path in the first directory the second path in the second one,
/// in place of the file there.
fn rename_in(builder: &mut Builder, args: &[VReg]) -> VReg {
    let &[from, old, _, to, new, _] = args else {
        unreachable!("two directories, and two paths with their lengths");
    };
    builder.checked_call(SYS_RENAMEAT, &[from, old, to, new])
}

/// Removes the path in the directory, unless it is a directory itself.
fn remove_in(builder: &mut Builder, args: &[VReg]) -> VReg {
    let no_flags = builder.word(0);
    builder.checked_call(SYS_UNLINKAT, &[args[0], args[1], no_flags])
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

/// Fills the room with the file's bytes from the place of the second operand.
fn read_at(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (file, place, room, size) = (args[0], args[1], args[2], args[3]);
    builder.checked_call(SYS_PREAD, &[file, room, size, place])
}

/// `fstat64` fills a `struct stat64` in the frame, and the routine returns
/// the size it holds, or `-errno`.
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
