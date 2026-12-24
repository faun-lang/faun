//! What Linux does for a program: how it starts and ends, and the routines
//! it performs, each built where a program calls it.
//!
//! [`ROUTINES`] is the only list of the routines: acceptance asks it for a
//! routine by name, and selection builds each call of one from the same
//! instructions it selects for everything else, around a `syscall`, and the
//! vDSO's clock where the start found it. The start learns what the program
//! needs from the raw instructions selected: it ignores `SIGPIPE` where one
//! writes, finds the vDSO's clock where one reads it, and keeps where the
//! arguments are where one reads them.

use crate::emitter::Emitter;
use crate::linux::{start, threads, vdso};
use crate::machine::{MemoryWidth, Reg};
use crate::system::{Builder, FMA, ProgramUses, Raw, Routines, Selection, System};
use faun_machine::ir::{DataId, Program, Width};
use faun_regalloc::registers::VReg;

pub(super) const SYS_WRITE: u16 = 1;
/// What `write_pieces!` calls.
const SYS_WRITEV: u16 = 20;
const SYS_EXIT: u64 = 60;
/// Ends every thread, where `SYS_EXIT` ends the one that calls it.
const SYS_EXIT_GROUP: u64 = 231;

/// The number the start keeps the address of the vDSO's `clock_gettime`
/// under, where a program reads a clock.
const CLOCK: u8 = 1;
/// The number a byte is kept under that is one once the kernel has had no
/// huge page to give, where a program maps memory.
const NO_HUGE_PAGES: u8 = 2;
/// The number the address of the argument count is kept under.
const ARGUMENTS: u8 = 3;

pub(crate) struct Linux {
    /// Where the start writes the address of the vDSO's `clock_gettime`.
    vdso: Option<DataId>,
    /// Where the start keeps the address of the argument count, with the
    /// arguments' addresses above it.
    arguments: Option<DataId>,
    writes: bool,
    /// Where the handler of a stack overflow runs. In the globals its pages
    /// are touched only by an overflow; in the start's frame they would push
    /// every other frame a page further from the top of the stack.
    signal_stack: SignalStack,
    /// Where the start records whether the processor has FMA3.
    fma: Option<DataId>,
    /// Where [`huge_pages`] records that the kernel had none to give.
    no_huge_pages: Option<DataId>,
    /// What a program with threads keeps for them.
    threads: Option<threads::Threads>,
}

impl Linux {
    /// What the start of `program`, selected as `selection`, must do, with
    /// the data it keeps added to `program`.
    pub(crate) fn for_selection(selection: &Selection, program: &mut Program) -> Self {
        // What is a thread's own is what the program itself has, so it comes
        // before what the start keeps, which the threads share.
        let threads = selection
            .selects(Raw::Clone)
            .then(|| threads::Threads::in_program(program));
        let vdso = selection
            .selects(Raw::Kept(CLOCK))
            .then(|| program.global(&[0; 8]));
        let arguments = selection
            .selects(Raw::Kept(ARGUMENTS))
            .then(|| program.global(&[0; 8]));
        let signal_stack = SignalStack::in_program(program);
        let fma = selection
            .selects(Raw::Kept(FMA))
            .then(|| program.global(&[0]));
        let no_huge_pages = selection
            .selects(Raw::Kept(NO_HUGE_PAGES))
            .then(|| program.global(&[0]));
        Self {
            vdso,
            arguments,
            writes: selection
                .raw()
                .any(|raw| matches!(raw, Raw::SystemCall(SYS_WRITE | SYS_WRITEV))),
            signal_stack,
            fma,
            no_huge_pages,
            threads,
        }
    }
}

pub(crate) enum SignalStack {
    Global(DataId),
    /// A program without globals is not given a writable mapping for it.
    Frame,
}

impl SignalStack {
    fn in_program(program: &mut Program) -> Self {
        if program.globals().is_empty() {
            Self::Frame
        } else {
            let bytes = usize::try_from(start::SIGNAL_STACK_BYTES).expect("a small stack");
            Self::Global(program.global(&vec![0; bytes]))
        }
    }
}

impl Linux {
    /// The system call that ends the whole program.
    const fn exit_number(&self) -> u64 {
        if self.threads.is_some() {
            SYS_EXIT_GROUP
        } else {
            SYS_EXIT
        }
    }
}

impl System for Linux {
    fn start(&mut self, uses: ProgramUses, out: &mut Emitter) {
        if let Some(threads) = &self.threads {
            threads.start_first(out);
        }
        if let Some(slot) = self.arguments {
            out.load_data_address(Reg::Rax, slot);
            out.asm.store(MemoryWidth::Word, Reg::Rsp, Reg::Rax, 0);
        }
        if let Some(slot) = self.vdso {
            vdso::find_vdso_clock(out, slot);
        }
        if uses.recursion {
            start::report_stack_overflow(out, &self.signal_stack, self.exit_number());
        }
        if self.writes {
            start::ignore_broken_pipes(out);
        }
    }

    fn exit(&mut self, out: &mut Emitter) {
        out.materialize(Reg::Rax, self.exit_number());
        out.asm.syscall();
    }

    fn own_to_thread(&self, program: &Program, data: DataId) -> Option<i32> {
        self.threads.as_ref()?.offset(program, data)
    }

    fn kept(&self, id: u8) -> DataId {
        match id {
            FMA => self.fma,
            CLOCK => self.vdso,
            ARGUMENTS => self.arguments,
            NO_HUGE_PAGES => self.no_huge_pages,
            threads::TEMPLATE => self.threads.as_ref().map(|threads| threads.template),
            _ => None,
        }
        .unwrap_or_else(|| panic!("Linux keeps nothing under {id}"))
    }
}

/// Each routine's name, in the target's Faun package or as the compiler
/// calls it, and what builds it.
pub(crate) const ROUTINES: Routines = &[
    ("write!", system_call::<SYS_WRITE>),
    ("read!", system_call::<0>),
    ("close!", system_call::<3>),
    ("open!", open),
    ("open_in!", open_in),
    ("status!", status),
    ("seek!", system_call::<8>),
    ("read_directory!", system_call::<217>),
    ("size!", size),
    ("write_pieces!", system_call::<SYS_WRITEV>),
    ("random!", random),
    ("clock!", clock),
    ("sleep!", sleep),
    ("exit!", exit),
    ("argument_count!", argument_count),
    ("argument_byte!", argument_byte),
    ("environment_byte!", environment_byte),
    (
        faun_machine::platform::FMA_AVAILABLE,
        crate::system::fma_available,
    ),
    ("grow", grow),
    ("map", grow),
    ("remap", remap),
    ("huge_pages", huge_pages),
    ("unmap", system_call::<11>),
    ("set_heap_end", system_call::<12>),
    ("socket!", system_call::<41>),
    ("bind!", system_call::<49>),
    ("listen!", system_call::<50>),
    ("option!", system_call::<54>),
    ("control!", system_call::<72>),
    ("watch!", system_call::<233>),
    ("accept_from!", system_call::<288>),
    ("signal_fd!", system_call::<289>),
    ("poller!", system_call::<291>),
    ("signal_mask!", signal_mask),
    ("events!", events),
    ("events_by_milliseconds!", events_by_milliseconds),
    ("write_words_at!", system_call::<18>),
    ("connect!", system_call::<42>),
    ("shut!", system_call::<48>),
    ("wait_ready!", wait_ready),
    ("connection_error!", connection_error),
    ("address!", address),
    ("send_to!", send_to),
    ("receive_from!", receive_from),
    ("read_at!", read_at),
    ("write_at!", system_call::<18>),
    ("resize!", system_call::<77>),
    ("send_handle!", send_handle),
    ("memory_file!", memory_file),
    ("start_thread!", threads::start_thread),
    ("end_thread!", threads::end),
    ("worker!", threads::worker),
    ("parcel!", threads::parcel),
    ("map_memory!", grow),
    ("unmap_memory!", system_call::<11>),
    ("load!", threads::load),
    ("store!", threads::store),
    ("exchange!", threads::exchange),
    ("copy_out!", threads::copy_out),
    ("copy_in!", threads::copy_in),
    ("release!", threads::release),
    ("event_fd!", system_call::<290>),
];

/// Passes the call's words to the system call `NUMBER`, where the kernel
/// reads them, and returns what the kernel returns.
fn system_call<const NUMBER: u16>(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.system_call(NUMBER, args)
}

// How a program ends and what it was run with.

/// Ends the program with the status it is passed, as the entry's return
/// does.
fn exit(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.exit(args[0]);
    args[0]
}

fn argument_count(builder: &mut Builder, _: &[VReg]) -> VReg {
    let count = arguments(builder);
    builder.load(Width::Word, count, 0)
}

/// The address of the count of the program's arguments, whose own addresses
/// follow it, a word each.
fn arguments(builder: &mut Builder) -> VReg {
    let kept = builder.kept(ARGUMENTS);
    builder.load(Width::Word, kept, 0)
}

/// The byte at the second operand's place in the argument at the first's.
fn argument_byte(builder: &mut Builder, args: &[VReg]) -> VReg {
    let count = arguments(builder);
    let eight = builder.word(8);
    let array = builder.add(count, eight);
    let argument = builder.load_indexed(Width::Word, array, args[0], 3);
    builder.load_indexed(Width::Byte, argument, args[1], 0)
}

/// The byte at the second operand's place in the environment's entry at
/// the first's. The entries' addresses follow the arguments' and the zero
/// that ends them, and a zero ends the entries too. Past the last entry the
/// routine reads that zero, so a walk that stops at an empty entry never
/// reads beyond the list.
fn environment_byte(builder: &mut Builder, args: &[VReg]) -> VReg {
    let arguments = arguments(builder);
    let eight = builder.word(8);
    let array = builder.add(arguments, eight);
    let count = builder.load(Width::Word, arguments, 0);
    let one = builder.word(1);
    let after_arguments = builder.add(count, one);
    let index = builder.add(after_arguments, args[0]);
    let entry = builder.load_indexed(Width::Word, array, index, 3);
    let offset = builder.multiply_by(count, 8);
    let ending = builder.add(array, offset);
    let readable = builder.select(entry, entry, ending);
    builder.load_indexed(Width::Byte, readable, args[1], 0)
}

// A program's memory is mappings of its own, each grown by `mremap`.

const SYS_MMAP: u16 = 9;
const SYS_MREMAP: u16 = 25;
const MREMAP_MAYMOVE: u64 = 1;
const SYS_MADVISE: u16 = 28;
const MADV_HUGEPAGE: u64 = 14;
const MADV_NOHUGEPAGE: u64 = 15;
const SYS_MINCORE: u16 = 27;
const PAGE_BYTES: u64 = 4096;
const HUGE_PAGE_BYTES: u64 = 2 * 1024 * 1024;
const PROT_READ_WRITE: u64 = 0x3;
const MAP_PRIVATE_ANONYMOUS: u64 = 0x22;

/// Returns the address of as many new bytes as it is passed.
fn grow(builder: &mut Builder, args: &[VReg]) -> VReg {
    let size = args[0];
    let anywhere = builder.word(0);
    let protection = builder.word(PROT_READ_WRITE);
    let flags = builder.word(MAP_PRIVATE_ANONYMOUS);
    let no_file = builder.word(u64::MAX);
    let offset = builder.word(0);
    builder.system_call(
        SYS_MMAP,
        &[anywhere, size, protection, flags, no_file, offset],
    )
}

/// Moves a mapping to as many bytes as it is newly passed. The kernel may
/// move the pages wherever the mapping cannot grow where it lies.
fn remap(builder: &mut Builder, args: &[VReg]) -> VReg {
    let may_move = builder.word(MREMAP_MAYMOVE);
    builder.system_call(SYS_MREMAP, &[args[0], args[1], args[2], may_move])
}

/// Asks for huge pages for the mapping of `args[2]` bytes at `args[0]`, whose
/// first `args[1]` bytes it held before.
///
/// Where free memory is in small pieces, the kernel by default stops a
/// program that asks, to move other pages together, at the first touch of
/// every huge page, and mostly in vain: that takes many times longer than
/// touching small pages. So the first huge page's worth of new bytes is
/// touched here. Where only a small page of it came, the advice is taken
/// back, and the program asks no more.
fn huge_pages(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (address, held, size) = (args[0], args[1], args[2]);
    let new = builder.add(address, held);
    let less = builder.word(HUGE_PAGE_BYTES - 1);
    let up = builder.add(new, less);
    let first = builder.and_by(up, !(HUGE_PAGE_BYTES - 1));
    let huge = builder.word(HUGE_PAGE_BYTES);
    let past = builder.add(first, huge);
    let end = builder.add(address, size);
    let short = builder.below(end, past);
    let (short, long) = builder.branch(short);

    builder.enter(long);
    let none = builder.kept(NO_HUGE_PAGES);
    let none = builder.load(Width::Byte, none, 0);
    let (none, ask) = builder.branch(none);

    // Fresh bytes are zero already. The last small page is in memory only
    // where the whole huge page is.
    builder.enter(ask);
    let advice = builder.word(MADV_HUGEPAGE);
    builder.system_call(SYS_MADVISE, &[address, size, advice]);
    let zero = builder.word(0);
    builder.store(Width::Byte, first, 0, zero);
    let present = builder.local(1);
    let zero = builder.word(0);
    builder.store(Width::Byte, present, 0, zero);
    let before_last = builder.word(HUGE_PAGE_BYTES - PAGE_BYTES);
    let last = builder.add(first, before_last);
    let page = builder.word(PAGE_BYTES);
    builder.system_call(SYS_MINCORE, &[last, page, present]);
    let present = builder.local(1);
    let present = builder.load(Width::Byte, present, 0);
    let (given, refused) = builder.branch(present);

    // The whole mapping again, since `mremap` takes no mapping whose parts
    // are advised differently.
    builder.enter(refused);
    let advice = builder.word(MADV_NOHUGEPAGE);
    builder.system_call(SYS_MADVISE, &[address, size, advice]);
    let none_left = builder.kept(NO_HUGE_PAGES);
    let one = builder.word(1);
    builder.store(Width::Byte, none_left, 0, one);
    let refused = builder.block();
    builder.rejoin(&[short, none, given, refused]);
    address
}

// A descriptor's bytes move where they lie, and a file or a directory is
// opened beneath the working directory or beneath a directory.

const SYS_FSTAT: u16 = 5;
const SYS_NEWFSTATAT: u16 = 262;
/// `struct stat` on x86-64, and where in it the size is.
const STAT_BYTES: u32 = 144;
const STAT_SIZE: i32 = 48;
const SYS_OPENAT2: u16 = 437;
const AT_FDCWD: u64 = (-100i64).cast_unsigned();
/// The kernel rejects a path that escapes the directory by `..`, from the
/// root, or through a link.
const RESOLVE_BENEATH: u64 = 0x08;
const OPEN_HOW_BYTES: u32 = 24;

/// Opens the path with the flags and the mode, beneath the working
/// directory.
fn open(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (path, flags, mode) = (args[0], args[2], args[3]);
    let directory = builder.word(AT_FDCWD);
    open_beneath(builder, directory, path, flags, mode)
}

/// Opens the path with the flags beneath the directory it is passed, and
/// creates nothing, so the mode is zero.
fn open_in(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (directory, path, flags) = (args[0], args[1], args[3]);
    let mode = builder.word(0);
    open_beneath(builder, directory, path, flags, mode)
}

/// `openat2`'s `how`, in the frame, holds the flags, the mode for a created
/// file, and that the path resolves beneath the directory.
fn open_beneath(
    builder: &mut Builder,
    directory: VReg,
    path: VReg,
    flags: VReg,
    mode: VReg,
) -> VReg {
    let how = builder.local(OPEN_HOW_BYTES);
    builder.store(Width::Word, how, 0, flags);
    builder.store(Width::Word, how, 8, mode);
    let beneath = builder.word(RESOLVE_BENEATH);
    builder.store(Width::Word, how, 16, beneath);
    let size = builder.word(OPEN_HOW_BYTES.into());
    builder.system_call(SYS_OPENAT2, &[directory, path, how, size])
}

/// `fstat` fills a `struct stat` in the frame, and the routine returns the
/// size it holds, or `-errno`.
fn size(builder: &mut Builder, args: &[VReg]) -> VReg {
    let stat = builder.local(STAT_BYTES);
    let answer = builder.system_call(SYS_FSTAT, &[args[0], stat]);
    let size = builder.load(Width::Word, stat, STAT_SIZE);
    builder.select(answer, answer, size)
}

const SYS_PREAD64: u16 = 17;

/// Fills the room with the file's bytes from the place of the second operand.
fn read_at(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (file, place, room, size) = (args[0], args[1], args[2], args[3]);
    builder.system_call(SYS_PREAD64, &[file, room, size, place])
}

/// `newfstatat` fills the room with a `struct stat` of the path in the
/// directory, read with the flags, and the routine returns how many bytes
/// that is, the room's size, or `-errno`. The system module passes room for
/// exactly one.
fn status(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (directory, path, flags, room, size) = (args[0], args[1], args[3], args[4], args[5]);
    let answer = builder.system_call(SYS_NEWFSTATAT, &[directory, path, room, flags]);
    builder.select(answer, answer, size)
}

// What Linux reads from outside the program: its clocks and its entropy.

const SYS_GETRANDOM: u16 = 318;
const SYS_CLOCK_GETTIME: u16 = 228;
const SYS_CLOCK_NANOSLEEP: u16 = 230;
const TIMER_ABSTIME: u64 = 1;
const NANOS_PER_SECOND: u64 = 1_000_000_000;

/// No flags selects the urandom source, which blocks only until the
/// kernel's generator is first ready.
fn random(builder: &mut Builder, args: &[VReg]) -> VReg {
    let flags = builder.word(0);
    builder.system_call(SYS_GETRANDOM, &[args[0], args[1], flags])
}

/// The clock its operand names, in nanoseconds. The `timespec` starts as
/// zeros, so a clock the kernel cannot read gives zero. Where the start found
/// the vDSO's `clock_gettime`, it is called rather than the kernel.
fn clock(builder: &mut Builder, args: &[VReg]) -> VReg {
    let time = builder.local(16);
    for offset in [0, 8] {
        let zero = builder.word(0);
        builder.store(Width::Word, time, offset, zero);
    }
    let kept = builder.kept(CLOCK);
    let vdso = builder.load(Width::Word, kept, 0);
    let (found, missing) = builder.branch(vdso);
    builder.enter(found);
    builder.call(vdso, &[args[0], time]);
    let found = builder.block();
    builder.enter(missing);
    builder.system_call(SYS_CLOCK_GETTIME, &[args[0], time]);
    let missing = builder.block();
    builder.rejoin(&[found, missing]);
    let time = builder.local(16);
    let seconds = builder.load(Width::Word, time, 0);
    let nanos = builder.load(Width::Word, time, 8);
    let seconds = builder.multiply_by(seconds, NANOS_PER_SECOND);
    builder.add(seconds, nanos)
}

/// The address of a `timespec` of the nanoseconds, in the frame.
fn time_of(builder: &mut Builder, nanos: VReg) -> VReg {
    let billion = builder.word(NANOS_PER_SECOND);
    let seconds = builder.divide(nanos, billion);
    let whole = builder.multiply_by(seconds, NANOS_PER_SECOND);
    let nanos = builder.subtract(nanos, whole);
    let time = builder.local(16);
    builder.store(Width::Word, time, 0, seconds);
    builder.store(Width::Word, time, 8, nanos);
    time
}

/// With `TIMER_ABSTIME` the clock sleeps until it reads the deadline, so a
/// deadline already past wakes at once, and a sleep a signal interrupts is
/// requested again unchanged.
fn sleep(builder: &mut Builder, args: &[VReg]) -> VReg {
    let clock = args[0];
    let time = time_of(builder, args[1]);
    let absolute = builder.word(TIMER_ABSTIME);
    let unused = builder.word(0);
    builder.system_call(SYS_CLOCK_NANOSLEEP, &[clock, absolute, time, unused])
}

// What a server asks of Linux beyond its numbered calls.

const SYS_RT_SIGPROCMASK: u16 = 14;
const SYS_EPOLL_WAIT: u16 = 232;
const SYS_EPOLL_PWAIT2: u16 = 441;
/// The system module's buffer holds `EPOLL_EVENTS` events.
const EPOLL_EVENTS: u64 = 64;
const EPOLL_EVENT_BYTES: u64 = 12;

/// Sets which signals are held back, from the set it is passed. The kernel
/// takes where to write the old set before the new set's size, and zero says
/// not to write it.
fn signal_mask(builder: &mut Builder, args: &[VReg]) -> VReg {
    let no_old = builder.word(0);
    builder.system_call(SYS_RT_SIGPROCMASK, &[args[0], args[1], no_old, args[2]])
}

/// Waits on the poller at most the nanoseconds it is passed. The buffer
/// always holds `EPOLL_EVENTS` packed events of twelve bytes. The result is
/// the bytes filled, so a read of them is as long as they are. A `-errno`
/// result stays, such as from a kernel before 5.11, which has no such call.
fn events(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (poller, timeout, buffer) = (args[0], args[1], args[2]);
    let time = time_of(builder, timeout);
    let most = builder.word(EPOLL_EVENTS);
    let no_mask = builder.word(0);
    let mask_bytes = builder.word(0);
    let count = builder.system_call(
        SYS_EPOLL_PWAIT2,
        &[poller, buffer, most, time, no_mask, mask_bytes],
    );
    bytes_of_events(builder, count)
}

/// What [`events`] does, counting milliseconds.
fn events_by_milliseconds(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (poller, timeout, buffer) = (args[0], args[1], args[2]);
    let most = builder.word(EPOLL_EVENTS);
    let count = builder.system_call(SYS_EPOLL_WAIT, &[poller, buffer, most, timeout]);
    bytes_of_events(builder, count)
}

fn bytes_of_events(builder: &mut Builder, count: VReg) -> VReg {
    let filled = builder.multiply_by(count, EPOLL_EVENT_BYTES);
    let failed = builder.shift_down(count, 63);
    builder.select(failed, count, filled)
}

const SYS_POLL: u16 = 7;
const SYS_SENDTO: u16 = 44;
const SYS_RECVFROM: u16 = 45;
const SYS_GETSOCKNAME: u16 = 51;
const SYS_GETSOCKOPT: u16 = 55;
const SO_ERROR: u64 = 4;
/// The bytes of the longest address, a `struct sockaddr_in6`.
const ADDRESS_BYTES: u64 = 28;

/// Waits until the descriptor is ready the ways the second operand says, for
/// at most the milliseconds of the third. A `struct pollfd` is the descriptor,
/// then the ways in the half word after it.
fn wait_ready(builder: &mut Builder, args: &[VReg]) -> VReg {
    let polled = builder.local(8);
    let ways = builder.multiply_by(args[1], 1 << 32);
    let word = builder.add(args[0], ways);
    builder.store(Width::Word, polled, 0, word);
    let one = builder.word(1);
    builder.system_call(SYS_POLL, &[polled, one, args[2]])
}

/// The number of the error a connection met, or zero, which reading clears.
fn connection_error(builder: &mut Builder, args: &[VReg]) -> VReg {
    let length_at = 8;
    let room = builder.local(16);
    let value = builder.word(0);
    builder.store(Width::Word, room, 0, value);
    let four = builder.word(4);
    builder.store(Width::Word, room, length_at, four);
    let length = builder.local_at(16, length_at.cast_unsigned());
    let level = builder.word(SOL_SOCKET);
    let name = builder.word(SO_ERROR);
    let answer = builder.system_call(SYS_GETSOCKOPT, &[args[0], level, name, room, length]);
    let error = builder.load(Width::Word, room, 0);
    builder.select(answer, answer, error)
}

/// Fills the room with the socket's own address, and returns the room's size
/// or `-errno`.
fn address(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (socket, room, size) = (args[0], args[1], args[2]);
    let length = builder.local(8);
    builder.store(Width::Word, length, 0, size);
    let answer = builder.system_call(SYS_GETSOCKNAME, &[socket, room, length]);
    builder.select(answer, answer, size)
}

/// Sends the bytes to an address, both passed as an address and a length.
fn send_to(builder: &mut Builder, args: &[VReg]) -> VReg {
    let flags = builder.word(MSG_NOSIGNAL);
    builder.system_call(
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
    builder.store(Width::Word, length, 0, address_bytes);
    let flags = builder.word(0);
    let answer = builder.system_call(SYS_RECVFROM, &[socket, bytes, count, flags, room, length]);
    let filled = builder.add(answer, address_bytes);
    let failed = builder.shift_down(answer, 63);
    builder.select(failed, answer, filled)
}

// What a window on Wayland asks of Linux beyond its numbered calls: shared
// memory to draw into, and a socket that passes it to the compositor.

const SYS_SENDMSG: u16 = 46;
const SYS_MEMFD_CREATE: u16 = 319;
const MFD_CLOEXEC: u64 = 1;
/// Linux never sends `SIGPIPE` for a send with this flag.
const MSG_NOSIGNAL: u64 = 0x4000;
const SOL_SOCKET: u64 = 1;
const SCM_RIGHTS: u64 = 1;

/// A `struct msghdr`, then the one `struct iovec` it names, then a
/// `struct cmsghdr` with one descriptor, padded to a word.
const MESSAGE_BYTES: u32 = 56;
const PIECE_AT: u32 = MESSAGE_BYTES;
const CONTROL_AT: u32 = PIECE_AT + 16;
const CONTROL_BYTES: u32 = 24;
const ROOM_BYTES: u32 = CONTROL_AT + CONTROL_BYTES;

/// Creates a file in memory, named by the bytes up to the zero that ends
/// them, closed in any program this one starts.
fn memory_file(builder: &mut Builder, args: &[VReg]) -> VReg {
    let flags = builder.word(MFD_CLOEXEC);
    builder.system_call(SYS_MEMFD_CREATE, &[args[0], flags])
}

/// Sends the bytes on the socket with the descriptor of the third operand
/// in `SCM_RIGHTS`, and returns how many bytes went, or `-errno`.
fn send_handle(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (socket, bytes, count, passed) = (args[0], args[1], args[2], args[3]);
    let message = builder.local(ROOM_BYTES);
    let piece = builder.local_at(ROOM_BYTES, PIECE_AT);
    let control = builder.local_at(ROOM_BYTES, CONTROL_AT);
    let zero = builder.word(0);
    builder.store(Width::Word, message, 0, zero);
    builder.store(Width::Word, message, 8, zero);
    builder.store(Width::Word, message, 16, piece);
    let one = builder.word(1);
    builder.store(Width::Word, message, 24, one);
    builder.store(Width::Word, message, 32, control);
    let control_bytes = builder.word(CONTROL_BYTES.into());
    builder.store(Width::Word, message, 40, control_bytes);
    builder.store(Width::Word, message, 48, zero);
    builder.store(Width::Word, piece, 0, bytes);
    builder.store(Width::Word, piece, 8, count);
    let control_length = builder.word(20);
    builder.store(Width::Word, control, 0, control_length);
    let level = builder.word(SOL_SOCKET);
    builder.store(Width::Bits32, control, 8, level);
    let kind = builder.word(SCM_RIGHTS);
    builder.store(Width::Bits32, control, 12, kind);
    builder.store(Width::Word, control, 16, passed);
    let flags = builder.word(MSG_NOSIGNAL);
    builder.system_call(SYS_SENDMSG, &[socket, message, flags])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn routines_match_declarations() {
        let names = ROUTINES.iter().map(|&(name, _)| name);
        faun_driver::test_support::check_routines(&crate::X86_64_LINUX, names);
    }
}
