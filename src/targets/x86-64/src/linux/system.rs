//! What Linux does for a program: how it starts and ends, and the routines
//! it performs, each built where a program calls it.
//!
//! [`ROUTINES`] is the only list of the routines: acceptance asks it for a
//! routine by name, and selection builds each call of one from the same
//! instructions it selects for everything else, around a `syscall`, and the
//! vDSO's clock where the start found it. The start learns what the program
//! needs from the raw instructions selected: it ignores `SIGPIPE` where one
//! writes, has the programs it starts waited for, finds the vDSO's clock where one reads it, and keeps where the
//! arguments are where one reads them.

use crate::linux::{child, start, threads, vdso};
use crate::machine::Assembler;
use crate::machine::{MemoryWidth, Reg};
use crate::system::{Builder, CARRYLESS, FMA, ProgramUses, Raw, Routines, Selection, System};
use faun_machine::ir::{DataId, Program, Width};
use faun_regalloc::registers::VReg;

pub(super) const SYS_WRITE: u16 = 1;
/// What `write_pieces!` calls.
const SYS_WRITEV: u16 = 20;
pub(super) const SYS_EXIT: u64 = 60;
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
    starts_programs: bool,
    /// Where the handler of a stack overflow runs. In the globals its pages
    /// are touched only by an overflow; in the start's frame they would push
    /// every other frame a page further from the top of the stack.
    signal_stack: SignalStack,
    /// Where the start records whether the processor has FMA3.
    fma: Option<DataId>,
    /// Where the start records whether the processor has carryless products.
    carryless: Option<DataId>,
    /// Where [`huge_pages`] records that the kernel had none to give.
    no_huge_pages: Option<DataId>,
    /// What a program with threads keeps for them.
    threads: Option<threads::Threads>,
    /// The words that every thread shares.
    shared_words: Option<DataId>,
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
        let shared_words = selection
            .selects(Raw::Kept(threads::SHARED))
            .then(|| program.global(&[0; threads::SHARED_BYTES]));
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
        let carryless = selection
            .selects(Raw::Kept(CARRYLESS))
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
            starts_programs: selection.selects(Raw::Child),
            signal_stack,
            fma,
            carryless,
            no_huge_pages,
            threads,
            shared_words,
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
    fn start(&mut self, uses: ProgramUses, asm: &mut Assembler) {
        if let Some(threads) = &self.threads {
            threads.start_first(asm);
        }
        if let Some(slot) = self.arguments {
            asm.load_data_address(Reg::Rax, slot);
            asm.store(MemoryWidth::Word, Reg::Rsp, Reg::Rax, 0);
        }
        if let Some(slot) = self.vdso {
            vdso::find_vdso_clock(asm, slot);
        }
        if uses.recursion {
            start::report_stack_overflow(asm, &self.signal_stack, self.exit_number());
        }
        if self.writes {
            start::ignore_broken_pipes(asm);
        }
        if self.starts_programs {
            start::keep_ended_programs(asm);
        }
    }

    fn exit(&mut self, asm: &mut Assembler) {
        asm.materialize(Reg::Rax, self.exit_number());
        asm.syscall();
    }

    fn own_to_thread(&self, program: &Program, data: DataId) -> Option<i32> {
        self.threads.as_ref()?.offset(program, data)
    }

    fn kept(&self, id: u8) -> DataId {
        match id {
            FMA => self.fma,
            CARRYLESS => self.carryless,
            CLOCK => self.vdso,
            ARGUMENTS => self.arguments,
            NO_HUGE_PAGES => self.no_huge_pages,
            threads::TEMPLATE => self.threads.as_ref().map(|threads| threads.template),
            threads::SHARED => self.shared_words,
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
    ("rename_in!", rename_in),
    ("remove_in!", remove_in),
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
    ("has_environment_entry!", has_environment_entry),
    ("environment_byte!", environment_byte),
    (
        faun_machine::platform::FMA_AVAILABLE,
        crate::system::fma_available,
    ),
    (
        faun_machine::platform::CARRYLESS_AVAILABLE,
        crate::system::carryless_available,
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
    ("poll!", poll),
    ("wait_readable!", wait_for::<POLLIN>),
    ("wait_writable!", wait_for::<POLLOUT>),
    ("wait_for_message!", wait_for_event),
    ("wait_for_room!", wait_for_event),
    ("receive_now!", receive_now),
    ("send_now!", send_now),
    ("send_pieces_now!", send_pieces_now),
    ("connection_error!", connection_error),
    ("address!", address::<SYS_GETSOCKNAME>),
    ("peer_address!", address::<SYS_GETPEERNAME>),
    ("send_to!", send_to),
    ("receive_from!", receive_from),
    ("read_at!", read_at),
    ("write_at!", system_call::<18>),
    ("resize!", system_call::<77>),
    ("sync!", system_call::<74>),
    ("send_handle!", send_handle),
    ("memory_file!", memory_file),
    ("open_pipe!", open_pipe),
    ("open_null!", open_null),
    ("probe!", probe),
    ("start_program!", child::start_program),
    ("wait_program!", wait_program),
    ("signal!", signal),
    ("poll_any!", poll_any),
    ("start_thread!", threads::start_thread),
    ("restart!", threads::restart),
    ("end_thread!", threads::end),
    ("desk!", threads::desk),
    ("shared_words!", threads::shared_words),
    ("processors!", processors),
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
    ("size_in_bytes", threads::size_in_bytes),
    ("append_numbers", threads::copy_numbers),
    ("count_words", threads::count_numbers::<3>),
    ("words_of_bytes", threads::copy_numbers),
    ("count_half_words", threads::count_numbers::<2>),
    ("half_words_of_bytes", threads::copy_numbers),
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

/// Whether the environment has an entry at the operand's place, as its
/// address or zero. The entries' addresses follow the arguments' and the zero
/// that ends them, and a zero ends the entries too.
fn has_environment_entry(builder: &mut Builder, args: &[VReg]) -> VReg {
    let addresses = arguments(builder);
    let count = builder.load(Width::Word, addresses, 0);
    let two = builder.word(2);
    let before = builder.add(count, two);
    let at = builder.add(before, args[0]);
    builder.load_indexed(Width::Word, addresses, at, 3)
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

const SYS_RENAMEAT: u16 = 264;
const SYS_UNLINKAT: u16 = 263;

/// The kernel reads each name to its zero byte, so no length is passed on.
fn rename_in(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.system_call(SYS_RENAMEAT, &[args[0], args[1], args[3], args[4]])
}

/// No flags removes only what is not a directory.
fn remove_in(builder: &mut Builder, args: &[VReg]) -> VReg {
    let flags = builder.word(0);
    builder.system_call(SYS_UNLINKAT, &[args[0], args[1], flags])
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

/// Fills the room with a bit for each processor the thread may run on, by
/// `sched_getaffinity`, which takes the room after its size.
fn processors(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (thread, room, size) = (args[0], args[1], args[2]);
    builder.system_call(SYS_SCHED_GETAFFINITY, &[thread, size, room])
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
const SYS_SCHED_GETAFFINITY: u16 = 204;
const SYS_SENDTO: u16 = 44;
const SYS_RECVFROM: u16 = 45;
const SYS_GETSOCKNAME: u16 = 51;
const SYS_GETPEERNAME: u16 = 52;
const SYS_GETSOCKOPT: u16 = 55;
const SO_ERROR: u64 = 4;
/// The bytes of the longest address, a `struct sockaddr_in6`.
const ADDRESS_BYTES: u64 = 28;

/// Waits until the descriptor is ready the ways the second operand says, for
/// at most the milliseconds of the third. A `struct pollfd` is the descriptor,
/// then the ways in the half word after it.
fn poll(builder: &mut Builder, args: &[VReg]) -> VReg {
    let polled = builder.local(8);
    builder.store(Width::Bits32, polled, 0, args[0]);
    builder.store(Width::Bits32, polled, 4, args[1]);
    let one = builder.word(1);
    builder.system_call(SYS_POLL, &[polled, one, args[2]])
}

const POLLIN: u64 = 1;
const POLLOUT: u64 = 4;

/// Waits until the handle is ready in one way, or a signal comes.
fn wait_for<const WAY: u64>(builder: &mut Builder, args: &[VReg]) -> VReg {
    let way = builder.word(WAY);
    let forever = builder.word(u64::MAX);
    poll(builder, &[args[0], way, forever])
}

/// Waits until something was added to the event that the second operand is the number
/// of, and takes that. The first says only whose event it is.
fn wait_for_event(builder: &mut Builder, args: &[VReg]) -> VReg {
    let count = builder.local(8);
    let size = builder.word(8);
    builder.system_call(SYS_READ, &[args[1], count, size])
}

/// Fails with `EAGAIN` where a call would wait, as if the socket never did.
const MSG_DONTWAIT: u64 = 0x40;
const SYS_READ: u16 = 0;

/// `read!` of a socket that waits, without waiting.
fn receive_now(builder: &mut Builder, args: &[VReg]) -> VReg {
    let flags = builder.word(MSG_DONTWAIT);
    let nobody = builder.word(0);
    builder.system_call(
        SYS_RECVFROM,
        &[args[0], args[1], args[2], flags, nobody, nobody],
    )
}

/// `write!` to a socket that waits, without waiting.
fn send_now(builder: &mut Builder, args: &[VReg]) -> VReg {
    let flags = builder.word(MSG_DONTWAIT | MSG_NOSIGNAL);
    let nobody = builder.word(0);
    builder.system_call(
        SYS_SENDTO,
        &[args[0], args[1], args[2], flags, nobody, nobody],
    )
}

/// `write_pieces!` to a socket that waits, without waiting.
fn send_pieces_now(builder: &mut Builder, args: &[VReg]) -> VReg {
    let message = builder.local(MESSAGE_BYTES);
    let zero = builder.word(0);
    for at in [0, 8, 32, 40, 48] {
        builder.store(Width::Word, message, at, zero);
    }
    builder.store(Width::Word, message, 16, args[1]);
    builder.store(Width::Word, message, 24, args[2]);
    let flags = builder.word(MSG_DONTWAIT | MSG_NOSIGNAL);
    builder.system_call(SYS_SENDMSG, &[args[0], message, flags])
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

/// Fills the room with the address that the system call `NUMBER` reads, the
/// socket's own or its peer's, and returns the room's size or `-errno`.
fn address<const NUMBER: u16>(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (socket, room, size) = (args[0], args[1], args[2]);
    let length = builder.local(8);
    builder.store(Width::Word, length, 0, size);
    let answer = builder.system_call(NUMBER, &[socket, room, length]);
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
    let (socket, flags, room, size) = (args[0], args[1], args[2], args[3]);
    let address_bytes = builder.word(ADDRESS_BYTES);
    let bytes = builder.add(room, address_bytes);
    let count = builder.subtract(size, address_bytes);
    let length = builder.local(8);
    builder.store(Width::Word, length, 0, address_bytes);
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

// What starting a program needs beyond `child`: pipes to it, whether a file can
// be run, waiting for it to end and ending it.

const SYS_PIPE2: u16 = 293;
const SYS_OPENAT: u16 = 257;
const SYS_WAITID: u16 = 247;
const SYS_PIDFD_SEND_SIGNAL: u16 = 424;
const SYS_FACCESSAT2: u16 = 439;
const O_RDWR_CLOEXEC: u64 = 0o2_000_002;
const P_PIDFD: u64 = 3;
const X_OK: u64 = 1;
/// Checked as opening is, by the rights the program has and not by those of
/// who ran it.
const AT_EACCESS: u64 = 0x200;

/// Fills the room with the numbers of a new pipe's two descriptors, four
/// bytes each, the one to read first.
fn open_pipe(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (flags, room, size) = (args[0], args[1], args[2]);
    let answer = builder.system_call(SYS_PIPE2, &[room, flags]);
    builder.select(answer, answer, size)
}

/// Opens the device that reads as empty and takes any write.
fn open_null(builder: &mut Builder, _: &[VReg]) -> VReg {
    let path = builder.local(16);
    let (start, end) = (*b"/dev/nul", *b"l\0\0\0\0\0\0\0");
    for (offset, part) in [(0, start), (8, end)] {
        let part = builder.word(u64::from_le_bytes(part));
        builder.store(Width::Word, path, offset, part);
    }
    let directory = builder.word(AT_FDCWD);
    let flags = builder.word(O_RDWR_CLOEXEC);
    builder.system_call(SYS_OPENAT, &[directory, path, flags])
}

/// Whether the program may run the file at a path anywhere, as zero or
/// `-errno`.
fn probe(builder: &mut Builder, args: &[VReg]) -> VReg {
    let directory = builder.word(AT_FDCWD);
    let to_run = builder.word(X_OK);
    let flags = builder.word(AT_EACCESS);
    builder.system_call(SYS_FACCESSAT2, &[directory, args[0], to_run, flags])
}

/// Fills the room with a `struct siginfo` of how the program ended, as the
/// options say, and returns the room's size or `-errno`.
fn wait_program(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (process, options, room, size) = (args[0], args[1], args[2], args[3]);
    let by_handle = builder.word(P_PIDFD);
    let no_usage = builder.word(0);
    let answer = builder.system_call(SYS_WAITID, &[by_handle, process, room, options, no_usage]);
    builder.select(answer, answer, size)
}

fn signal(builder: &mut Builder, args: &[VReg]) -> VReg {
    let no_details = builder.word(0);
    let flags = builder.word(0);
    builder.system_call(
        SYS_PIDFD_SEND_SIGNAL,
        &[args[0], args[1], no_details, flags],
    )
}

/// Waits until any of four descriptors is ready, the first to be written and
/// the rest to be read, for at most the milliseconds of the last operand. A
/// descriptor past any is passed over. Returns the ways each is ready, 16
/// bits each from the least significant, or `-errno`.
fn poll_any(builder: &mut Builder, args: &[VReg]) -> VReg {
    const POLLIN: u64 = 1;
    const POLLOUT: u64 = 4;
    let polled = builder.local(32);
    for (offset, (&descriptor, ways)) in (0..)
        .step_by(8)
        .zip(args.iter().zip([POLLOUT, POLLIN, POLLIN, POLLIN]))
    {
        builder.store(Width::Bits32, polled, offset, descriptor);
        let ways = builder.word(ways);
        builder.store(Width::Bits32, polled, offset + 4, ways);
    }
    let four = builder.word(4);
    let answer = builder.system_call(SYS_POLL, &[polled, four, args[4]]);
    let polled = builder.local(32);
    let mut ready = builder.word(0);
    for offset in [30, 22, 14, 6] {
        let ways = builder.load(Width::Bits16, polled, offset);
        let above = builder.shift_up(ready, 16);
        ready = builder.or(above, ways);
    }
    let failed = builder.shift_down(answer, 63);
    builder.select(failed, answer, ready)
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
