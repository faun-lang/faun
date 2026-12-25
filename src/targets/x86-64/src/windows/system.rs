//! What Windows does for a program: how it starts, the routines it performs
//! and how it ends.
//!
//! Windows has system calls too, but their numbers change with each version,
//! so a program calls the functions of Windows's own libraries. Each routine
//! of [`ROUTINES`], the only list of them, is built where a program calls it,
//! from the same instructions selection makes of everything else, around
//! calls of those functions through the table of imports. The start learns
//! what the program needs from the raw instructions selected: it sets the
//! console to UTF-8 where one writes, and the image imports only the
//! functions called.

use crate::emitter::Emitter;
use crate::machine::{Alu, Condition, MemoryWidth, Reg, RegisterWidth, ShiftDirection};
use crate::system::{Builder, FMA, ProgramUses, Raw, Routines, Selection, System};
use crate::windows::import::Import;
use faun_machine::ir::{DataId, Program, Width};
use faun_regalloc::registers::VReg;

/// The number the start keeps the room under where `open!` copies a path,
/// as Windows reads UTF-16 only from an even address.
const PATH: u8 = 1;
/// The most bytes a path may take, as Windows counts them in 16 bits.
const PATH_BYTES: u64 = 0xFFFE;

const UTF8_CODE_PAGE: u64 = 65001;
/// What a failed `mmap` of Linux returns.
const NO_MEMORY: u64 = (-12i64).cast_unsigned();
const MEM_COMMIT_RESERVE: u64 = 0x3000;
const PAGE_READWRITE: u64 = 4;

const EXCEPTION_STACK_OVERFLOW: i32 = 0xC000_00FD_u32.cast_signed();
const EXCEPTION_ACCESS_VIOLATION: i32 = 0xC000_0005_u32.cast_signed();
const EXCEPTION_ADDRESS: i32 = 40;
const CONTEXT_RSP: i32 = 0x98;
/// A fault up to this power of two above `rsp` still counts as the stack
/// running out, because a frame's slots lie above where `rsp` was moved to.
const STACK_FAULT_REACH_BITS: u8 = 16;
/// What the handler may use once the stack has run out.
const STACK_GUARANTEE: u64 = 16 * 1024;
const STACK_OVERFLOW_MESSAGE: &[u8; 16] = b"stack overflow\n\0";
const STACK_OVERFLOW_STATUS: u64 = 3;
const STD_ERROR_HANDLE: i32 = -12;
const CURRENT_PROCESS: i32 = -1;

pub(crate) struct Windows {
    /// A slot for each [`Import`], then the console's own code page.
    slots: DataId,
    /// What the program calls: its routines, its start and its end.
    imports: Vec<Import>,
    /// A program that writes sets the console to UTF-8 while it runs.
    writes: bool,
    /// Where `open!` copies a path.
    path: Option<DataId>,
    /// Where the start records whether the processor has FMA3.
    fma: Option<DataId>,
}

impl Windows {
    /// The import slots and the console's code page, which a program keeps
    /// first among what it writes.
    pub(crate) const SLOTS_BYTES: usize = Import::SLOTS_BYTES + 8;

    /// What the start of `program`, selected as `selection` with the import
    /// slots at `slots`, must do, with the data it keeps added to `program`.
    pub(crate) fn for_selection(
        slots: DataId,
        selection: &Selection,
        program: &mut Program,
    ) -> Self {
        let mut imports = Vec::new();
        for raw in selection.raw() {
            if let Raw::Import { slot } = raw
                && let Some(import) = Import::at(slot)
                && !imports.contains(&import)
            {
                imports.push(import);
            }
        }
        let path = selection.selects(Raw::Kept(PATH)).then(|| {
            // UTF-16 is read only from an even address.
            let padding = program.globals().len().next_multiple_of(8) - program.globals().len();
            program.global(&vec![0; padding]);
            program.global(&vec![0; usize::try_from(PATH_BYTES).expect("a small path")])
        });
        Self {
            slots,
            writes: imports.contains(&Import::WriteFile),
            imports,
            path,
            fma: selection
                .selects(Raw::Kept(FMA))
                .then(|| program.global(&[0])),
        }
    }

    /// What the program calls.
    pub(crate) fn called(&self) -> impl Iterator<Item = Import> + '_ {
        let called = |import: &Import| self.imports.contains(import);
        Import::ALL.iter().copied().filter(called)
    }

    /// Calls a function of Windows from the start or the end, with the stack
    /// aligned and its arguments where it reads them.
    fn call_import(&mut self, import: Import, out: &mut Emitter) {
        if !self.imports.contains(&import) {
            self.imports.push(import);
        }
        let slot = i32::from(import.slot());
        out.asm.load_data_address(Reg::Rax, self.slots);
        out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rax, slot);
        out.asm.call_register(Reg::Rax);
        out.forget_all();
    }

    /// Where [`Self::slots`] keeps the console's own code page.
    fn code_page_slot() -> i32 {
        i32::try_from(Import::SLOTS_BYTES).expect("a small table")
    }

    /// A console shows a program's UTF-8 as text only in this code page. The
    /// end of the program puts back the one it had.
    fn start_console(&mut self, out: &mut Emitter) {
        self.call_import(Import::GetConsoleOutputCP, out);
        out.asm.load_data_address(Reg::Rcx, self.slots);
        let slot = Self::code_page_slot();
        out.asm.store(MemoryWidth::Word, Reg::Rax, Reg::Rcx, slot);
        out.materialize(Reg::Rcx, UTF8_CODE_PAGE);
        self.call_import(Import::SetConsoleOutputCP, out);
    }

    /// Windows ends a program whose stack runs out without a word. Its handler
    /// runs on that same stack, in the part `SetThreadStackGuarantee` keeps.
    fn report_stack_overflow(&mut self, out: &mut Emitter) {
        out.materialize(Reg::Rax, STACK_GUARANTEE);
        out.asm.store(MemoryWidth::Word, Reg::Rax, Reg::Rsp, 32);
        out.asm.add3(Reg::Rcx, Reg::Rsp, None, 32);
        self.call_import(Import::SetThreadStackGuarantee, out);
        let install = out.asm.label();
        // The call steps over the handler, so it pushes the handler's address.
        out.asm.call(install);
        self.handle_exception(out);
        out.asm.bind(install);
        out.forget_all();
        out.asm.pop(Reg::Rdx);
        out.materialize(Reg::Rcx, 1);
        self.call_import(Import::AddVectoredExceptionHandler, out);
    }

    /// Returns zero for any other exception, which leaves it to Windows.
    fn handle_exception(&mut self, out: &mut Emitter) {
        out.forget_all();
        let overflow = out.asm.label();
        let other = out.asm.label();
        out.asm.load(MemoryWidth::Word, Reg::Rdx, Reg::Rcx, 0);
        out.asm.load(MemoryWidth::Bits32, Reg::Rax, Reg::Rdx, 0);
        out.asm
            .alu_immediate(Alu::Compare, Reg::Rax, EXCEPTION_STACK_OVERFLOW, 32);
        out.asm.jump_if(Condition::Equal, overflow);
        out.asm
            .alu_immediate(Alu::Compare, Reg::Rax, EXCEPTION_ACCESS_VIOLATION, 32);
        out.asm.jump_if(Condition::NotEqual, other);
        out.asm
            .load(MemoryWidth::Word, Reg::Rax, Reg::Rdx, EXCEPTION_ADDRESS);
        out.asm.load(MemoryWidth::Word, Reg::Rcx, Reg::Rcx, 8);
        out.asm
            .load(MemoryWidth::Word, Reg::Rcx, Reg::Rcx, CONTEXT_RSP);
        out.asm.alu(Alu::Subtract, Reg::Rax, Reg::Rcx, 64);
        out.asm.alu_immediate(Alu::Add, Reg::Rax, 8, 64);
        out.asm
            .shift(ShiftDirection::Right, Reg::Rax, STACK_FAULT_REACH_BITS, 64);
        out.asm.jump_if(Condition::Equal, overflow);
        out.asm.bind(other);
        out.asm.xor_self(Reg::Rax);
        out.asm.ret();
        out.asm.bind(overflow);
        self.report_overflow(out);
    }

    /// Writes that the stack overflowed and ends the program.
    fn report_overflow(&mut self, out: &mut Emitter) {
        let (first, second) = STACK_OVERFLOW_MESSAGE.split_at(8);
        for word in [second, first] {
            let word = u64::from_le_bytes(word.try_into().expect("eight bytes"));
            out.materialize(Reg::Rax, word);
            out.asm.push_reg(Reg::Rax);
        }
        // Windows called the handler with the stack aligned, so the return
        // address and the message leave it half aligned, and 56 bytes more
        // hold the room every call needs, a fifth argument and the count.
        out.asm.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
        out.asm.open_frame(7);
        out.asm.mov_sext_imm32(Reg::Rcx, STD_ERROR_HANDLE);
        self.call_import(Import::GetStdHandle, out);
        out.asm.mov_reg(Reg::Rcx, Reg::Rax, RegisterWidth::Word);
        out.asm.mov_reg(Reg::Rdx, Reg::Rsi, RegisterWidth::Word);
        let length = STACK_OVERFLOW_MESSAGE.len() - 1;
        out.materialize(Reg::R8, u64::try_from(length).expect("a short message"));
        out.asm.add3(Reg::R9, Reg::Rsp, None, 40);
        out.asm.xor_self(Reg::Rax);
        out.asm.store(MemoryWidth::Word, Reg::Rax, Reg::Rsp, 32);
        self.call_import(Import::WriteFile, out);
        // `ExitProcess` tells every library first, for which the little stack
        // left is not enough. This ends the program at once.
        out.asm.mov_sext_imm32(Reg::Rcx, CURRENT_PROCESS);
        out.materialize(Reg::Rdx, STACK_OVERFLOW_STATUS);
        self.call_import(Import::TerminateProcess, out);
    }

    /// Linux keeps the low byte of a status, where Windows keeps 32 bits.
    ///
    /// Nothing returns here, so the stack is aligned for the calls wherever
    /// it was.
    fn end_process(&mut self, out: &mut Emitter) {
        out.asm.alu_immediate(Alu::And, Reg::Rdi, 0xFF, 64);
        out.asm.alu_immediate(Alu::And, Reg::Rsp, -16, 64);
        out.asm.open_frame(4);
        if self.writes {
            let unchanged = out.asm.label();
            out.asm.load_data_address(Reg::Rcx, self.slots);
            let slot = Self::code_page_slot();
            out.asm.load(MemoryWidth::Word, Reg::Rcx, Reg::Rcx, slot);
            out.asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 64);
            out.asm.jump_if(Condition::Equal, unchanged);
            self.call_import(Import::SetConsoleOutputCP, out);
            out.asm.bind(unchanged);
        }
        out.mov_reg(Reg::Rcx, Reg::Rdi, RegisterWidth::Word);
        self.call_import(Import::ExitProcess, out);
    }
}

impl System for Windows {
    fn start(&mut self, uses: ProgramUses, out: &mut Emitter) {
        // Windows calls the program, so a return address leaves the stack
        // half aligned. The rest is the room every call needs.
        out.asm.open_frame(5);
        if uses.recursion {
            self.report_stack_overflow(out);
        }
        if self.writes {
            self.start_console(out);
        }
        out.forget_all();
    }

    fn exit(&mut self, out: &mut Emitter) {
        self.end_process(out);
    }

    fn kept(&self, id: u8) -> DataId {
        match id {
            FMA => self.fma,
            PATH => self.path,
            _ => None,
        }
        .unwrap_or_else(|| panic!("Windows keeps nothing under {id}"))
    }

    fn imports(&self) -> DataId {
        self.slots
    }
}

/// Each routine's name, in the target's Faun package or as the compiler
/// calls it, and what builds it.
pub(crate) const ROUTINES: Routines = &[
    ("write!", write),
    ("read!", read),
    ("close!", close),
    ("read_at!", read_at),
    ("write_at!", write_at),
    ("open!", open),
    ("open_with!", open_with),
    ("set_information!", set_information),
    ("size!", size),
    ("sync!", sync),
    ("read_console!", read_console),
    ("command_unit!", command_unit),
    ("copy_environment!", copy_environment),
    ("environment_unit!", environment_unit),
    ("release!", free_environment),
    ("random!", random),
    ("clock!", clock),
    ("sleep!", sleep),
    ("exit!", exit),
    (
        faun_machine::platform::FMA_AVAILABLE,
        crate::system::fma_available,
    ),
    ("grow", grow),
    ("map", grow),
];

/// Calls the function of Windows `import` with `args`.
fn call(builder: &mut Builder, import: Import, args: &[VReg]) -> VReg {
    builder.import(import.slot(), args)
}

/// The 16-bit unit at the operand's place in the command line, which
/// Windows keeps and gives the address of.
fn command_unit(builder: &mut Builder, args: &[VReg]) -> VReg {
    let line = call(builder, Import::GetCommandLineW, &[]);
    builder.load_indexed(Width::Bits16, line, args[0], 1)
}

/// The address of a new copy of the environment, or zero where there is no
/// memory for one.
fn copy_environment(builder: &mut Builder, _: &[VReg]) -> VReg {
    call(builder, Import::GetEnvironmentStringsW, &[])
}

/// The 16-bit unit at the second operand's place in the copy at the first.
fn environment_unit(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.load_indexed(Width::Bits16, args[0], args[1], 1)
}

fn free_environment(builder: &mut Builder, args: &[VReg]) -> VReg {
    call(builder, Import::FreeEnvironmentStringsW, &[args[0]])
}

/// `ProcessPrng` always fills all it is asked to.
fn random(builder: &mut Builder, args: &[VReg]) -> VReg {
    call(builder, Import::ProcessPrng, &[args[0], args[1]]);
    args[1]
}

/// Ends the program with the status it is passed, as the entry's return
/// does.
fn exit(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.exit(args[0]);
    args[0]
}

/// Commits as many new bytes as it is passed, anywhere, and returns their
/// address, or what Linux's `mmap` returns where there is no memory.
fn grow(builder: &mut Builder, args: &[VReg]) -> VReg {
    let anywhere = builder.word(0);
    let kind = builder.word(MEM_COMMIT_RESERVE);
    let protection = builder.word(PAGE_READWRITE);
    let address = call(
        builder,
        Import::VirtualAlloc,
        &[anywhere, args[0], kind, protection],
    );
    let none = builder.word(NO_MEMORY);
    builder.select(address, address, none)
}

// What a program reads and writes: files, pipes and the console, by their
// handles, and the standard streams by 0, 1 and 2.

/// `GetStdHandle` counts down from here: input, output, error.
const STD_INPUT_HANDLE: u64 = (-10i64).cast_unsigned();
/// The most a write or a read may ask for, `i32::MAX`, as both take 32
/// bits.
const MOST_BYTES: u64 = 0x7FFF_FFFF;
const ERROR_HANDLE_EOF: u64 = 38;
const FILE_BEGIN: u64 = 0;
const FILE_CURRENT: u64 = 1;
const ERROR_BROKEN_PIPE: u64 = 109;

/// The handle that `stream` is or stands for. A handle is never below four,
/// so 0, 1 and 2 can be the standard streams.
fn handle(builder: &mut Builder, stream: VReg) -> VReg {
    match builder.constant(stream) {
        Some(standard @ 0..3) => {
            let which = builder.word(STD_INPUT_HANDLE.wrapping_sub(standard));
            return call(builder, Import::GetStdHandle, &[which]);
        }
        Some(_) => return stream,
        None => {}
    }
    let streams = builder.word(3);
    let standard = builder.below(stream, streams);
    let (standard, opened) = builder.branch(standard);
    builder.enter(standard);
    let first = builder.word(STD_INPUT_HANDLE);
    let which = builder.subtract(first, stream);
    let found = call(builder, Import::GetStdHandle, &[which]);
    let standard = builder.block();
    builder.join(&[(standard, found), (opened, stream)])
}

/// What a function that answers whether it did what it was asked returns:
/// what `done` builds where it did, and what `failed` makes of the last
/// error where not.
fn answered(
    builder: &mut Builder,
    succeeded: VReg,
    done: impl FnOnce(&mut Builder) -> VReg,
    failed: impl FnOnce(&mut Builder, VReg) -> VReg,
) -> VReg {
    let succeeded = builder.low_half(succeeded);
    let (did, not) = builder.branch(succeeded);
    builder.enter(did);
    let answer = done(builder);
    let did = builder.block();
    builder.enter(not);
    let error = call(builder, Import::GetLastError, &[]);
    let error = builder.low_half(error);
    let answer_otherwise = failed(builder, error);
    let not = builder.block();
    builder.join(&[(did, answer), (not, answer_otherwise)])
}

/// The error, negated, as Linux returns one.
fn negated(builder: &mut Builder, error: VReg) -> VReg {
    builder.negate(error)
}

/// The count a function wrote at `count`, 32 bits of it.
fn counted(builder: &mut Builder) -> VReg {
    let count = builder.local(8);
    builder.load(Width::Bits32, count, 0)
}

/// Moves at most `MOST_BYTES` of the bytes asked for, and returns how many
/// moved, or the error, negated.
fn moved(builder: &mut Builder, import: Import, args: &[VReg]) -> VReg {
    let handle = handle(builder, args[0]);
    let bytes = builder.at_most(args[2], MOST_BYTES);
    let count = builder.local(8);
    let overlapped = builder.word(0);
    call(
        builder,
        import,
        &[handle, args[1], bytes, count, overlapped],
    )
}

fn write(builder: &mut Builder, args: &[VReg]) -> VReg {
    let wrote = moved(builder, Import::WriteFile, args);
    answered(builder, wrote, counted, negated)
}

fn read(builder: &mut Builder, args: &[VReg]) -> VReg {
    let read = moved(builder, Import::ReadFile, args);
    read_count(builder, read)
}

/// How many bytes a read moved. A pipe whose writers are gone has ended, as a
/// file can, and reads none.
fn read_count(builder: &mut Builder, read: VReg) -> VReg {
    answered(builder, read, counted, |builder, error| {
        let broken = builder.word(ERROR_BROKEN_PIPE);
        let broken = builder.equal(error, broken);
        let end = builder.word(ERROR_HANDLE_EOF);
        let end = builder.equal(error, end);
        let ended = builder.or(broken, end);
        let negated = builder.negate(error);
        let none = builder.word(0);
        builder.select(ended, none, negated)
    })
}

/// Moves at most `MOST_BYTES` of the bytes asked for at `place` in the file.
/// A handle that Windows reads and writes in order is moved to the end of what
/// it transfers, wherever that was.
fn moved_at(builder: &mut Builder, import: Import, args: [VReg; 3], place: VReg) -> VReg {
    let [handle, bytes, size] = args;
    let overlapped = builder.local_at(TRANSFER_BYTES, OVERLAPPED);
    for offset in [0, 8, 24] {
        let none = builder.word(0);
        builder.store(Width::Word, overlapped, offset, none);
    }
    builder.store(Width::Word, overlapped, 16, place);
    let size = builder.at_most(size, MOST_BYTES);
    let count = builder.local_at(TRANSFER_BYTES, 0);
    call(builder, import, &[handle, bytes, size, count, overlapped])
}

/// The frame of a transfer at a place: the count, where [`counted`] reads
/// it, then the `OVERLAPPED` that names the place.
const TRANSFER_BYTES: u32 = 48;
const OVERLAPPED: u32 = 16;

/// Reads at a place, and moves the file back to where its reads in order go
/// on.
fn read_at(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (file, place, room, size) = (args[0], args[1], args[2], args[3]);
    let position = builder.local(8);
    let nowhere = builder.word(0);
    let current = builder.word(FILE_CURRENT);
    call(
        builder,
        Import::SetFilePointerEx,
        &[file, nowhere, position, current],
    );
    let position = builder.local(8);
    let position = builder.load(Width::Word, position, 0);
    let read = moved_at(builder, Import::ReadFile, [file, room, size], place);
    let count = read_count(builder, read);
    let unused = builder.word(0);
    let start = builder.word(FILE_BEGIN);
    call(
        builder,
        Import::SetFilePointerEx,
        &[file, position, unused, start],
    );
    count
}

fn write_at(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (file, bytes, size, place) = (args[0], args[1], args[2], args[3]);
    let wrote = moved_at(builder, Import::WriteFile, [file, bytes, size], place);
    answered(builder, wrote, counted, negated)
}

fn close(builder: &mut Builder, args: &[VReg]) -> VReg {
    let closed = call(builder, Import::CloseHandle, &[args[0]]);
    answered(builder, closed, |builder| builder.word(0), negated)
}

/// Waits until storage has what was written to the file, and returns zero, or
/// the error, negated.
fn sync(builder: &mut Builder, args: &[VReg]) -> VReg {
    let synced = call(builder, Import::FlushFileBuffers, &[args[0]]);
    answered(builder, synced, |builder| builder.word(0), negated)
}

/// The size of the file it is passed, or the error, negated.
fn size(builder: &mut Builder, args: &[VReg]) -> VReg {
    let handle = handle(builder, args[0]);
    let size = builder.local(8);
    let found = call(builder, Import::GetFileSizeEx, &[handle, size]);
    answered(
        builder,
        found,
        |builder| {
            let size = builder.local(8);
            builder.load(Width::Word, size, 0)
        },
        negated,
    )
}

/// Reads up to as many bytes of UTF-16 typed into the console as it is
/// asked, which Windows counts in units. This is an error for anything but
/// a console.
fn read_console(builder: &mut Builder, args: &[VReg]) -> VReg {
    let handle = handle(builder, args[0]);
    let units = builder.shift_down(args[2], 1);
    let count = builder.local(8);
    let control = builder.word(0);
    let read = call(
        builder,
        Import::ReadConsoleW,
        &[handle, args[1], units, count, control],
    );
    answered(
        builder,
        read,
        |builder| {
            let units = counted(builder);
            builder.shift_up(units, 1)
        },
        negated,
    )
}

// Opening a file beneath the working directory, which `NtCreateFile` can
// be told by a handle.

const FILE_TRAVERSE_AND_LIST: u64 = 0x21;
const SHARE_ALL: u64 = 7;
const OPEN_EXISTING: u64 = 3;
/// Opening a directory needs it.
const FILE_FLAG_BACKUP_SEMANTICS: u64 = 0x0200_0000;
const FILE_ATTRIBUTE_NORMAL: u64 = 0x80;
/// `FILE_OPEN`, which creates nothing.
const ONLY_OPEN: u64 = 1;
/// `FILE_SYNCHRONOUS_IO_NONALERT` and `FILE_NON_DIRECTORY_FILE`.
const OPEN_OPTIONS: u64 = 0x60;
const OBJECT_ATTRIBUTES_BYTES: u64 = 48;
/// `OBJ_CASE_INSENSITIVE`, and `OBJ_DONT_REPARSE`, which refuses a path
/// through a link, as the link may lead out of the directory.
const OPEN_ATTRIBUTES: u64 = 0x40 | 0x1000;
/// The low half of `STATUS_ACCESS_DENIED`, negated.
const DENIED: u64 = (-0x22i64).cast_unsigned();
/// The low half of `STATUS_OBJECT_NAME_INVALID`, negated: a path longer than
/// Windows counts.
const INVALID: u64 = (-0x33i64).cast_unsigned();

/// The routine's frame: the name `.`, the handle opened, the status block,
/// the path's `UNICODE_STRING` and its `OBJECT_ATTRIBUTES`.
const DOT: u32 = 0;
const HANDLE: u32 = 8;
const STATUS_BLOCK: u32 = 16;
const UNICODE_STRING: u32 = 32;
const OBJECT_ATTRIBUTES: u32 = 48;
const FRAME_BYTES: u32 = 96;

/// What `NtCreateFile` does with a file that is there, or is not, the access
/// asked for, and its options.
#[derive(Clone, Copy)]
struct OpenHow {
    flags: VReg,
    access: VReg,
    options: VReg,
}

/// Opens the UTF-16 path beneath the working directory, with the flags as
/// how to create it and the mode as the access asked for.
fn open(builder: &mut Builder, args: &[VReg]) -> VReg {
    let options = builder.word(OPEN_OPTIONS);
    let how = OpenHow {
        flags: args[2],
        access: args[3],
        options,
    };
    open_path(builder, args[0], args[1], how)
}

/// Opens what is at the UTF-16 path beneath the working directory, with the
/// access and the options.
fn open_with(builder: &mut Builder, args: &[VReg]) -> VReg {
    let flags = builder.word(ONLY_OPEN);
    let how = OpenHow {
        flags,
        access: args[2],
        options: args[3],
    };
    open_path(builder, args[0], args[1], how)
}

/// Opens the UTF-16 path of `length` bytes. Its error is the low half of an
/// `NTSTATUS`, negated.
fn open_path(builder: &mut Builder, path: VReg, length: VReg, how: OpenHow) -> VReg {
    let most = builder.word(PATH_BYTES);
    let long = builder.below(most, length);
    let (long, fits) = builder.branch(long);
    builder.enter(long);
    let invalid = builder.word(INVALID);
    let long = builder.block();
    builder.enter(fits);
    // Windows reads UTF-16 only from an even address, and a list of bytes
    // may start at any.
    let copy = builder.kept(PATH);
    builder.copy(path, copy, length);
    let directory = open_directory(builder);
    let missing = builder.word(u64::MAX);
    let missing = builder.equal(directory, missing);
    let (missing, found) = builder.branch(missing);
    builder.enter(missing);
    let denied = builder.word(DENIED);
    let missing = builder.block();
    builder.enter(found);
    describe_path(builder, directory, length);
    let status = open_beneath(builder, how);
    call(builder, Import::CloseHandle, &[directory]);
    let handle = builder.local_at(FRAME_BYTES, HANDLE);
    let handle = builder.load(Width::Word, handle, 0);
    let opened = unless_failed(builder, status, handle);
    let found = builder.block();
    builder.join(&[(long, invalid), (missing, denied), (found, opened)])
}

/// `value`, or the low half of `status`, negated, where that is an error.
fn unless_failed(builder: &mut Builder, status: VReg, value: VReg) -> VReg {
    let status = builder.low_half(status);
    let failed = builder.shift_down(status, 31);
    let error = builder.and_by(status, 0xFFFF);
    let error = builder.negate(error);
    builder.select(failed, error, value)
}

/// Changes an open file by a structure of the class the last operand names.
/// Windows reads one only from an aligned address, and a list of bytes may
/// start at any, so it is copied to where a path would be.
fn set_information(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (file, bytes, length, class) = (args[0], args[1], args[2], args[3]);
    let copy = builder.kept(PATH);
    builder.copy(bytes, copy, length);
    let status = builder.local(16);
    let args = [file, status, copy, length, class];
    let status = call(builder, Import::NtSetInformationFile, &args);
    let none = builder.word(0);
    unless_failed(builder, status, none)
}

/// A handle of the working directory, or all ones where it cannot be had.
fn open_directory(builder: &mut Builder) -> VReg {
    let dot = builder.local_at(FRAME_BYTES, DOT);
    let name = builder.word(u64::from(b'.'));
    builder.store(Width::Word, dot, 0, name);
    let args = [
        dot,
        builder.word(FILE_TRAVERSE_AND_LIST),
        builder.word(SHARE_ALL),
        builder.word(0),
        builder.word(OPEN_EXISTING),
        builder.word(FILE_FLAG_BACKUP_SEMANTICS),
        builder.word(0),
    ];
    call(builder, Import::CreateFileW, &args)
}

/// Describes the copied path, beneath `directory`, in the frame.
fn describe_path(builder: &mut Builder, directory: VReg, length: VReg) {
    // Its length, and the most it may take, which is the same.
    let most = builder.shift_up(length, 16);
    let lengths = builder.or(length, most);
    let path = builder.local_at(FRAME_BYTES, UNICODE_STRING);
    builder.store(Width::Word, path, 0, lengths);
    let copy = builder.kept(PATH);
    builder.store(Width::Word, path, 8, copy);
    let attributes = builder.local_at(FRAME_BYTES, OBJECT_ATTRIBUTES);
    let bytes = builder.word(OBJECT_ATTRIBUTES_BYTES);
    builder.store(Width::Word, attributes, 0, bytes);
    builder.store(Width::Word, attributes, 8, directory);
    builder.store(Width::Word, attributes, 16, path);
    let how = builder.word(OPEN_ATTRIBUTES);
    builder.store(Width::Word, attributes, 24, how);
    for offset in [32, 40] {
        let none = builder.word(0);
        builder.store(Width::Word, attributes, offset, none);
    }
}

/// Opens the described path, and returns an `NTSTATUS`.
fn open_beneath(builder: &mut Builder, how: OpenHow) -> VReg {
    let OpenHow {
        flags,
        access,
        options,
    } = how;
    let handle = builder.local_at(FRAME_BYTES, HANDLE);
    let none = builder.word(0);
    builder.store(Width::Word, handle, 0, none);
    let attributes = builder.local_at(FRAME_BYTES, OBJECT_ATTRIBUTES);
    let status = builder.local_at(FRAME_BYTES, STATUS_BLOCK);
    let args = [
        handle,
        access,
        attributes,
        status,
        builder.word(0),
        builder.word(FILE_ATTRIBUTE_NORMAL),
        builder.word(SHARE_ALL),
        flags,
        options,
        builder.word(0),
        builder.word(0),
    ];
    call(builder, Import::NtCreateFile, &args)
}

// The clocks, and waiting on one.

/// Between 1601, where Windows counts from, and 1970, in its units.
const UNIX_EPOCH: u64 = 116_444_736_000_000_000;
const NANOS_PER_UNIT: u64 = 100;
const NANOS_PER_SECOND: u64 = 1_000_000_000;
const NANOS_PER_MILLI: u64 = 1_000_000;

/// The clock its operand names, by Linux's numbers, in nanoseconds: zero is
/// the time of day, counted from the Unix epoch, and any other the
/// monotonic clock.
fn clock(builder: &mut Builder, args: &[VReg]) -> VReg {
    read_clock(builder, args[0])
}

fn read_clock(builder: &mut Builder, clock: VReg) -> VReg {
    // The standard names its clock by a constant, so one is all most calls
    // read_clock.
    match builder.constant(clock) {
        Some(0) => return wall_clock(builder),
        Some(_) => return monotonic_clock(builder),
        None => {}
    }
    let (monotonic, wall) = builder.branch(clock);
    builder.enter(monotonic);
    let ticks = monotonic_clock(builder);
    let monotonic = builder.block();
    builder.enter(wall);
    let since_epoch = wall_clock(builder);
    let wall = builder.block();
    builder.join(&[(monotonic, ticks), (wall, since_epoch)])
}

fn wall_clock(builder: &mut Builder) -> VReg {
    let time = builder.local(8);
    call(builder, Import::GetSystemTimePreciseAsFileTime, &[time]);
    let time = builder.local(8);
    let units = builder.load(Width::Word, time, 0);
    let epoch = builder.word(UNIX_EPOCH);
    let units = builder.subtract(units, epoch);
    builder.multiply_by(units, NANOS_PER_UNIT)
}

/// The performance counter over its frequency. Whole seconds and the rest
/// are computed apart, so that nothing overflows.
fn monotonic_clock(builder: &mut Builder) -> VReg {
    let frequency = builder.local_at(16, 0);
    call(builder, Import::QueryPerformanceFrequency, &[frequency]);
    let count = builder.local_at(16, 8);
    call(builder, Import::QueryPerformanceCounter, &[count]);
    let read_clock = builder.local(16);
    let frequency = builder.load(Width::Word, read_clock, 0);
    let count = builder.load(Width::Word, read_clock, 8);
    let seconds = builder.divide(count, frequency);
    let whole = builder.multiply(seconds, frequency);
    let rest = builder.subtract(count, whole);
    let rest = builder.multiply_by(rest, NANOS_PER_SECOND);
    let rest = builder.divide(rest, frequency);
    let seconds = builder.multiply_by(seconds, NANOS_PER_SECOND);
    builder.add(seconds, rest)
}

/// Windows sleeps for whole milliseconds and may wake early, so this asks
/// again until the clock reads the deadline, and then answers zero.
fn sleep(builder: &mut Builder, args: &[VReg]) -> VReg {
    let (clock, deadline) = (args[0], args[1]);
    let (again, _) = builder.repeat(&[]);
    let now = read_clock(builder, clock);
    let early = builder.below(now, deadline);
    let (early, done) = builder.branch(early);
    builder.enter(early);
    let left = builder.subtract(deadline, now);
    let milli = builder.word(NANOS_PER_MILLI);
    let millis = builder.divide(left, milli);
    // Rounding up by one never wakes it before the deadline.
    let one = builder.word(1);
    let millis = builder.add(millis, one);
    let millis = builder.at_most(millis, i32::MAX.cast_unsigned().into());
    call(builder, Import::Sleep, &[millis]);
    builder.jump(again, &[]);
    builder.enter(done);
    builder.word(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn routines_match_declarations() {
        let names = ROUTINES.iter().map(|&(name, _)| name);
        faun_driver::test_support::check_routines(&crate::X86_64_WINDOWS, names);
    }
}
