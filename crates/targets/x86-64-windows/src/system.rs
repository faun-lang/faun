//! What Windows does for a program: how it starts, the functions that do what
//! it asks and how it ends.
//!
//! Windows has system calls too, but their numbers change with each version,
//! so a program calls the functions of Windows's own libraries. Each operation
//! is a routine here that makes such a call with the registers [`System`]
//! promises to keep.

use faun_core::ir::DataId;
use faun_core::targets::code::Label;
use faun_x86_64::{
    Alu, Condition, Emitter, MemoryWidth, Operation, ProgramUses, Reg, RegisterWidth,
    ShiftDirection, System,
};

use crate::import::Import;

/// A routine's frame, as offsets from `rsp`. A call to Windows takes its first
/// four arguments in `rcx`, `rdx`, `r8` and `r9`, and the rest, at most seven,
/// above room for those four.
const FIFTH_ARGUMENT: i32 = 32;
const HANDLE: i32 = 96;
const COUNT: i32 = HANDLE;
const UNITS: i32 = 104;
const FREQUENCY: i32 = 104;
const DEADLINE: i32 = 112;
const KEPT_RDI: i32 = 120;
const STATUS_BLOCK: i32 = 104;
const UNICODE_STRING: i32 = 120;
const OBJECT_ATTRIBUTES: i32 = 136;
const OPEN_STATUS: i32 = 184;
const DOT: i32 = 192;
const KEPT: i32 = 200;
const FRAME_WORDS: u32 = 36;
/// What a call to Windows may change and a system call of Linux keeps.
const KEPT_REGISTERS: [Reg; 10] = [
    Reg::Rdx,
    Reg::R8,
    Reg::R9,
    Reg::R10,
    Reg::Xmm0,
    Reg::Xmm1,
    Reg::Xmm2,
    Reg::Xmm3,
    Reg::Xmm4,
    Reg::Xmm5,
];
const KEPT_RDX: i32 = KEPT;
/// What `OpenAt` pushes, above a routine's return address and `rbp`.
const OPEN_LENGTH: i32 = 16;
const OPEN_FLAGS: i32 = 24;
const OPEN_MODE: i32 = 32;

/// `GetStdHandle` counts down from here: input, output, error.
const STD_INPUT_HANDLE: i32 = -10;
/// The most a write or a read may ask for, as both take 32 bits.
const MOST_BYTES: i32 = i32::MAX;
const ERROR_HANDLE_EOF: i32 = 38;
const ERROR_BROKEN_PIPE: i32 = 109;

const FILE_TRAVERSE_AND_LIST: u64 = 0x21;
const SHARE_ALL: u64 = 7;
const OPEN_EXISTING: u64 = 3;
/// Opening a directory needs it.
const FILE_FLAG_BACKUP_SEMANTICS: u64 = 0x0200_0000;
const FILE_ATTRIBUTE_NORMAL: u64 = 0x80;
/// `FILE_SYNCHRONOUS_IO_NONALERT` and `FILE_NON_DIRECTORY_FILE`.
const OPEN_OPTIONS: u64 = 0x60;
const OBJECT_ATTRIBUTES_BYTES: u64 = 48;
/// `OBJ_CASE_INSENSITIVE`, and `OBJ_DONT_REPARSE`, which refuses a path
/// through a link, as the link may lead out of the directory.
const OPEN_ATTRIBUTES: u64 = 0x40 | 0x1000;
/// The low half of `STATUS_ACCESS_DENIED`.
const DENIED: i32 = 0x22;

const MEM_COMMIT_RESERVE: u64 = 0x3000;
const PAGE_READWRITE: u64 = 4;
/// What a failed `mmap` of Linux returns.
const NO_MEMORY: i32 = -12;

/// Between 1601, where Windows counts from, and 1970, in its units.
const UNIX_EPOCH: u64 = 116_444_736_000_000_000;
const NANOS_PER_UNIT: u64 = 100;
const NANOS_PER_SECOND: u64 = 1_000_000_000;
const NANOS_PER_MILLI: u64 = 1_000_000;

const UTF8_CODE_PAGE: u64 = 65001;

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
const CURRENT_PROCESS: i32 = -1;

/// What [`System::number`] gives each routine only Windows has.
const COMMAND_LINE: u64 = 0;
const READ_CONSOLE: u64 = 1;
const FILE_SIZE: u64 = 2;
const DUPLICATE: u64 = 3;
const DUPLICATE_SAME_ACCESS: u64 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Routine {
    Write,
    Read,
    Close,
    Open,
    Random,
    Clock,
    Sleep,
    Grow,
    CommandLine,
    ReadConsole,
    FileSize,
    Duplicate,
    Exit,
}

struct Used {
    routine: Routine,
    label: Label,
}

pub(crate) struct Windows {
    /// A slot for each [`Import`], then the console's own code page.
    slots: DataId,
    imports: Vec<Import>,
    routines: Vec<Used>,
    changes_console: bool,
}

impl Windows {
    pub(crate) const fn new(slots: DataId) -> Self {
        Self {
            slots,
            imports: Vec::new(),
            routines: Vec::new(),
            changes_console: false,
        }
    }

    /// What the code written so far calls.
    pub(crate) fn imports(&self) -> impl Iterator<Item = Import> + '_ {
        let called = |import: &Import| self.imports.contains(import);
        Import::ALL.into_iter().filter(called)
    }

    /// Calls a function of Windows, with the stack aligned and its arguments
    /// where it reads them.
    fn call_import(&mut self, import: Import, out: &mut Emitter) {
        if !self.imports.contains(&import) {
            self.imports.push(import);
        }
        let slot = i32::try_from(import.slot()).expect("a small table");
        out.asm.load_data_address(Reg::Rax, self.slots);
        out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rax, slot);
        out.asm.call_register(Reg::Rax);
        out.forget_all();
    }

    fn call(&mut self, routine: Routine, out: &mut Emitter) {
        let label = self.label(routine, out);
        out.asm.call(label);
        out.forget_all();
    }

    fn label(&mut self, routine: Routine, out: &mut Emitter) -> Label {
        if let Some(used) = self.routines.iter().find(|used| used.routine == routine) {
            return used.label;
        }
        let label = out.asm.label();
        self.routines.push(Used { routine, label });
        label
    }

    /// Where [`Self::slots`] keeps the console's own code page.
    fn code_page_slot() -> i32 {
        i32::try_from(Import::SLOTS_BYTES).expect("a small table")
    }

    /// A console shows a program's UTF-8 as text only in this code page. The
    /// end of the program puts back the one it had.
    fn start_console(&mut self, out: &mut Emitter) {
        self.changes_console = true;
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
        let (first, second) = STACK_OVERFLOW_MESSAGE.split_at(8);
        for word in [second, first] {
            let word = u64::from_le_bytes(word.try_into().expect("eight bytes"));
            out.materialize(Reg::Rax, word);
            out.asm.push_reg(Reg::Rax);
        }
        out.asm.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
        out.materialize(Reg::Rdi, 2);
        let length = STACK_OVERFLOW_MESSAGE.len() - 1;
        out.materialize(Reg::Rdx, u64::try_from(length).expect("a short message"));
        self.call(Routine::Write, out);
        // `ExitProcess` tells every library first, for which the little stack
        // left is not enough. This ends the program at once.
        out.asm.open_frame(5);
        out.asm.mov_sext_imm32(Reg::Rcx, CURRENT_PROCESS);
        out.materialize(Reg::Rdx, STACK_OVERFLOW_STATUS);
        self.call_import(Import::TerminateProcess, out);
    }

    fn write_routine(&mut self, routine: Routine, out: &mut Emitter) {
        match routine {
            Routine::Write => self.move_bytes(Import::WriteFile, out),
            Routine::Read => self.move_bytes(Import::ReadFile, out),
            Routine::Close => self.close(out),
            Routine::Open => self.open(out),
            Routine::Random => {
                out.mov_reg(Reg::Rcx, Reg::Rdi, RegisterWidth::Word);
                out.mov_reg(Reg::Rdx, Reg::Rsi, RegisterWidth::Word);
                self.call_import(Import::ProcessPrng, out);
                out.mov_reg(Reg::Rax, Reg::Rsi, RegisterWidth::Word);
            }
            Routine::Clock => self.clock(out),
            Routine::Sleep => self.sleep(out),
            Routine::Grow => {
                out.mov_reg(Reg::Rdx, Reg::Rsi, RegisterWidth::Word);
                out.materialize(Reg::Rcx, 0);
                out.materialize(Reg::R8, MEM_COMMIT_RESERVE);
                out.materialize(Reg::R9, PAGE_READWRITE);
                self.call_import(Import::VirtualAlloc, out);
                let got = out.asm.label();
                out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
                out.asm.jump_if(Condition::NotEqual, got);
                out.asm.mov_sext_imm32(Reg::Rax, NO_MEMORY);
                out.asm.bind(got);
            }
            Routine::CommandLine => self.call_import(Import::GetCommandLineW, out),
            Routine::ReadConsole => self.read_console(out),
            Routine::FileSize => self.file_size(out),
            Routine::Duplicate => self.duplicate(out),
            Routine::Exit => self.end_process(out),
        }
    }

    /// Leaves in `rcx` the handle that `rdi` is or stands for. A handle is
    /// never below four, so 0, 1 and 2 can be the standard streams.
    fn load_handle(&mut self, out: &mut Emitter) {
        let found = out.asm.label();
        out.mov_reg(Reg::Rcx, Reg::Rdi, RegisterWidth::Word);
        out.asm.alu_immediate(Alu::Compare, Reg::Rdi, 3, 64);
        out.asm.jump_if(Condition::NotBelow, found);
        out.asm.mov_sext_imm32(Reg::Rcx, STD_INPUT_HANDLE);
        out.asm.alu(Alu::Subtract, Reg::Rcx, Reg::Rdi, 64);
        self.call_import(Import::GetStdHandle, out);
        out.mov_reg(Reg::Rcx, Reg::Rax, RegisterWidth::Word);
        out.asm.bind(found);
        out.forget_all();
    }

    fn move_bytes(&mut self, import: Import, out: &mut Emitter) {
        self.load_handle(out);
        out.mov_reg(Reg::Rdx, Reg::Rsi, RegisterWidth::Word);
        out.asm.load(MemoryWidth::Word, Reg::R8, Reg::Rsp, KEPT_RDX);
        let fits = out.asm.label();
        out.asm.alu_immediate(Alu::Compare, Reg::R8, MOST_BYTES, 64);
        out.asm.jump_if(Condition::NotAbove, fits);
        out.asm.mov_sext_imm32(Reg::R8, MOST_BYTES);
        out.asm.bind(fits);
        out.asm.add3(Reg::R9, Reg::Rsp, None, COUNT);
        out.asm.xor_self(Reg::Rax);
        out.asm.store(MemoryWidth::Word, Reg::Rax, Reg::Rsp, COUNT);
        store_argument(out, 5, Reg::Rax);
        self.call_import(import, out);
        let failed = out.asm.label();
        let done = out.asm.label();
        out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
        out.asm.jump_if(Condition::Equal, failed);
        out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rsp, COUNT);
        out.asm.jump(done);
        out.asm.bind(failed);
        self.load_error(out);
        if import == Import::ReadFile {
            // A pipe whose writers are gone has ended, as a file can.
            let ended = out.asm.label();
            for error in [ERROR_BROKEN_PIPE, ERROR_HANDLE_EOF] {
                out.asm.alu_immediate(Alu::Compare, Reg::Rax, -error, 64);
                out.asm.jump_if(Condition::Equal, ended);
            }
            out.asm.jump(done);
            out.asm.bind(ended);
            out.asm.xor_self(Reg::Rax);
        }
        out.asm.bind(done);
    }

    /// Reads up to `rdx` bytes of UTF-16 typed into the console `rdi` into
    /// `rsi`. Windows counts in units. This is an error for anything else.
    fn read_console(&mut self, out: &mut Emitter) {
        out.asm.load(MemoryWidth::Word, Reg::R8, Reg::Rsp, KEPT_RDX);
        out.asm.shift(ShiftDirection::Right, Reg::R8, 1, 64);
        out.asm.store(MemoryWidth::Word, Reg::R8, Reg::Rsp, UNITS);
        self.load_handle(out);
        out.mov_reg(Reg::Rdx, Reg::Rsi, RegisterWidth::Word);
        out.asm.load(MemoryWidth::Word, Reg::R8, Reg::Rsp, UNITS);
        out.asm.add3(Reg::R9, Reg::Rsp, None, COUNT);
        out.asm.xor_self(Reg::Rax);
        out.asm.store(MemoryWidth::Word, Reg::Rax, Reg::Rsp, COUNT);
        store_argument(out, 5, Reg::Rax);
        self.call_import(Import::ReadConsoleW, out);
        let failed = out.asm.label();
        let done = out.asm.label();
        out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
        out.asm.jump_if(Condition::Equal, failed);
        out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rsp, COUNT);
        out.asm.shift(ShiftDirection::Left, Reg::Rax, 1, 64);
        out.asm.jump(done);
        out.asm.bind(failed);
        self.load_error(out);
        out.asm.bind(done);
    }

    /// Returns the size of the file `rdi` is, or the error, negated.
    fn file_size(&mut self, out: &mut Emitter) {
        self.load_handle(out);
        out.asm.add3(Reg::Rdx, Reg::Rsp, None, HANDLE);
        self.call_import(Import::GetFileSizeEx, out);
        let failed = out.asm.label();
        let done = out.asm.label();
        out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
        out.asm.jump_if(Condition::Equal, failed);
        out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rsp, HANDLE);
        out.asm.jump(done);
        out.asm.bind(failed);
        self.load_error(out);
        out.asm.bind(done);
    }

    /// Returns a handle of this process's own for the stream `rdi` is, or the
    /// error, negated.
    fn duplicate(&mut self, out: &mut Emitter) {
        self.load_handle(out);
        out.mov_reg(Reg::Rdx, Reg::Rcx, RegisterWidth::Word);
        out.asm.mov_sext_imm32(Reg::Rcx, CURRENT_PROCESS);
        out.asm.mov_sext_imm32(Reg::R8, CURRENT_PROCESS);
        out.asm.add3(Reg::R9, Reg::Rsp, None, HANDLE);
        out.forget_all();
        for (at, value) in [(5, 0), (6, 0), (7, DUPLICATE_SAME_ACCESS)] {
            store_constant_argument(out, at, value);
        }
        self.call_import(Import::DuplicateHandle, out);
        let failed = out.asm.label();
        let done = out.asm.label();
        out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
        out.asm.jump_if(Condition::Equal, failed);
        out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rsp, HANDLE);
        out.asm.jump(done);
        out.asm.bind(failed);
        self.load_error(out);
        out.asm.bind(done);
    }

    /// Leaves the last error in `rax`, negated.
    fn load_error(&mut self, out: &mut Emitter) {
        self.call_import(Import::GetLastError, out);
        out.asm.mov_reg(Reg::Rcx, Reg::Rax, RegisterWidth::Low32);
        out.asm.xor_self(Reg::Rax);
        out.asm.alu(Alu::Subtract, Reg::Rax, Reg::Rcx, 64);
        out.forget_all();
    }

    fn close(&mut self, out: &mut Emitter) {
        out.mov_reg(Reg::Rcx, Reg::Rdi, RegisterWidth::Word);
        self.call_import(Import::CloseHandle, out);
        let failed = out.asm.label();
        let done = out.asm.label();
        out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 32);
        out.asm.jump_if(Condition::Equal, failed);
        out.asm.xor_self(Reg::Rax);
        out.asm.jump(done);
        out.asm.bind(failed);
        self.load_error(out);
        out.asm.bind(done);
    }

    /// Opens a UTF-16 path beneath the working directory, which `NtCreateFile`
    /// can be told by a handle. Its error is the low half of an `NTSTATUS`.
    fn open(&mut self, out: &mut Emitter) {
        let done = out.asm.label();
        align_path(out);
        self.open_directory(out, done);
        self.open_beneath(out);
        out.asm
            .store(MemoryWidth::Word, Reg::Rax, Reg::Rsp, OPEN_STATUS);
        out.mov_reg(Reg::Rcx, Reg::Rdi, RegisterWidth::Word);
        self.call_import(Import::CloseHandle, out);
        let opened = out.asm.label();
        out.asm
            .load(MemoryWidth::Word, Reg::Rcx, Reg::Rsp, OPEN_STATUS);
        out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rsp, HANDLE);
        out.asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 32);
        out.asm.jump_if(Condition::NotSign, opened);
        out.asm.alu_immediate(Alu::And, Reg::Rcx, 0xFFFF, 64);
        out.asm.xor_self(Reg::Rax);
        out.asm.alu(Alu::Subtract, Reg::Rax, Reg::Rcx, 64);
        out.asm.bind(opened);
        out.asm.bind(done);
    }

    /// Leaves the working directory's handle in `rdi`, or `failed` with an
    /// error in `rax`.
    fn open_directory(&mut self, out: &mut Emitter, failed: Label) {
        out.materialize(Reg::Rax, u64::from(b'.'));
        out.asm.store(MemoryWidth::Word, Reg::Rax, Reg::Rsp, DOT);
        out.asm.add3(Reg::Rcx, Reg::Rsp, None, DOT);
        out.materialize(Reg::Rdx, FILE_TRAVERSE_AND_LIST);
        out.materialize(Reg::R8, SHARE_ALL);
        out.materialize(Reg::R9, 0);
        for (at, value) in [(5, OPEN_EXISTING), (6, FILE_FLAG_BACKUP_SEMANTICS), (7, 0)] {
            store_constant_argument(out, at, value);
        }
        self.call_import(Import::CreateFileW, out);
        let opened = out.asm.label();
        out.mov_reg(Reg::Rdi, Reg::Rax, RegisterWidth::Word);
        out.asm.alu_immediate(Alu::Compare, Reg::Rax, -1, 64);
        out.asm.jump_if(Condition::NotEqual, opened);
        out.asm.mov_sext_imm32(Reg::Rax, -DENIED);
        out.asm.jump(failed);
        out.asm.bind(opened);
        out.forget_all();
    }

    /// Opens the path beneath `rdi`, leaving an `NTSTATUS` in `rax`.
    fn open_beneath(&mut self, out: &mut Emitter) {
        describe_path(out);
        out.asm.add3(Reg::Rcx, Reg::Rsp, None, HANDLE);
        out.asm
            .load(MemoryWidth::Word, Reg::Rdx, Reg::Rbp, OPEN_MODE);
        out.asm.add3(Reg::R8, Reg::Rsp, None, OBJECT_ATTRIBUTES);
        out.asm.add3(Reg::R9, Reg::Rsp, None, STATUS_BLOCK);
        out.forget_all();
        for (at, value) in [
            (5, 0),
            (6, FILE_ATTRIBUTE_NORMAL),
            (7, SHARE_ALL),
            (9, OPEN_OPTIONS),
            (10, 0),
            (11, 0),
        ] {
            store_constant_argument(out, at, value);
        }
        out.asm
            .load(MemoryWidth::Word, Reg::Rax, Reg::Rbp, OPEN_FLAGS);
        out.forget(Reg::Rax);
        store_argument(out, 8, Reg::Rax);
        self.call_import(Import::NtCreateFile, out);
    }

    /// The clock `rdi`, by Linux's numbers: zero is the time of day.
    fn clock(&mut self, out: &mut Emitter) {
        let monotonic = out.asm.label();
        let done = out.asm.label();
        out.asm.alu(Alu::Test, Reg::Rdi, Reg::Rdi, 64);
        out.asm.jump_if(Condition::NotEqual, monotonic);
        out.asm.add3(Reg::Rcx, Reg::Rsp, None, COUNT);
        self.call_import(Import::GetSystemTimePreciseAsFileTime, out);
        out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rsp, COUNT);
        out.materialize(Reg::Rcx, UNIX_EPOCH);
        out.asm.alu(Alu::Subtract, Reg::Rax, Reg::Rcx, 64);
        out.materialize(Reg::Rcx, NANOS_PER_UNIT);
        out.asm.multiply(Reg::Rax, Reg::Rcx);
        out.asm.jump(done);
        out.asm.bind(monotonic);
        out.asm.add3(Reg::Rcx, Reg::Rsp, None, FREQUENCY);
        self.call_import(Import::QueryPerformanceFrequency, out);
        out.asm.add3(Reg::Rcx, Reg::Rsp, None, COUNT);
        self.call_import(Import::QueryPerformanceCounter, out);
        // The product takes two words, and the quotient is nanoseconds, which
        // fit one for five centuries.
        out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rsp, COUNT);
        out.materialize(Reg::Rcx, NANOS_PER_SECOND);
        out.asm.multiply_wide();
        out.asm
            .load(MemoryWidth::Word, Reg::Rcx, Reg::Rsp, FREQUENCY);
        out.asm.divide(RegisterWidth::Word);
        out.asm.bind(done);
        out.forget_all();
    }

    /// Windows sleeps for whole milliseconds and may wake early, so this asks
    /// again until the clock `rdi` reads the deadline in `rax`.
    fn sleep(&mut self, out: &mut Emitter) {
        out.asm
            .store(MemoryWidth::Word, Reg::Rax, Reg::Rsp, DEADLINE);
        out.asm
            .store(MemoryWidth::Word, Reg::Rdi, Reg::Rsp, KEPT_RDI);
        let again = out.asm.label();
        let done = out.asm.label();
        out.asm.bind(again);
        out.forget_all();
        self.call(Routine::Clock, out);
        out.asm
            .load(MemoryWidth::Word, Reg::Rdx, Reg::Rsp, DEADLINE);
        out.asm.alu(Alu::Compare, Reg::Rax, Reg::Rdx, 64);
        out.asm.jump_if(Condition::NotBelow, done);
        out.asm.alu(Alu::Subtract, Reg::Rdx, Reg::Rax, 64);
        out.mov_reg(Reg::Rax, Reg::Rdx, RegisterWidth::Word);
        out.asm.xor_self(Reg::Rdx);
        out.forget_all();
        out.materialize(Reg::Rcx, NANOS_PER_MILLI);
        out.asm.divide(RegisterWidth::Word);
        // Rounding up by one never wakes it before the deadline.
        out.asm.alu_immediate(Alu::Add, Reg::Rax, 1, 64);
        let fits = out.asm.label();
        out.mov_reg(Reg::Rcx, Reg::Rax, RegisterWidth::Word);
        out.asm.alu_immediate(Alu::Compare, Reg::Rcx, i32::MAX, 64);
        out.asm.jump_if(Condition::NotAbove, fits);
        out.asm.mov_sext_imm32(Reg::Rcx, i32::MAX);
        out.asm.bind(fits);
        self.call_import(Import::Sleep, out);
        out.asm
            .load(MemoryWidth::Word, Reg::Rdi, Reg::Rsp, KEPT_RDI);
        out.asm.jump(again);
        out.asm.bind(done);
        out.asm
            .load(MemoryWidth::Word, Reg::Rdi, Reg::Rsp, KEPT_RDI);
        out.asm.xor_self(Reg::Rax);
        out.forget_all();
    }

    /// Linux keeps the low byte of a status, where Windows keeps 32 bits.
    fn end_process(&mut self, out: &mut Emitter) {
        out.asm.alu_immediate(Alu::And, Reg::Rdi, 0xFF, 64);
        if self.changes_console {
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

pub(crate) fn number(routine: &str) -> Option<u64> {
    match routine {
        "command_line" => Some(COMMAND_LINE),
        "read_console!" => Some(READ_CONSOLE),
        "size!" => Some(FILE_SIZE),
        "duplicate!" => Some(DUPLICATE),
        _ => None,
    }
}

impl System for Windows {
    fn number(&self, routine: &str) -> Option<u64> {
        number(routine)
    }

    fn start(&mut self, uses: ProgramUses, out: &mut Emitter) {
        // Windows calls the program, so a return address leaves the stack
        // half aligned. The rest is the room every call needs.
        out.asm.open_frame(5);
        if uses.recursion {
            self.report_stack_overflow(out);
        }
        if uses.writes {
            self.start_console(out);
        }
        out.forget_all();
    }

    fn perform(&mut self, operation: Operation, out: &mut Emitter) {
        match operation {
            Operation::WriteFd => self.call(Routine::Write, out),
            Operation::ReadFd => self.call(Routine::Read, out),
            Operation::CloseFd => self.call(Routine::Close, out),
            Operation::OpenAt {
                length,
                flags,
                mode,
            } => {
                for operand in [mode, flags, length] {
                    out.asm.push_reg(operand);
                }
                self.call(Routine::Open, out);
                for _ in 0..3 {
                    out.asm.pop(Reg::Rcx);
                }
            }
            Operation::Random => self.call(Routine::Random, out),
            Operation::Clock => self.call(Routine::Clock, out),
            Operation::Sleep => self.call(Routine::Sleep, out),
            Operation::Grow => self.call(Routine::Grow, out),
            Operation::Numbered(COMMAND_LINE) => self.call(Routine::CommandLine, out),
            Operation::Numbered(READ_CONSOLE) => self.call(Routine::ReadConsole, out),
            Operation::Numbered(FILE_SIZE) => self.call(Routine::FileSize, out),
            Operation::Numbered(DUPLICATE) => self.call(Routine::Duplicate, out),
            Operation::EpollWait | Operation::Numbered(_) => {
                unreachable!("Windows provides no {operation:?}")
            }
        }
    }

    fn exit(&mut self, out: &mut Emitter) {
        let label = self.label(Routine::Exit, out);
        out.asm.call(label);
    }

    fn finish(&mut self, out: &mut Emitter) {
        // Writing a routine may call another, which then joins the list.
        let mut at = 0;
        while let Some(&Used { routine, label }) = self.routines.get(at) {
            out.asm.bind(label);
            out.forget_all();
            enter(out, routine);
            self.write_routine(routine, out);
            leave(out);
            at += 1;
        }
    }
}

/// Opens an aligned frame and keeps what a call to Windows may change. One
/// that opens a file has room for the path above it.
fn enter(out: &mut Emitter, routine: Routine) {
    out.asm.push_reg(Reg::Rbp);
    out.asm.mov_reg(Reg::Rbp, Reg::Rsp, RegisterWidth::Word);
    if routine == Routine::Open {
        out.asm
            .load(MemoryWidth::Word, Reg::Rax, Reg::Rbp, OPEN_LENGTH);
        out.asm.alu_immediate(Alu::Add, Reg::Rax, 7, 64);
        out.asm.alu_immediate(Alu::And, Reg::Rax, -8, 64);
        out.asm.alu(Alu::Subtract, Reg::Rsp, Reg::Rax, 64);
        out.asm.mov_reg(Reg::Rdi, Reg::Rsp, RegisterWidth::Word);
    }
    out.asm.open_frame(FRAME_WORDS);
    out.asm.alu_immediate(Alu::And, Reg::Rsp, -16, 64);
    for (at, register) in (KEPT..).step_by(8).zip(KEPT_REGISTERS) {
        out.asm.store(MemoryWidth::Word, register, Reg::Rsp, at);
    }
}

fn leave(out: &mut Emitter) {
    for (at, register) in (KEPT..).step_by(8).zip(KEPT_REGISTERS) {
        out.asm.load(MemoryWidth::Word, register, Reg::Rsp, at);
    }
    out.asm.mov_reg(Reg::Rsp, Reg::Rbp, RegisterWidth::Word);
    out.asm.pop(Reg::Rbp);
    out.asm.ret();
    out.forget_all();
}

/// Describes the path to open, beneath the directory `rdi`, in the frame.
fn describe_path(out: &mut Emitter) {
    out.asm
        .load(MemoryWidth::Word, Reg::Rax, Reg::Rbp, OPEN_LENGTH);
    out.mov_reg(Reg::Rcx, Reg::Rax, RegisterWidth::Word);
    out.asm.shift(ShiftDirection::Left, Reg::Rcx, 16, 64);
    out.asm.alu(Alu::Or, Reg::Rax, Reg::Rcx, 64);
    out.forget_all();
    let word = |out: &mut Emitter, source: Reg, at: i32| {
        out.asm.store(MemoryWidth::Word, source, Reg::Rsp, at);
    };
    word(out, Reg::Rax, UNICODE_STRING);
    out.materialize(Reg::Rax, OBJECT_ATTRIBUTES_BYTES);
    word(out, Reg::Rax, OBJECT_ATTRIBUTES);
    word(out, Reg::Rdi, OBJECT_ATTRIBUTES + 8);
    out.asm.add3(Reg::Rax, Reg::Rsp, None, UNICODE_STRING);
    out.forget(Reg::Rax);
    word(out, Reg::Rax, OBJECT_ATTRIBUTES + 16);
    out.materialize(Reg::Rax, OPEN_ATTRIBUTES);
    word(out, Reg::Rax, OBJECT_ATTRIBUTES + 24);
    out.materialize(Reg::Rax, 0);
    word(out, Reg::Rax, OBJECT_ATTRIBUTES + 32);
    word(out, Reg::Rax, OBJECT_ATTRIBUTES + 40);
    word(out, Reg::Rax, HANDLE);
}

/// Copies the path at `rsi` to `rdi`, as Windows reads UTF-16 only from an
/// even address and a list of bytes may start at any.
fn align_path(out: &mut Emitter) {
    out.asm
        .store(MemoryWidth::Word, Reg::Rdi, Reg::Rsp, UNICODE_STRING + 8);
    out.asm
        .load(MemoryWidth::Word, Reg::Rcx, Reg::Rbp, OPEN_LENGTH);
    let copy = out.asm.label();
    let done = out.asm.label();
    out.asm.bind(copy);
    out.asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 64);
    out.asm.jump_if(Condition::Equal, done);
    out.asm.alu_immediate(Alu::Subtract, Reg::Rcx, 1, 64);
    out.asm.add3(Reg::Rdx, Reg::Rsi, Some(Reg::Rcx), 0);
    out.asm.load(MemoryWidth::Byte, Reg::Rax, Reg::Rdx, 0);
    out.asm.add3(Reg::Rdx, Reg::Rdi, Some(Reg::Rcx), 0);
    out.asm.store(MemoryWidth::Byte, Reg::Rax, Reg::Rdx, 0);
    out.asm.jump(copy);
    out.asm.bind(done);
    out.forget_all();
}

/// `at` counts from one, and is past the four that registers carry.
fn store_argument(out: &mut Emitter, at: i32, source: Reg) {
    let offset = FIFTH_ARGUMENT + (at - 5) * 8;
    out.asm.store(MemoryWidth::Word, source, Reg::Rsp, offset);
}

fn store_constant_argument(out: &mut Emitter, at: i32, value: u64) {
    out.materialize(Reg::Rax, value);
    store_argument(out, at, Reg::Rax);
}
