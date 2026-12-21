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

mod clocks;
mod files;
mod streams;

use crate::{
    Alu, Builder, Condition, Emitter, FMA, MemoryWidth, ProgramUses, Raw, Reg, RegisterWidth,
    Routines, Selection, ShiftDirection, System, VReg,
};
use faun_machine::ir::{DataId, Program, Width};

use crate::windows::import::Import;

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
        Import::ALL.into_iter().filter(called)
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
    ("write!", streams::write),
    ("read!", streams::read),
    ("close!", streams::close),
    ("open!", files::open),
    ("size!", streams::size),
    ("read_console!", streams::read_console),
    ("command_unit!", command_unit),
    ("random!", random),
    ("clock!", clocks::clock),
    ("sleep!", clocks::sleep),
    ("exit!", exit),
    (faun_machine::platform::FMA_AVAILABLE, crate::fma_available),
    ("grow", grow),
    ("map", grow),
];

/// What builds the routine called `name`.
pub(crate) fn find(name: &str) -> Option<crate::Body> {
    ROUTINES
        .iter()
        .find(|&&(routine, _)| routine == name)
        .map(|&(_, body)| body)
}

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn routines_match_declarations() {
        let names = ROUTINES.iter().map(|&(name, _)| name);
        faun_driver::test_support::check_routines(&crate::X86_64_WINDOWS, names);
    }
}
