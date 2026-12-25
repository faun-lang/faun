//! Finds the `clock_gettime` that Linux puts in each program's memory (the
//! vDSO). Calling it is faster than a system call, since it doesn't enter the
//! kernel.

use crate::machine::Assembler;
use crate::machine::{Address, Alu, Condition, MemoryWidth, Reg, RegisterWidth, ShiftDirection};
use faun_machine::ir::DataId;
use faun_machine::targets::code::Label;

const WORD: MemoryWidth = MemoryWidth::Word;
const AT_SYSINFO_EHDR: i32 = 33;
const ELF_PHOFF: i32 = 0x20;
const ELF_PHNUM: i32 = 0x38;
const PHDR_BYTES: i32 = 56;
const PT_LOAD: i32 = 1;
const PT_DYNAMIC: i32 = 2;
const PHDR_OFFSET: i32 = 8;
const PHDR_VADDR: i32 = 16;
const DT_HASH: i32 = 4;
const DT_STRTAB: i32 = 5;
const DT_SYMTAB: i32 = 6;
const SYM_BYTES: i32 = 24;
const SYM_SHNDX: i32 = 6;
const SYM_VALUE: i32 = 8;
/// The name without its final zero byte.
const VDSO_CLOCK_GETTIME: &[u8; 20] = b"__vdso_clock_gettime";

/// Writes code that stores the function's address at `slot`, if it finds it.
///
/// This has to run while `rsp` still points to the argument count that Linux
/// left there. It may overwrite any register.
pub(crate) fn find_vdso_clock(asm: &mut Assembler, slot: DataId) {
    let done = asm.label();
    // The stack holds the argument count, the arguments, a zero, the
    // environment, a zero and then the auxiliary vector.
    asm.load(WORD, Reg::Rax, Address::at(Reg::Rsp, 0));
    asm.shift(ShiftDirection::Left, Reg::Rax, 3, 64);
    asm.lea(Reg::Rcx, Address::at(Reg::Rsp, 16).indexed(Reg::Rax, 0));
    let environment = asm.label();
    asm.bind(environment);
    asm.load(WORD, Reg::Rdx, Address::at(Reg::Rcx, 0));
    asm.alu_immediate(Alu::Add, Reg::Rcx, 8, 64);
    asm.alu(Alu::Test, Reg::Rdx, Reg::Rdx, 64);
    asm.jump_if(Condition::NotEqual, environment);
    let auxiliary = asm.label();
    let found = asm.label();
    asm.bind(auxiliary);
    asm.load(WORD, Reg::Rdx, Address::at(Reg::Rcx, 0));
    asm.alu(Alu::Test, Reg::Rdx, Reg::Rdx, 64);
    asm.jump_if(Condition::Equal, done);
    asm.alu_immediate(Alu::Compare, Reg::Rdx, AT_SYSINFO_EHDR, 64);
    asm.jump_if(Condition::Equal, found);
    asm.alu_immediate(Alu::Add, Reg::Rcx, 16, 64);
    asm.jump(auxiliary);
    asm.bind(found);
    asm.load(WORD, Reg::Rdi, Address::at(Reg::Rcx, 8));
    find_vdso_dynamic(asm, done);
    find_vdso_symbol(asm, slot, done);
    asm.bind(done);
}

/// Reads the ELF header at `rdi`. Leaves the address of the dynamic segment in
/// `r9`, and in `r8` what to add to an address in the file to get the one in
/// memory. Jumps to `done` if there is no dynamic segment.
fn find_vdso_dynamic(asm: &mut Assembler, done: Label) {
    asm.load(WORD, Reg::Rsi, Address::at(Reg::Rdi, ELF_PHOFF));
    asm.alu(Alu::Add, Reg::Rsi, Reg::Rdi, 64);
    asm.load(
        MemoryWidth::Bits16,
        Reg::Rdx,
        Address::at(Reg::Rdi, ELF_PHNUM),
    );
    asm.mov_reg(Reg::R8, Reg::Rdi, RegisterWidth::Word);
    asm.xor_self(Reg::R9);
    let header = asm.label();
    let next = asm.label();
    let headers_done = asm.label();
    let not_loaded = asm.label();
    asm.bind(header);
    asm.alu(Alu::Test, Reg::Rdx, Reg::Rdx, 64);
    asm.jump_if(Condition::Equal, headers_done);
    asm.load(MemoryWidth::Bits32, Reg::Rax, Address::at(Reg::Rsi, 0));
    asm.alu_immediate(Alu::Compare, Reg::Rax, PT_LOAD, 64);
    asm.jump_if(Condition::NotEqual, not_loaded);
    // The difference is the same for every loaded segment.
    asm.mov_reg(Reg::R8, Reg::Rdi, RegisterWidth::Word);
    asm.load(WORD, Reg::R10, Address::at(Reg::Rsi, PHDR_OFFSET));
    asm.alu(Alu::Add, Reg::R8, Reg::R10, 64);
    asm.load(WORD, Reg::R10, Address::at(Reg::Rsi, PHDR_VADDR));
    asm.alu(Alu::Subtract, Reg::R8, Reg::R10, 64);
    asm.jump(next);
    asm.bind(not_loaded);
    asm.alu_immediate(Alu::Compare, Reg::Rax, PT_DYNAMIC, 64);
    asm.jump_if(Condition::NotEqual, next);
    asm.load(WORD, Reg::R9, Address::at(Reg::Rsi, PHDR_VADDR));
    asm.bind(next);
    asm.alu_immediate(Alu::Add, Reg::Rsi, PHDR_BYTES, 64);
    asm.alu_immediate(Alu::Subtract, Reg::Rdx, 1, 64);
    asm.jump(header);
    asm.bind(headers_done);
    asm.alu(Alu::Test, Reg::R9, Reg::R9, 64);
    asm.jump_if(Condition::Equal, done);
    asm.alu(Alu::Add, Reg::R9, Reg::R8, 64);
}

/// Looks up `__vdso_clock_gettime` and stores its address at `slot`. Takes the
/// results of [`find_vdso_dynamic`] in `r8` and `r9`. Jumps to `done` if there
/// is no such function.
#[expect(
    clippy::too_many_lines,
    reason = "the dynamic segment's tables, then the symbols, step by step"
)]
fn find_vdso_symbol(asm: &mut Assembler, slot: DataId, done: Label) {
    for reg in [Reg::R10, Reg::R11, Reg::Rdx] {
        asm.xor_self(reg);
    }
    let entry = asm.label();
    let entries_done = asm.label();
    asm.bind(entry);
    asm.load(WORD, Reg::Rax, Address::at(Reg::R9, 0));
    asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    asm.jump_if(Condition::Equal, entries_done);
    for (tag, reg) in [
        (DT_STRTAB, Reg::R10),
        (DT_SYMTAB, Reg::R11),
        (DT_HASH, Reg::Rdx),
    ] {
        let other = asm.label();
        asm.alu_immediate(Alu::Compare, Reg::Rax, tag, 64);
        asm.jump_if(Condition::NotEqual, other);
        asm.load(WORD, reg, Address::at(Reg::R9, 8));
        asm.bind(other);
    }
    asm.alu_immediate(Alu::Add, Reg::R9, 16, 64);
    asm.jump(entry);
    asm.bind(entries_done);
    for reg in [Reg::R10, Reg::R11, Reg::Rdx] {
        asm.alu(Alu::Test, reg, reg, 64);
        asm.jump_if(Condition::Equal, done);
        asm.alu(Alu::Add, reg, Reg::R8, 64);
    }
    // The second number in the hash table is the number of symbols.
    asm.load(MemoryWidth::Bits32, Reg::Rdx, Address::at(Reg::Rdx, 4));
    let [first, second, third] = vdso_clock_name();
    asm.mov_imm64(Reg::R12, first);
    asm.mov_imm64(Reg::R13, second);
    asm.mov_imm64(Reg::R14, third);
    let symbol = asm.label();
    let next = asm.label();
    asm.bind(symbol);
    asm.alu(Alu::Test, Reg::Rdx, Reg::Rdx, 64);
    asm.jump_if(Condition::Equal, done);
    asm.load(MemoryWidth::Bits32, Reg::Rax, Address::at(Reg::R11, 0));
    asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    asm.jump_if(Condition::Equal, next);
    asm.alu(Alu::Add, Reg::Rax, Reg::R10, 64);
    for (width, at, expected) in [
        (WORD, 0, Reg::R12),
        (WORD, 8, Reg::R13),
        (MemoryWidth::Bits32, 16, Reg::R14),
    ] {
        asm.load(width, Reg::Rcx, Address::at(Reg::Rax, at));
        asm.alu(Alu::Compare, Reg::Rcx, expected, 64);
        asm.jump_if(Condition::NotEqual, next);
    }
    asm.load(MemoryWidth::Byte, Reg::Rcx, Address::at(Reg::Rax, 20));
    asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 64);
    asm.jump_if(Condition::NotEqual, next);
    asm.load(
        MemoryWidth::Bits16,
        Reg::Rcx,
        Address::at(Reg::R11, SYM_SHNDX),
    );
    asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 64);
    asm.jump_if(Condition::Equal, next);
    asm.load(WORD, Reg::Rax, Address::at(Reg::R11, SYM_VALUE));
    asm.alu(Alu::Add, Reg::Rax, Reg::R8, 64);
    asm.load_data_address(Reg::Rcx, slot);
    asm.store(WORD, Reg::Rax, Address::at(Reg::Rcx, 0));
    asm.jump(done);
    asm.bind(next);
    asm.alu_immediate(Alu::Add, Reg::R11, SYM_BYTES, 64);
    asm.alu_immediate(Alu::Subtract, Reg::Rdx, 1, 64);
    asm.jump(symbol);
}

fn vdso_clock_name() -> [u64; 3] {
    let (first, rest) = VDSO_CLOCK_GETTIME.split_at(8);
    let (second, third) = rest.split_at(8);
    let word = |bytes: &[u8]| u64::from_le_bytes(bytes.try_into().expect("eight bytes"));
    let last = u32::from_le_bytes(third.try_into().expect("four bytes"));
    [word(first), word(second), u64::from(last)]
}
