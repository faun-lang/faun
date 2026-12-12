//! Finds the vDSO's `clock_gettime`, which reads a clock without entering the
//! kernel, and calls it.

use faun_machine::ir::DataId;
use faun_machine::targets::code::Label;
use faun_x86_64::{Alu, Condition, Emitter, MemoryWidth, Reg, RegisterWidth, ShiftDirection};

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
/// The name leaves out the zero byte that ends it.
const VDSO_CLOCK_GETTIME: &[u8; 20] = b"__vdso_clock_gettime";

/// The vDSO's `clock_gettime` reads a clock without entering the kernel.
///
/// This runs before anything moves the stack, while nothing is live.
pub(crate) fn find_vdso_clock(out: &mut Emitter, slot: DataId) {
    out.forget_all();
    let done = out.asm.label();
    // The environment follows the count, the arguments and their zero.
    out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rsp, 0);
    out.asm.shift(ShiftDirection::Left, Reg::Rax, 3, 64);
    out.asm.add3(Reg::Rcx, Reg::Rsp, Some(Reg::Rax), 16);
    let environment = out.asm.label();
    out.asm.bind(environment);
    out.asm.load(MemoryWidth::Word, Reg::Rdx, Reg::Rcx, 0);
    out.asm.alu_immediate(Alu::Add, Reg::Rcx, 8, 64);
    out.asm.alu(Alu::Test, Reg::Rdx, Reg::Rdx, 64);
    out.asm.jump_if(Condition::NotEqual, environment);
    let auxiliary = out.asm.label();
    let found = out.asm.label();
    out.asm.bind(auxiliary);
    out.asm.load(MemoryWidth::Word, Reg::Rdx, Reg::Rcx, 0);
    out.asm.alu(Alu::Test, Reg::Rdx, Reg::Rdx, 64);
    out.asm.jump_if(Condition::Equal, done);
    out.asm
        .alu_immediate(Alu::Compare, Reg::Rdx, AT_SYSINFO_EHDR, 64);
    out.asm.jump_if(Condition::Equal, found);
    out.asm.alu_immediate(Alu::Add, Reg::Rcx, 16, 64);
    out.asm.jump(auxiliary);
    out.asm.bind(found);
    out.asm.load(MemoryWidth::Word, Reg::Rdi, Reg::Rcx, 8);
    find_vdso_dynamic(out, done);
    find_vdso_symbol(out, slot, done);
    out.asm.bind(done);
    out.forget_all();
}

/// This needs the ELF header in `rdi`, leaves the load bias in `r8` and
/// the dynamic segment in `r9`, and jumps to `done` where there is none.
fn find_vdso_dynamic(out: &mut Emitter, done: Label) {
    out.asm
        .load(MemoryWidth::Word, Reg::Rsi, Reg::Rdi, ELF_PHOFF);
    out.asm.alu(Alu::Add, Reg::Rsi, Reg::Rdi, 64);
    out.asm
        .load(MemoryWidth::Bits16, Reg::Rdx, Reg::Rdi, ELF_PHNUM);
    out.asm.mov_reg(Reg::R8, Reg::Rdi, RegisterWidth::Word);
    out.asm.xor_self(Reg::R9);
    let header = out.asm.label();
    let next = out.asm.label();
    let headers_done = out.asm.label();
    let not_loaded = out.asm.label();
    out.asm.bind(header);
    out.asm.alu(Alu::Test, Reg::Rdx, Reg::Rdx, 64);
    out.asm.jump_if(Condition::Equal, headers_done);
    out.asm.load(MemoryWidth::Bits32, Reg::Rax, Reg::Rsi, 0);
    out.asm.alu_immediate(Alu::Compare, Reg::Rax, PT_LOAD, 64);
    out.asm.jump_if(Condition::NotEqual, not_loaded);
    // Every loadable segment keeps to the first one's offset less its
    // address.
    out.asm.mov_reg(Reg::R8, Reg::Rdi, RegisterWidth::Word);
    out.asm
        .load(MemoryWidth::Word, Reg::R10, Reg::Rsi, PHDR_OFFSET);
    out.asm.alu(Alu::Add, Reg::R8, Reg::R10, 64);
    out.asm
        .load(MemoryWidth::Word, Reg::R10, Reg::Rsi, PHDR_VADDR);
    out.asm.alu(Alu::Subtract, Reg::R8, Reg::R10, 64);
    out.asm.jump(next);
    out.asm.bind(not_loaded);
    out.asm
        .alu_immediate(Alu::Compare, Reg::Rax, PT_DYNAMIC, 64);
    out.asm.jump_if(Condition::NotEqual, next);
    out.asm
        .load(MemoryWidth::Word, Reg::R9, Reg::Rsi, PHDR_VADDR);
    out.asm.bind(next);
    out.asm.alu_immediate(Alu::Add, Reg::Rsi, PHDR_BYTES, 64);
    out.asm.alu_immediate(Alu::Subtract, Reg::Rdx, 1, 64);
    out.asm.jump(header);
    out.asm.bind(headers_done);
    out.asm.alu(Alu::Test, Reg::R9, Reg::R9, 64);
    out.asm.jump_if(Condition::Equal, done);
    out.asm.alu(Alu::Add, Reg::R9, Reg::R8, 64);
}

/// This needs the dynamic segment in `r9` and the load bias in `r8`, and
/// jumps to `done` where `__vdso_clock_gettime` is missing.
#[expect(
    clippy::too_many_lines,
    reason = "the dynamic segment's tables, then the symbols, step by step"
)]
fn find_vdso_symbol(out: &mut Emitter, slot: DataId, done: Label) {
    for reg in [Reg::R10, Reg::R11, Reg::Rdx] {
        out.asm.xor_self(reg);
    }
    let entry = out.asm.label();
    let entries_done = out.asm.label();
    out.asm.bind(entry);
    out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::R9, 0);
    out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    out.asm.jump_if(Condition::Equal, entries_done);
    for (tag, reg) in [
        (DT_STRTAB, Reg::R10),
        (DT_SYMTAB, Reg::R11),
        (DT_HASH, Reg::Rdx),
    ] {
        let other = out.asm.label();
        out.asm.alu_immediate(Alu::Compare, Reg::Rax, tag, 64);
        out.asm.jump_if(Condition::NotEqual, other);
        out.asm.load(MemoryWidth::Word, reg, Reg::R9, 8);
        out.asm.bind(other);
    }
    out.asm.alu_immediate(Alu::Add, Reg::R9, 16, 64);
    out.asm.jump(entry);
    out.asm.bind(entries_done);
    for reg in [Reg::R10, Reg::R11, Reg::Rdx] {
        out.asm.alu(Alu::Test, reg, reg, 64);
        out.asm.jump_if(Condition::Equal, done);
        out.asm.alu(Alu::Add, reg, Reg::R8, 64);
    }
    // The hash table's count of chains is the number of symbols.
    out.asm.load(MemoryWidth::Bits32, Reg::Rdx, Reg::Rdx, 4);
    let [first, second, third] = vdso_clock_name();
    out.asm.mov_imm64(Reg::R12, first);
    out.asm.mov_imm64(Reg::R13, second);
    out.asm.mov_imm64(Reg::R14, third);
    let symbol = out.asm.label();
    let next = out.asm.label();
    out.asm.bind(symbol);
    out.asm.alu(Alu::Test, Reg::Rdx, Reg::Rdx, 64);
    out.asm.jump_if(Condition::Equal, done);
    out.asm.load(MemoryWidth::Bits32, Reg::Rax, Reg::R11, 0);
    out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    out.asm.jump_if(Condition::Equal, next);
    out.asm.alu(Alu::Add, Reg::Rax, Reg::R10, 64);
    for (width, at, expected) in [
        (MemoryWidth::Word, 0, Reg::R12),
        (MemoryWidth::Word, 8, Reg::R13),
        (MemoryWidth::Bits32, 16, Reg::R14),
    ] {
        out.asm.load(width, Reg::Rcx, Reg::Rax, at);
        out.asm.alu(Alu::Compare, Reg::Rcx, expected, 64);
        out.asm.jump_if(Condition::NotEqual, next);
    }
    out.asm.load(MemoryWidth::Byte, Reg::Rcx, Reg::Rax, 20);
    out.asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 64);
    out.asm.jump_if(Condition::NotEqual, next);
    out.asm
        .load(MemoryWidth::Bits16, Reg::Rcx, Reg::R11, SYM_SHNDX);
    out.asm.alu(Alu::Test, Reg::Rcx, Reg::Rcx, 64);
    out.asm.jump_if(Condition::Equal, next);
    out.asm
        .load(MemoryWidth::Word, Reg::Rax, Reg::R11, SYM_VALUE);
    out.asm.alu(Alu::Add, Reg::Rax, Reg::R8, 64);
    out.asm.load_data_address(Reg::Rcx, slot);
    out.asm.store(MemoryWidth::Word, Reg::Rax, Reg::Rcx, 0);
    out.asm.jump(done);
    out.asm.bind(next);
    out.asm.alu_immediate(Alu::Add, Reg::R11, SYM_BYTES, 64);
    out.asm.alu_immediate(Alu::Subtract, Reg::Rdx, 1, 64);
    out.asm.jump(symbol);
}

/// The C convention needs the stack aligned to sixteen bytes at a call,
/// so the old stack pointer is kept in `rbp`, which the call leaves alone.
pub(crate) fn call_vdso_clock(out: &mut Emitter, slot: DataId, joined: Label) {
    let fallback = out.asm.label();
    out.load_data_address(Reg::Rax, slot);
    out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rax, 0);
    out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    out.asm.jump_if(Condition::Equal, fallback);
    out.asm.push_reg(Reg::Rbp);
    out.asm.mov_reg(Reg::Rbp, Reg::Rsp, RegisterWidth::Word);
    out.asm.alu_immediate(Alu::And, Reg::Rsp, -16, 64);
    out.asm.xor_self(Reg::Rcx);
    out.asm.push_reg(Reg::Rcx);
    out.asm.push_reg(Reg::Rcx);
    out.asm.mov_reg(Reg::Rsi, Reg::Rsp, RegisterWidth::Word);
    out.asm.call_register(Reg::Rax);
    out.asm.pop(Reg::Rax);
    out.asm.mov_imm32(Reg::Rcx, 1_000_000_000);
    out.asm.multiply(Reg::Rax, Reg::Rcx);
    out.asm.pop(Reg::Rcx);
    out.asm.alu(Alu::Add, Reg::Rax, Reg::Rcx, 64);
    out.asm.mov_reg(Reg::Rsp, Reg::Rbp, RegisterWidth::Word);
    out.asm.pop(Reg::Rbp);
    out.asm.jump(joined);
    out.asm.bind(fallback);
    out.forget_all();
}

fn vdso_clock_name() -> [u64; 3] {
    let (first, rest) = VDSO_CLOCK_GETTIME.split_at(8);
    let (second, third) = rest.split_at(8);
    let word = |bytes: &[u8]| u64::from_le_bytes(bytes.try_into().expect("eight bytes"));
    let last = u32::from_le_bytes(third.try_into().expect("four bytes"));
    [word(first), word(second), u64::from(last)]
}
