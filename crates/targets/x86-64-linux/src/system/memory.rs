//! A program's memory is mappings of its own, each grown by `mremap`.

use faun_x86_64::{Alu, Condition, Effect, Emitter, Plan, Reg, RegisterWidth, Routine, Site};

use super::Linux;

const SYS_MMAP: u64 = 9;
const SYS_MREMAP: u64 = 25;
const MREMAP_MAYMOVE: u64 = 1;
const SYS_MADVISE: u64 = 28;
const MADV_HUGEPAGE: u64 = 14;
const HUGE_PAGE_BYTES: i32 = 2 * 1024 * 1024;
const PROT_READ_WRITE: u64 = 0x3;
const MAP_PRIVATE_ANONYMOUS: u64 = 0x22;

/// The size is where `mmap` reads it, and the body writes the rest of its
/// words over their registers.
pub(super) const GROW: Routine<Linux> = Routine {
    body: grow,
    plan: Plan {
        operands: &[Some(Reg::Rsi)],
        result: Some(Reg::Rax),
        clobbers: &[
            Reg::Rax,
            Reg::Rcx,
            Reg::R11,
            Reg::Rdi,
            Reg::Rdx,
            Reg::R10,
            Reg::R8,
            Reg::R9,
        ],
        scratch: &[Reg::Rdi, Reg::Rdx, Reg::R10, Reg::R8, Reg::R9],
        effect: Effect::None,
    },
};

/// Returns the address of `rsi` new bytes.
fn grow(_: &mut Linux, site: &mut Site) {
    let out = &mut *site.out;
    out.materialize(Reg::Rax, SYS_MMAP);
    out.materialize(Reg::Rdi, 0);
    out.materialize(Reg::Rdx, PROT_READ_WRITE);
    out.materialize(Reg::R10, MAP_PRIVATE_ANONYMOUS);
    out.materialize(Reg::R8, u64::MAX);
    out.materialize(Reg::R9, 0);
    out.asm.syscall();
    out.forget_all();
    huge_pages(out, Reg::Rsi);
}

/// The kernel may move the pages wherever the mapping cannot grow where it
/// lies.
pub(super) fn remap(_: &mut Linux, site: &mut Site) {
    let out = &mut *site.out;
    out.asm.push_reg(Reg::R10);
    out.materialize(Reg::R10, MREMAP_MAYMOVE);
    out.materialize(Reg::Rax, SYS_MREMAP);
    out.asm.syscall();
    out.asm.pop(Reg::R10);
    out.forget_all();
    huge_pages(out, Reg::Rdx);
}

// Advise before the first write, including when a small mapping grows.
// Linux preserves the arguments across the syscall. Return the mapping
// even if the kernel declines the hint.
fn huge_pages(out: &mut Emitter, size: Reg) {
    let done = out.asm.label();
    out.asm
        .alu_immediate(Alu::Compare, size, HUGE_PAGE_BYTES, 64);
    out.asm.jump_if(Condition::Below, done);
    out.asm.alu(Alu::Test, Reg::Rax, Reg::Rax, 64);
    out.asm.jump_if(Condition::Sign, done);
    for r in [Reg::Rdi, Reg::Rsi, Reg::Rdx] {
        out.asm.push_reg(r);
    }
    out.asm.mov_reg(Reg::Rdi, Reg::Rax, RegisterWidth::Word);
    if size != Reg::Rsi {
        out.asm.mov_reg(Reg::Rsi, size, RegisterWidth::Word);
    }
    out.materialize(Reg::Rdx, MADV_HUGEPAGE);
    out.materialize(Reg::Rax, SYS_MADVISE);
    out.asm.syscall();
    out.asm.mov_reg(Reg::Rax, Reg::Rdi, RegisterWidth::Word);
    for r in [Reg::Rdx, Reg::Rsi, Reg::Rdi] {
        out.asm.pop(r);
    }
    out.asm.bind(done);
    out.forget_all();
}
