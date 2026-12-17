//! How a program ends, what it was run with, and what its processor has.

use faun_x86_64::{Effect, MemoryWidth, Plan, Reg, Routine, Site, System as _};

use super::{KERNEL, Linux};

/// The status is where `exit` reads it.
pub(super) const EXIT: Routine<Linux> = Routine {
    body: exit,
    plan: Plan {
        operands: &[Some(Reg::Rdi)],
        result: None,
        clobbers: &KERNEL,
        scratch: &[Reg::Rax],
        effect: Effect::Ends,
    },
};

fn exit(linux: &mut Linux, site: &mut Site) {
    linux.exit(site.out);
}

/// The start kept the address of the count in `rbx`.
pub(super) fn argument_count(_: &mut Linux, site: &mut Site) {
    site.out.asm.load(MemoryWidth::Word, Reg::Rax, Reg::Rbx, 0);
    site.out.forget(Reg::Rax);
}

/// The arguments' addresses follow the count.
pub(super) fn argument_array(_: &mut Linux, site: &mut Site) {
    site.out.asm.add3(Reg::Rax, Reg::Rbx, None, 8);
    site.out.forget(Reg::Rax);
}

/// The answer is in any register, read from where the start wrote it.
pub(super) const FMA_AVAILABLE: Routine<Linux> = Routine {
    body: fma_available,
    plan: Plan {
        operands: &[],
        result: None,
        clobbers: &[],
        scratch: &[],
        effect: Effect::None,
    },
};

fn fma_available(linux: &mut Linux, site: &mut Site) {
    let slot = linux
        .fma
        .expect("a program asking for FMA3 has a slot for the answer");
    site.fma_available(slot);
}
