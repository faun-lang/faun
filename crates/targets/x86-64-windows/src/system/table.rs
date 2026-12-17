//! Each routine calls one written once after the program, with its operands
//! where Linux's system calls take them, as the generator's other target
//! has them.

use faun_x86_64::{Body, CALL_CLOBBERS, Effect, Plan, Reg, Routines, Site, System as _};

use super::{Routine, Windows};

/// What a routine overwrites as a system call of Linux would: `rax` with its
/// result, and `rcx` and `r11`.
const KERNEL: [Reg; 3] = [Reg::Rax, Reg::Rcx, Reg::R11];

const RDI: Option<Reg> = Some(Reg::Rdi);
const RSI: Option<Reg> = Some(Reg::Rsi);
const RDX: Option<Reg> = Some(Reg::Rdx);

/// A routine that answers in `rax` and overwrites what its plan names
/// besides.
const fn calling(
    body: Body<Windows>,
    operands: &'static [Option<Reg>],
    clobbers: &'static [Reg],
) -> faun_x86_64::Routine<Windows> {
    faun_x86_64::Routine {
        body,
        plan: Plan {
            operands,
            result: Some(Reg::Rax),
            clobbers,
            scratch: &[],
            effect: Effect::None,
        },
    }
}

/// A routine that takes its words where a system call of Linux would.
const fn numbered(body: Body<Windows>) -> faun_x86_64::Routine<Windows> {
    calling(
        body,
        &[RDI, RSI, RDX, Some(Reg::R10), Some(Reg::R8), Some(Reg::R9)],
        &KERNEL,
    )
}

const fn with(
    routine: faun_x86_64::Routine<Windows>,
    effect: Effect,
) -> faun_x86_64::Routine<Windows> {
    faun_x86_64::Routine {
        body: routine.body,
        plan: Plan {
            effect,
            ..routine.plan
        },
    }
}

/// The scratch of `grow` and `map`, as Linux's `mmap` takes its words.
const GROW_SCRATCH: [Reg; 5] = [Reg::Rdi, Reg::Rdx, Reg::R10, Reg::R8, Reg::R9];
/// What `open!` writes while it reads the path, as Linux's `openat2` does.
const OPEN_SCRATCH: [Reg; 3] = [Reg::Rdi, Reg::Rdx, Reg::R10];

/// Each routine's name, in the target's Faun package or as the compiler
/// calls it, and what performs it.
pub(crate) const ROUTINES: Routines<Windows> = &[
    (
        "write!",
        with(calling(write, &[RDI, RSI, RDX], &KERNEL), Effect::Writes),
    ),
    ("read!", calling(read, &[RDI, RSI, RDX], &KERNEL)),
    ("close!", calling(close, &[RDI], &KERNEL)),
    (
        "open!",
        faun_x86_64::Routine {
            body: open,
            plan: Plan {
                operands: &[RSI],
                result: Some(Reg::Rax),
                clobbers: &[Reg::Rax, Reg::Rcx, Reg::R11, Reg::Rdi, Reg::Rdx, Reg::R10],
                scratch: &OPEN_SCRATCH,
                effect: Effect::None,
            },
        },
    ),
    ("size!", numbered(size)),
    ("read_console!", numbered(read_console)),
    ("command_line", numbered(command_line)),
    (
        "random!",
        calling(
            random,
            &[RDI, RSI],
            &[Reg::Rax, Reg::Rcx, Reg::R11, Reg::Rdx],
        ),
    ),
    (
        "clock!",
        with(calling(clock, &[RDI], &CALL_CLOBBERS), Effect::Clock),
    ),
    (
        "sleep!",
        calling(
            sleep,
            &[RDI, Some(Reg::Rax)],
            &[Reg::Rax, Reg::Rcx, Reg::R11, Reg::Rdx, Reg::Rsi, Reg::R10],
        ),
    ),
    (
        "exit!",
        faun_x86_64::Routine {
            body: exit,
            plan: Plan {
                operands: &[RDI],
                result: None,
                clobbers: &KERNEL,
                scratch: &[Reg::Rax],
                effect: Effect::Ends,
            },
        },
    ),
    (
        faun_machine::platform::FMA_AVAILABLE,
        faun_x86_64::Routine {
            body: fma_available,
            plan: Plan {
                operands: &[],
                result: None,
                clobbers: &[],
                scratch: &[],
                effect: Effect::None,
            },
        },
    ),
    ("grow", GROW),
    ("map", GROW),
];

const GROW: faun_x86_64::Routine<Windows> = faun_x86_64::Routine {
    body: grow,
    plan: Plan {
        operands: &[RSI],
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
        scratch: &GROW_SCRATCH,
        effect: Effect::None,
    },
};

/// The routine called `name`.
pub(crate) fn find(name: &str) -> Option<&'static faun_x86_64::Routine<Windows>> {
    ROUTINES
        .iter()
        .find(|&&(routine, _)| routine == name)
        .map(|(_, routine)| routine)
}

fn write(windows: &mut Windows, site: &mut Site) {
    windows.call(Routine::Write, site.out);
}

fn read(windows: &mut Windows, site: &mut Site) {
    windows.call(Routine::Read, site.out);
}

fn close(windows: &mut Windows, site: &mut Site) {
    windows.call(Routine::Close, site.out);
}

/// The routine reads the length, the flags and the mode from the stack, as
/// it has no registers to spare for them.
fn open(windows: &mut Windows, site: &mut Site) {
    let (length, flags, mode) = (site.operand(1), site.operand(2), site.operand(3));
    for operand in [mode, flags, length] {
        site.out.asm.push_reg(operand);
    }
    windows.call(Routine::Open, site.out);
    for _ in 0..3 {
        site.out.asm.pop(Reg::Rcx);
    }
}

fn size(windows: &mut Windows, site: &mut Site) {
    windows.call(Routine::FileSize, site.out);
}

fn read_console(windows: &mut Windows, site: &mut Site) {
    windows.call(Routine::ReadConsole, site.out);
}

fn command_line(windows: &mut Windows, site: &mut Site) {
    windows.call(Routine::CommandLine, site.out);
}

fn random(windows: &mut Windows, site: &mut Site) {
    windows.call(Routine::Random, site.out);
}

fn clock(windows: &mut Windows, site: &mut Site) {
    windows.call(Routine::Clock, site.out);
}

fn sleep(windows: &mut Windows, site: &mut Site) {
    windows.call(Routine::Sleep, site.out);
}

fn grow(windows: &mut Windows, site: &mut Site) {
    windows.call(Routine::Grow, site.out);
}

fn exit(windows: &mut Windows, site: &mut Site) {
    windows.exit(site.out);
}

fn fma_available(windows: &mut Windows, site: &mut Site) {
    let slot = windows
        .fma
        .expect("a program asking for FMA3 has a slot for the answer");
    site.fma_available(slot);
}
