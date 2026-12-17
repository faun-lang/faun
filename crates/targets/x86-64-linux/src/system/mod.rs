//! What Linux does for a program: how it starts and ends, and the routines
//! it performs, each expanded where a program calls it.
//!
//! [`ROUTINES`] is the only list of the routines: acceptance asks it for a
//! routine by name, allocation places each call by its plan, and lowering
//! writes each call's body from it.

mod clocks;
mod control;
mod memory;
mod network;
mod start;
mod streams;
#[cfg(test)]
mod tests;

use faun_machine::ir::{DataId, Program};
use faun_x86_64::{
    Body, CALL_CLOBBERS, Effect, Emitter, Plan, ProgramUses, Reg, RegisterWidth, Routine, Routines,
    Site, System,
};

use crate::vdso;

const SYS_WRITE: u64 = 1;
const SYS_EXIT: u64 = 60;

pub(crate) struct Linux {
    /// Where the start writes the address of the vDSO's `clock_gettime`.
    pub(crate) vdso: Option<DataId>,
    /// The start keeps what `rsp` was in `rbx`: the address of the argument
    /// count, with the arguments' addresses above it.
    pub(crate) reads_arguments: bool,
    /// Where the handler of a stack overflow runs. In the globals its pages
    /// are touched only by an overflow; in the start's frame they would push
    /// every other frame a page further from the top of the stack.
    pub(crate) signal_stack: SignalStack,
    /// Where the start records whether the processor has FMA3.
    pub(crate) fma: Option<DataId>,
}

pub(crate) enum SignalStack {
    Global(DataId),
    /// A program without globals is not given a writable mapping for it.
    Frame,
}

impl SignalStack {
    pub(crate) fn in_program(program: &mut Program) -> Self {
        if program.globals().is_empty() {
            Self::Frame
        } else {
            let bytes = usize::try_from(start::SIGNAL_STACK_BYTES).expect("a small stack");
            Self::Global(program.global(&vec![0; bytes]))
        }
    }
}

impl System for Linux {
    fn start(&mut self, uses: ProgramUses, out: &mut Emitter) {
        if self.reads_arguments {
            out.mov_reg(Reg::Rbx, Reg::Rsp, RegisterWidth::Word);
        }
        if uses.clock
            && let Some(slot) = self.vdso
        {
            vdso::find_vdso_clock(out, slot);
        }
        if uses.recursion {
            start::report_stack_overflow(out, &self.signal_stack);
        }
        if uses.writes {
            start::ignore_broken_pipes(out);
        }
    }

    fn exit(&mut self, out: &mut Emitter) {
        out.materialize(Reg::Rax, SYS_EXIT);
        out.asm.syscall();
    }

    fn finish(&mut self, _: &mut Emitter) {}

    fn fma_slot(&self) -> Option<DataId> {
        self.fma
    }
}

/// What every system call overwrites: `rax` with its result, and `rcx` and
/// `r11`, which `syscall` writes.
const KERNEL: [Reg; 3] = [Reg::Rax, Reg::Rcx, Reg::R11];

const RDI: Option<Reg> = Some(Reg::Rdi);
const RSI: Option<Reg> = Some(Reg::Rsi);
const RDX: Option<Reg> = Some(Reg::Rdx);
const R10: Option<Reg> = Some(Reg::R10);

/// A routine that answers in `rax` and overwrites only what a system call
/// does.
const fn kernel(body: Body<Linux>, operands: &'static [Option<Reg>]) -> Routine<Linux> {
    Routine {
        body,
        plan: Plan {
            operands,
            result: Some(Reg::Rax),
            clobbers: &KERNEL,
            scratch: &[],
            effect: Effect::None,
        },
    }
}

/// A routine whose words are already where a system call reads them.
const fn numbered(body: Body<Linux>) -> Routine<Linux> {
    kernel(body, &[RDI, RSI, RDX, R10, Some(Reg::R8), Some(Reg::R9)])
}

/// `routine`, which overwrites `clobbers`.
const fn clobbering(routine: Routine<Linux>, clobbers: &'static [Reg]) -> Routine<Linux> {
    Routine {
        body: routine.body,
        plan: Plan {
            clobbers,
            ..routine.plan
        },
    }
}

const fn with(routine: Routine<Linux>, effect: Effect) -> Routine<Linux> {
    Routine {
        body: routine.body,
        plan: Plan {
            effect,
            ..routine.plan
        },
    }
}

/// Each routine's name, in the target's Faun package or as the compiler
/// calls it, and what performs it.
pub(crate) const ROUTINES: Routines<Linux> = &[
    (
        "write!",
        with(kernel(streams::write, &[RDI, RSI, RDX]), Effect::Writes),
    ),
    ("read!", kernel(streams::read, &[RDI, RSI, RDX])),
    ("close!", kernel(streams::close, &[RDI])),
    ("open!", streams::OPEN),
    ("size!", numbered(streams::size)),
    (
        "write_pieces!",
        with(numbered(system_call::<20>), Effect::Writes),
    ),
    (
        "random!",
        clobbering(
            kernel(clocks::random, &[RDI, RSI]),
            &[Reg::Rax, Reg::Rcx, Reg::R11, Reg::Rdx],
        ),
    ),
    // A clock read may call the vDSO's `clock_gettime`, which follows the C
    // calling convention like any call.
    (
        "clock!",
        with(
            clobbering(kernel(clocks::clock, &[RDI]), &CALL_CLOBBERS),
            Effect::Clock,
        ),
    ),
    // The deadline is divided in place, and `div` reads it there.
    (
        "sleep!",
        clobbering(
            kernel(clocks::sleep, &[RDI, Some(Reg::Rax)]),
            &[Reg::Rax, Reg::Rcx, Reg::R11, Reg::Rdx, Reg::Rsi, Reg::R10],
        ),
    ),
    ("exit!", control::EXIT),
    (
        "argument_count!",
        with(numbered(control::argument_count), Effect::Arguments),
    ),
    (
        "argument_array",
        with(numbered(control::argument_array), Effect::Arguments),
    ),
    (
        faun_machine::platform::FMA_AVAILABLE,
        control::FMA_AVAILABLE,
    ),
    ("grow", memory::GROW),
    ("map", memory::GROW),
    ("remap", numbered(memory::remap)),
    ("unmap", numbered(system_call::<11>)),
    ("set_heap_end", numbered(system_call::<12>)),
    ("socket!", numbered(system_call::<41>)),
    ("bind!", numbered(system_call::<49>)),
    ("listen!", numbered(system_call::<50>)),
    ("option!", numbered(system_call::<54>)),
    ("control!", numbered(system_call::<72>)),
    ("watch!", numbered(system_call::<233>)),
    ("accept_from!", numbered(system_call::<288>)),
    ("signal_fd!", numbered(system_call::<289>)),
    ("poller!", numbered(system_call::<291>)),
    ("signal_mask!", numbered(network::signal_mask)),
    // The buffer is the third operand, where `epoll_wait` reads it, and its
    // size the fourth, which the body writes.
    (
        "events!",
        clobbering(
            kernel(network::events, &[RDI, R10, RSI, RDX]),
            &[Reg::Rax, Reg::Rcx, Reg::R11, Reg::Rdx],
        ),
    ),
];

/// The routine called `name`.
pub(crate) fn find(name: &str) -> Option<&'static Routine<Linux>> {
    ROUTINES
        .iter()
        .find(|&&(routine, _)| routine == name)
        .map(|(_, routine)| routine)
}

/// Passes the call's words to the system call `NUMBER`, where the kernel
/// already reads them, and returns what the kernel returns.
fn system_call<const NUMBER: u64>(_: &mut Linux, site: &mut Site) {
    site.out.materialize(Reg::Rax, NUMBER);
    site.out.asm.syscall();
    site.out.forget_all();
}
