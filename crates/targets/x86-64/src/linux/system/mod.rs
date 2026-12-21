//! What Linux does for a program: how it starts and ends, and the routines
//! it performs, each built where a program calls it.
//!
//! [`ROUTINES`] is the only list of the routines: acceptance asks it for a
//! routine by name, and selection builds each call of one from the same
//! instructions it selects for everything else, around a `syscall`, and the
//! vDSO's clock where the start found it. The start learns what the program
//! needs from the raw instructions selected: it ignores `SIGPIPE` where one
//! writes, finds the vDSO's clock where one reads it, and keeps where the
//! arguments are where one reads them.

mod clocks;
mod control;
mod memory;
mod network;
mod start;
mod streams;

use crate::{
    Builder, Emitter, FMA, ProgramUses, Raw, Reg, RegisterWidth, Routines, Selection, System, VReg,
};
use faun_machine::ir::{DataId, Program};

use crate::linux::vdso;

const SYS_WRITE: u16 = 1;
/// What `write_pieces!` calls.
const SYS_WRITEV: u16 = 20;
const SYS_EXIT: u64 = 60;

/// The number the start keeps the address of the vDSO's `clock_gettime`
/// under, where a program reads a clock.
const CLOCK: u8 = 1;

pub(crate) struct Linux {
    /// Where the start writes the address of the vDSO's `clock_gettime`.
    vdso: Option<DataId>,
    /// The start keeps what `rsp` was in `rbx`: the address of the argument
    /// count, with the arguments' addresses above it.
    reads_arguments: bool,
    writes: bool,
    /// Where the handler of a stack overflow runs. In the globals its pages
    /// are touched only by an overflow; in the start's frame they would push
    /// every other frame a page further from the top of the stack.
    signal_stack: SignalStack,
    /// Where the start records whether the processor has FMA3.
    fma: Option<DataId>,
}

impl Linux {
    /// What the start of `program`, selected as `selection`, must do, with
    /// the data it keeps added to `program`.
    pub(crate) fn for_selection(selection: &Selection, program: &mut Program) -> Self {
        let vdso = selection
            .selects(Raw::Kept(CLOCK))
            .then(|| program.global(&[0; 8]));
        let signal_stack = SignalStack::in_program(program);
        let fma = selection
            .selects(Raw::Kept(FMA))
            .then(|| program.global(&[0]));
        Self {
            vdso,
            reads_arguments: selection.selects(Raw::ArgumentCount)
                || selection.selects(Raw::ArgumentArray),
            writes: selection
                .raw()
                .any(|raw| matches!(raw, Raw::SystemCall(SYS_WRITE | SYS_WRITEV))),
            signal_stack,
            fma,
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

impl System for Linux {
    fn start(&mut self, uses: ProgramUses, out: &mut Emitter) {
        if self.reads_arguments {
            out.mov_reg(Reg::Rbx, Reg::Rsp, RegisterWidth::Word);
        }
        if let Some(slot) = self.vdso {
            vdso::find_vdso_clock(out, slot);
        }
        if uses.recursion {
            start::report_stack_overflow(out, &self.signal_stack);
        }
        if self.writes {
            start::ignore_broken_pipes(out);
        }
    }

    fn exit(&mut self, out: &mut Emitter) {
        out.materialize(Reg::Rax, SYS_EXIT);
        out.asm.syscall();
    }

    fn kept(&self, id: u8) -> DataId {
        match id {
            FMA => self.fma,
            CLOCK => self.vdso,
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
    ("open!", streams::open),
    ("open_in!", streams::open_in),
    ("status!", streams::status),
    ("seek!", system_call::<8>),
    ("read_directory!", system_call::<217>),
    ("size!", streams::size),
    ("write_pieces!", system_call::<SYS_WRITEV>),
    ("random!", clocks::random),
    ("clock!", clocks::clock),
    ("sleep!", clocks::sleep),
    ("exit!", control::exit),
    ("argument_count!", control::argument_count),
    ("argument_byte!", control::argument_byte),
    (faun_machine::platform::FMA_AVAILABLE, crate::fma_available),
    ("grow", memory::grow),
    ("map", memory::grow),
    ("remap", memory::remap),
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
    ("signal_mask!", network::signal_mask),
    ("events!", network::events),
];

/// What builds the routine called `name`.
pub(crate) fn find(name: &str) -> Option<crate::Body> {
    ROUTINES
        .iter()
        .find(|&&(routine, _)| routine == name)
        .map(|&(_, body)| body)
}

/// Passes the call's words to the system call `NUMBER`, where the kernel
/// reads them, and returns what the kernel returns.
fn system_call<const NUMBER: u16>(builder: &mut Builder, args: &[VReg]) -> VReg {
    builder.system_call(NUMBER, args)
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
