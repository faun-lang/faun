//! The machines this code generator targets, and where they differ.
//!
//! The 6502 is the same on both machines, but what surrounds it is not.
//! sim65 loads the whole image into writable memory, and it handles a jump
//! to one of its hooks itself. The NES keeps a cartridge's code and data in
//! read-only memory and has two kilobytes of writable memory. It provides no
//! routines, so the cartridge carries every routine a program needs.
//! Lowering reads the differences here, so a program becomes the same
//! instructions on both.

use faun_machine::ir::Program;

use super::system::{self, Table};
use super::{CSTACK_TOP, HOOK_EXIT, LOAD, globals_offset, nes};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Machine {
    /// cc65's simulator.
    Sim65,
    /// The Nintendo Entertainment System, as a cartridge without a mapper.
    Nes,
}

impl Machine {
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Sim65 => "mos6502-sim65",
            Self::Nes => "mos6502-nes",
        }
    }

    pub(crate) const fn data_start(self) -> u16 {
        match self {
            Self::Sim65 => LOAD,
            Self::Nes => nes::DATA,
        }
    }

    pub(crate) fn globals_start(self, program: &Program) -> usize {
        match self {
            Self::Sim65 => usize::from(LOAD) + globals_offset(program),
            Self::Nes => usize::from(nes::GLOBALS),
        }
    }

    pub(crate) fn origin(self, program: &Program) -> usize {
        match self {
            Self::Sim65 => self.globals_start(program) + program.globals().len(),
            // The initial values of the globals follow the data, and are
            // copied out from there.
            Self::Nes => usize::from(nes::DATA) + program.data().len() + program.globals().len(),
        }
    }

    pub(crate) const fn code_end(self) -> usize {
        match self {
            Self::Sim65 => 0x1_0000,
            Self::Nes => nes::VECTORS,
        }
    }

    /// The heap starts on an even address because every object is on one.
    pub(crate) fn heap_start(self, program: &Program, image_end: usize) -> usize {
        match self {
            Self::Sim65 => image_end.next_multiple_of(2),
            Self::Nes => {
                (self.globals_start(program) + program.globals().len()).next_multiple_of(2)
            }
        }
    }

    /// The frames grow down from here toward the heap.
    pub(crate) const fn frames_top(self) -> u16 {
        match self {
            Self::Sim65 => CSTACK_TOP - 0x0100,
            Self::Nes => nes::RAM_END,
        }
    }

    /// The routines the machine performs itself.
    pub(crate) const fn routines(self) -> &'static Table {
        match self {
            Self::Sim65 => system::SIM65,
            Self::Nes => system::NES,
        }
    }

    /// A jump here with a status in `A` ends the program.
    pub(crate) const fn exit_address(self) -> u16 {
        match self {
            Self::Sim65 => HOOK_EXIT,
            Self::Nes => nes::HALT,
        }
    }

    /// An interrupt pushes onto the stack wherever it arrives, so a machine
    /// that has one keeps room for it.
    pub(crate) const fn usable_stack(self) -> u32 {
        match self {
            Self::Sim65 => super::calls::STACK,
            Self::Nes => super::calls::STACK - nes::INTERRUPT_PUSHES,
        }
    }

    pub(crate) const fn below_the_frames(self) -> &'static str {
        match self {
            Self::Sim65 => "the end of the image",
            Self::Nes => "the globals",
        }
    }

    pub(crate) const fn image_limit(self) -> &'static str {
        match self {
            Self::Sim65 => "the 64 KiB the machine addresses",
            Self::Nes => "the 32 KiB a cartridge without a mapper holds",
        }
    }

    /// Whether a program reports what went wrong on a stream before it ends.
    pub(crate) const fn has_streams(self) -> bool {
        matches!(self, Self::Sim65)
    }
}
