//! The machines that this code generator writes for, and their differences.
//!
//! sim65 is a simulator. It loads the whole image into writable memory, and it
//! provides hooks: addresses that run a routine of the simulator when a program
//! jumps to them.
//!
//! The NES keeps code and data in read-only memory and has two kilobytes of
//! writable memory. It provides no routines, so the cartridge includes the ones
//! that a program needs.
//!
//! Both have the same processor, so lowering is shared and asks [`Mos6502`] for
//! everything that differs.

use faun_machine::ir::Program;

use super::system::{self, Table};
use super::{CSTACK_TOP, HOOK_EXIT, LOAD, globals_offset, nes};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mos6502 {
    /// The simulator that comes with cc65.
    Sim65,
    /// The Nintendo Entertainment System, as a cartridge without a mapper.
    Nes,
}

impl Mos6502 {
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
            // The globals' initial values are stored after the data, and are
            // copied to writable memory when the program starts.
            Self::Nes => usize::from(nes::DATA) + program.data().len() + program.globals().len(),
        }
    }

    pub(crate) const fn code_end(self) -> usize {
        match self {
            Self::Sim65 => 0x1_0000,
            Self::Nes => nes::VECTORS,
        }
    }

    /// The heap starts at an even address because every object must be at one.
    pub(crate) fn heap_start(self, program: &Program, image_end: usize) -> usize {
        match self {
            Self::Sim65 => image_end.next_multiple_of(2),
            Self::Nes => {
                (self.globals_start(program) + program.globals().len()).next_multiple_of(2)
            }
        }
    }

    /// The address below which the frames are stored. They grow down towards
    /// the heap.
    pub(crate) const fn frames_top(self) -> u16 {
        match self {
            Self::Sim65 => CSTACK_TOP - 0x0100,
            Self::Nes => nes::RAM_END,
        }
    }

    /// The system routines that a program can call.
    pub(crate) const fn table(self) -> &'static Table {
        match self {
            Self::Sim65 => system::SIM65,
            Self::Nes => system::NES,
        }
    }

    /// Jumping to this address ends the program, with the status in `A`.
    pub(crate) const fn exit_address(self) -> u16 {
        match self {
            Self::Sim65 => HOOK_EXIT,
            Self::Nes => nes::HALT,
        }
    }

    /// The bytes of the hardware stack that calls can use. An interrupt can
    /// push onto the stack at any time, so the NES keeps room for one.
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

    /// Whether the machine has a standard error stream for messages such as a
    /// stack overflow.
    pub(crate) const fn has_streams(self) -> bool {
        matches!(self, Self::Sim65)
    }
}
