//! The machines this code generator writes for, and where they differ.
//!
//! A 6502 is the same wherever it sits; what surrounds it is not. sim65
//! loads the whole image into memory it may write anywhere, and answers a
//! jump to one of its hooks itself. A console keeps a cartridge's code and
//! data where they are only read, has two kilobytes to write in, and
//! answers nothing: what a program asks of it is a routine the cartridge
//! carries. Lowering reads the difference here, so the instructions a
//! program becomes are the same on both.

use faun_core::ir::Program;

use super::{CSTACK_TOP, HOOK_EXIT, LOAD, globals_offset, nes};

/// A machine a 6502 sits in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Machine {
    /// cc65's simulator.
    Sim65,
    /// The Nintendo Entertainment System, as a cartridge without a mapper.
    Nes,
}

impl Machine {
    /// What a command line and a message call it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Sim65 => "mos6502-sim65",
            Self::Nes => "mos6502-nes",
        }
    }

    /// Where the data a program only reads begins.
    pub(crate) const fn data_start(self) -> u16 {
        match self {
            Self::Sim65 => LOAD,
            Self::Nes => nes::DATA,
        }
    }

    /// Where the globals lie while the program runs: after the data in an
    /// image loaded into memory, and in memory of their own where the image
    /// is only read.
    pub(crate) fn globals_start(self, program: &Program) -> usize {
        match self {
            Self::Sim65 => usize::from(LOAD) + globals_offset(program),
            Self::Nes => usize::from(nes::GLOBALS),
        }
    }

    /// Where the code begins: after everything the image holds before it.
    pub(crate) fn origin(self, program: &Program) -> usize {
        match self {
            Self::Sim65 => self.globals_start(program) + program.globals().len(),
            // What the globals start as follows the data, to be copied out.
            Self::Nes => usize::from(nes::DATA) + program.data().len() + program.globals().len(),
        }
    }

    /// Where the code may reach to, and no further.
    pub(crate) const fn code_end(self) -> usize {
        match self {
            Self::Sim65 => 0x1_0000,
            Self::Nes => nes::VECTORS,
        }
    }

    /// Where the heap starts, in an image whose code ends at `image_end`:
    /// past the image where the image is in the memory a program writes,
    /// and past the globals where it is not. On an even address, where
    /// every object's is.
    pub(crate) fn heap_start(self, program: &Program, image_end: usize) -> usize {
        match self {
            Self::Sim65 => image_end.next_multiple_of(2),
            Self::Nes => {
                (self.globals_start(program) + program.globals().len()).next_multiple_of(2)
            }
        }
    }

    /// The top of the frames, which grow down from it toward the heap.
    pub(crate) const fn frames_top(self) -> u16 {
        match self {
            Self::Sim65 => CSTACK_TOP - 0x0100,
            Self::Nes => nes::RAM_END,
        }
    }

    /// Where a jump with a status in `A` ends the program.
    pub(crate) const fn exit_address(self) -> u16 {
        match self {
            Self::Sim65 => HOOK_EXIT,
            Self::Nes => nes::HALT,
        }
    }

    /// The bytes of hardware stack a program may push. An interrupt pushes
    /// where it arrives, so a machine that has one keeps room for it.
    pub(crate) const fn usable_stack(self) -> u32 {
        match self {
            Self::Sim65 => super::calls::STACK,
            Self::Nes => super::calls::STACK - nes::INTERRUPT_PUSHES,
        }
    }

    /// What lies below the frames, as a message says it.
    pub(crate) const fn below_the_frames(self) -> &'static str {
        match self {
            Self::Sim65 => "the end of the image",
            Self::Nes => "the globals",
        }
    }

    /// What an image may not grow past, as a message says it.
    pub(crate) const fn image_limit(self) -> &'static str {
        match self {
            Self::Sim65 => "the 64 KiB the machine addresses",
            Self::Nes => "the 32 KiB a cartridge without a mapper holds",
        }
    }

    /// Whether a program says what went wrong on a stream before it ends.
    pub(crate) const fn has_streams(self) -> bool {
        matches!(self, Self::Sim65)
    }
}
