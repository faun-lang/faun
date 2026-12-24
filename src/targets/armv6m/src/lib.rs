//! Thumb machine code for an Arduino MKR `WiFi` 1010, whose processor is an
//! Arm Cortex-M0+ with no operating system.
//!
//! A program reads and writes the chip's registers through `peek!` and
//! `poke!` routines that only the host module can call. Everything about a
//! light or a timer is Faun code in `targets/armv6m-mkr1010/host.fn`, which also
//! offers programs the registers, but not the memory.

mod assembler;
mod divide;
mod image;
mod lower;
mod select;
mod system;
#[cfg(test)]
mod tests;

use assembler::Assembler;
use lower::StackUse;
use select::WORD_BITS;

use faun_machine::ir::Program;
use faun_machine::ir::natural::{Heap, WordAccess};
use faun_machine::targets::code::Label;
use faun_machine::targets::{ImageFile, Instructions, Target, find_routine};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Armv6mMkr1010;

impl Target for Armv6mMkr1010 {
    fn call_abi(&self) -> faun_machine::targets::CallAbi {
        CALL_ABI
    }

    fn name(&self) -> &'static str {
        "armv6m-mkr1010"
    }

    fn title(&self) -> &'static str {
        "MKR1010"
    }

    fn word(&self) -> u16 {
        WORD_BITS
    }

    fn provides(&self, routine: &str) -> bool {
        find_routine(system::ROUTINES, routine).is_some()
    }

    fn heap(&self) -> Heap {
        Heap::Owned
    }

    fn word_access(&self) -> WordAccess {
        WordAccess::Aligned
    }

    fn instructions(&self) -> Instructions {
        Instructions {
            shifts: faun_machine::ir::RegisterShifts::Supported,
            ..Instructions::default()
        }
    }

    fn limits(&self, program: &Program) -> Result<(), String> {
        image::image(program).map(|_| ())
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        image::image(program).expect("an accepted program fits the board")
    }

    fn image_file(&self) -> ImageFile {
        ImageFile::Data(".bin")
    }
}

#[derive(Debug)]
struct Generated {
    asm: Assembler,
    entry: Label,
    /// The image binds this to code that ends the program with the status
    /// in r0.
    stop: Label,
    stack: StackUse,
}

/// `program` must be one the target accepts.
///
/// # Errors
/// Reports code the allocator cannot place, which is a compiler bug.
fn generate(program: &Program) -> Result<Generated, String> {
    let mut asm = Assembler::default();
    let routines = lower::Routines {
        stop: asm.label(),
        divide: asm.label(),
    };
    let selected = select::select(program);
    let lowered = lower::lower(program, &selected, routines, &mut asm)?;
    asm.bind(routines.divide);
    if lowered.divides {
        divide::divide(&mut asm);
    }
    Ok(Generated {
        asm,
        entry: lowered.entry,
        stop: routines.stop,
        stack: lowered.stack,
    })
}

const CALL_ABI: faun_machine::targets::CallAbi = faun_machine::targets::CallAbi::Registers {
    arguments: select::CALL_REGISTERS.len(),
    results: select::CALL_REGISTERS.len(),
};
