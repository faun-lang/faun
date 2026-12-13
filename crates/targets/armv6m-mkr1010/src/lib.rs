//! Thumb machine code for an Arduino MKR `WiFi` 1010, whose processor is an
//! Arm Cortex-M0+ with no operating system.
//!
//! A program reads and writes the chip's registers through `peek!` and
//! `poke!` routines that only the host module can call. Everything about a
//! light or a timer is Faun code in `targets/armv6m-mkr1010/host.fn`, which also
//! offers programs the registers, but not the memory. The code generator is
//! `faun_thumb`, and this crate is what is the board's own.

mod image;
#[cfg(test)]
mod tests;

use faun_machine::ir::Program;
use faun_machine::ir::natural::{Heap, WordAccess};
use faun_machine::targets::{Instructions, Target, write_image};
use std::io;
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Armv6mMkr1010;

impl Target for Armv6mMkr1010 {
    fn call_abi(&self) -> faun_machine::targets::CallAbi {
        faun_thumb::CALL_ABI
    }

    fn name(&self) -> &'static str {
        "armv6m-mkr1010"
    }

    fn word(&self) -> u16 {
        faun_thumb::WORD_BITS
    }

    fn provides(&self, routine: &str) -> bool {
        faun_thumb::performs(routine)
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

    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, ".bin", image, false)
    }
}
