//! Thumb machine code for an Arduino MKR `WiFi` 1010, whose processor is an
//! Arm Cortex-M0+ with no operating system.
//!
//! A program reads and writes the chip's registers through `peek!` and
//! `poke!` routines that only the host module can call. Everything about a
//! light or a timer is Faun code in `hosts/armv6m-mkr1010.fn`, which also
//! offers programs the registers, but not the memory. The code generator is
//! `faun_thumb`, and this crate is what is the board's own.

mod image;
#[cfg(test)]
mod tests;

use faun_core::ir::Program;
use faun_core::ir::natural::{Heap, WordAccess};
use faun_core::platform::Routines;
use faun_core::targets::{Target, write_image};
use std::io;
use std::path::{Path, PathBuf};

const PROVIDED: &[&str] = &[
    "exit!",
    "heap_start",
    "heap_bytes",
    "peek8!",
    "peek16!",
    "peek32!",
    "poke8!",
    "poke16!",
    "poke32!",
    "wait_interrupt!",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Armv6mMkr1010;

impl Target for Armv6mMkr1010 {
    fn name(&self) -> &'static str {
        "armv6m-mkr1010"
    }

    fn word(&self) -> u16 {
        faun_thumb::WORD_BITS
    }

    fn provides(&self) -> &'static [&'static str] {
        PROVIDED
    }

    fn heap(&self) -> Heap {
        Heap::Owned
    }

    fn word_access(&self) -> WordAccess {
        WordAccess::Aligned
    }

    fn shifts_by_register(&self) -> bool {
        true
    }

    fn routines(&self) -> Routines {
        let mut routines = Routines::builtin()
            .only(self.provides())
            .with_word(self.word())
            .with_address(self.address());
        for routine in faun_thumb::device_routines() {
            routines.push(routine);
        }
        routines
    }

    fn limits(&self, program: &Program) -> Result<(), String> {
        if let Some(name) = program.parameter_names(program.entry()).next() {
            return Err(format!(
                "{} cannot supply entry parameter 0 `{name}`",
                self.name()
            ));
        }
        image::image(program).map(|_| ())
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        image::image(program).expect("an accepted program fits the board")
    }

    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, ".bin", image, false)
    }
}
