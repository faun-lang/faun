//! `AArch64` machine code in a self-signed Mach-O image for macOS.
//!
//! dyld starts the image and loads libSystem, from which nothing is called:
//! the program asks the kernel itself with `svc #0x80`. Below the machine
//! IR every target shares, the code is selected and its registers
//! allocated as on x86-64, by the shared allocator, then lowered to
//! `AArch64` instructions, encoded, and laid out in the image. The crate's
//! README says what differs from x86-64, and how it measures.

mod encode;
mod jumps;
mod machine;
mod macho;
mod runs;
mod select;
#[cfg(all(test, runs_images))]
mod tests;

use faun_core::ir::{DataId, Program};
use faun_core::targets::{Favour, SymbolTable, Target, startup_parameters, write_image};
use std::{
    io,
    path::{Path, PathBuf},
};

pub(crate) const WORD_BITS: u16 = 64;

/// Parameters a call passes in registers, x0 to x7.
pub(crate) const ARG_COUNT: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Aarch64Macos;

/// The routines this target answers for: the streams, files, exit, heap
/// and arguments, the kernel's generator, and the monotonic clock.
const PROVIDES: &[&str] = &[
    "fd_put!",
    "fd_read!",
    "fd_open!",
    "fd_close!",
    "exit!",
    "write_fd!",
    "read_fd!",
    "open_at!",
    "write!",
    "read_byte!",
    "grow",
    "argc",
    "argv",
    "random_fill!",
    "random!",
    "clock_now!",
    "clock_sleep!",
];

impl Target for Aarch64Macos {
    fn name(&self) -> &'static str {
        "aarch64-macos"
    }

    fn word(&self) -> u16 {
        WORD_BITS
    }

    /// A process is given the low 47 bits of address.
    fn address(&self) -> u16 {
        47
    }

    fn provides(&self) -> &'static [&'static str] {
        PROVIDES
    }

    /// Every `AArch64` processor has scalar binary32 and binary64
    /// arithmetic, correctly rounded to nearest-even with exceptions
    /// masked, as a process starts.
    fn floats(&self) -> bool {
        true
    }

    fn shifts_by_register(&self) -> bool {
        true
    }

    /// `umulh` answers the high word of a product.
    fn multiplies_wide(&self) -> bool {
        true
    }

    /// `adcs` and `sbcs` carry from one digit to the next in the flags.
    fn runs_digits(&self) -> bool {
        true
    }

    /// `rbit` and `clz` count zeros at either end.
    fn counts(&self) -> barb::Counts {
        barb::Counts::NONE
            .with(barb::Count::TrailingZeros)
            .with(barb::Count::LeadingZeros)
    }

    fn limits(&self, program: &Program) -> Result<(), String> {
        startup_parameters(program, "aarch64-macos")
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        self.emit_with(program, Favour::Speed, SymbolTable::Omitted)
    }

    fn emit_with(&self, program: &Program, favour: Favour, symbols: SymbolTable) -> Vec<u8> {
        let held = arguments_slot(program);
        let (program, arguments) = held
            .as_ref()
            .map_or((program, None), |(held, slot)| (held, Some(*slot)));
        let allocated = select::select_and_allocate(program, favour, arguments)
            .expect("accepted machine IR has an aarch64 allocation");
        let code = encode::encode(&allocated);
        macho::image(&code, program, symbols)
    }

    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, "", image, true)
    }
}

/// A program whose entry is handed its arguments, with two words of
/// globals its start keeps their count and where they lie in, as dyld
/// hands them in registers.
fn arguments_slot(program: &Program) -> Option<(Program, DataId)> {
    let entry = program.entry();
    let asks = program.parameter_names(entry).next().is_some();
    asks.then(|| {
        let mut held = program.clone();
        let slot = held.global(&[0; 16]);
        (held, slot)
    })
}
