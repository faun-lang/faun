//! `AArch64` machine code in a self-signed Mach-O image for macOS.
//!
//! dyld starts the image and loads libSystem. The optional `NoGFX` probe
//! binds one target-owned adapter; regular programs call no libraries. The program makes system calls itself with `svc #0x80`. The
//! crate's README says what differs from x86-64 and how the crate is
//! measured.

mod encode;
mod jumps;
mod machine;
mod macho;
mod runs;
mod select;
#[cfg(all(test, runs_images))]
mod tests;

use faun_core::ir::{DataId, Program};
use faun_core::targets::{Favour, LINUX, SymbolTable, Target, startup_parameters, write_image};
use std::{
    io,
    path::{Path, PathBuf},
};

pub(crate) const WORD_BITS: u16 = 64;

/// A call passes this many parameters in registers, x0 to x7.
pub(crate) const ARG_COUNT: usize = 8;

const ROUTINES: [&str; LINUX.len() + 2] = {
    let mut routines = [""; LINUX.len() + 2];
    let mut at = 0;
    while at < LINUX.len() {
        routines[at] = LINUX[at];
        at += 1;
    }
    routines[at] = "nogfx_probe!";
    routines[at + 1] = "nogfx_submit_probe!";
    routines
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Aarch64Macos;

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

    /// The host provides what Linux provides, but the poller uses `kqueue`
    /// and `kevent` here.
    fn provides(&self) -> &'static [&'static str] {
        &ROUTINES
    }

    /// Every `AArch64` processor has scalar binary32 and binary64
    /// arithmetic, correctly rounded to nearest-even with exceptions
    /// masked when a process starts.
    fn floats(&self) -> bool {
        true
    }

    fn shifts_by_register(&self) -> bool {
        true
    }

    /// `umulh` returns the high word of a product.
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
        let extended = arguments_slot(program);
        let (program, arguments) = extended
            .as_ref()
            .map_or((program, None), |(extended, slot)| (extended, Some(*slot)));
        let allocated = select::select_and_allocate(program, favour, arguments)
            .expect("accepted machine IR has an aarch64 allocation");
        let code = encode::encode(&allocated);
        macho::image(&code, program, symbols)
    }

    fn write(&self, image: &[u8], output: &Path) -> io::Result<PathBuf> {
        write_image(output, "", image, true)
    }
}

/// dyld passes the arguments' count and address in registers, so the start
/// keeps them in two words of globals.
fn arguments_slot(program: &Program) -> Option<(Program, DataId)> {
    let entry = program.entry();
    let takes_arguments = program.parameter_names(entry).next().is_some();
    takes_arguments.then(|| {
        let mut extended = program.clone();
        let slot = extended.global(&[0; 16]);
        (extended, slot)
    })
}
