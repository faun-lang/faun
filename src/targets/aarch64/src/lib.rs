//! `AArch64` machine code in a self-signed Mach-O image for macOS.
//!
//! dyld starts the image and loads libSystem. The program makes system calls
//! itself with `svc #0x80`, and calls a library's function, such as
//! `AppKit`'s, only for what the system offers no call for. The crate's README
//! says what differs from x86-64 and how the crate is tested.

mod encode;
mod import;
mod machine;
mod macho;
mod runs;
mod select;
mod system;
#[cfg(all(test, target_os = "macos", target_arch = "aarch64"))]
mod tests;

use faun_machine::ir::Program;
use faun_machine::targets::{ImageFile, Instructions, SymbolTable, Target, Tuning, find_routine};

pub(crate) const WORD_BITS: u16 = 64;

/// A call passes this many parameters in registers, x0 to x7.
pub(crate) const ARG_COUNT: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Aarch64Macos;

impl Target for Aarch64Macos {
    fn call_abi(&self) -> faun_machine::targets::CallAbi {
        select::CALL_ABI
    }

    fn name(&self) -> &'static str {
        "aarch64-macos"
    }

    fn title(&self) -> &'static str {
        "macOS"
    }

    fn word(&self) -> u16 {
        WORD_BITS
    }

    /// A process is given the low 47 bits of address.
    fn address(&self) -> u16 {
        47
    }

    fn provides(&self, routine: &str) -> bool {
        find_routine(system::ROUTINES, routine).is_some()
    }

    fn instructions(&self) -> Instructions {
        Instructions {
            shifts: faun_machine::ir::RegisterShifts::Supported,
            wide_product: true, // umulh
            digit_runs: true,   // adcs and sbcs
            select: true,       // csel
            floats: true,
            // fmadd is in the base instruction set.
            fused: faun_machine::platform::Fused::Native,
            counts: barb::Counts::NONE
                .with(barb::Count::TrailingZeros)
                .with(barb::Count::LeadingZeros),
            swaps_bytes: false,
            blocks: faun_machine::ir::block::Native::Nothing,
            truncates: false,
            integral: false,
        }
    }

    fn tuning(&self) -> Tuning {
        Tuning {
            packed_bytes: None,
            prefer_select: false,
            reuse_quotient: true,
            constant_division_bits: WORD_BITS,
            software_division: false,
            joined_reads: 0,
            written_products: None,
        }
    }

    fn emit(&self, program: &Program) -> Vec<u8> {
        self.emit_with(program, SymbolTable::Omitted)
    }

    fn emit_with(&self, program: &Program, symbols: SymbolTable) -> Vec<u8> {
        let mut selected =
            select::select(program).expect("accepted machine IR has an aarch64 selection");
        // dyld passes the arguments' count and address and the environment's
        // address in registers, so the start keeps them in three words of
        // globals for the program to read. A fourth is the program's own, which
        // `set_tried!` sets.
        // dyld writes the address of each imported function to a word of
        // globals, which the program calls through.
        let imports = selected.imports();
        let extended;
        let program = if selected.reads_arguments() || !imports.is_empty() {
            let mut with_slots = program.clone();
            if selected.reads_arguments() {
                selected.arguments = Some(with_slots.global(&[0; 32]));
            }
            if !imports.is_empty() {
                let table = vec![0; imports.functions.len() * 8];
                selected.import_table = Some(with_slots.global(&table));
            }
            extended = with_slots;
            &extended
        } else {
            program
        };
        let allocated =
            select::allocate(&selected).expect("accepted machine IR has an aarch64 allocation");
        let code = encode::encode(&allocated);
        let bound = selected.import_table.map(|table| macho::Bound {
            imports: &imports,
            table,
        });
        macho::image(&code, program, symbols, bound)
    }

    fn image_file(&self) -> ImageFile {
        ImageFile::Executable("")
    }
}
