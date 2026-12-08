//! Sequences the Faun compiler's stages, from source to image.
//!
//! ```text
//! source → faun-frontend → Barb → barb::optimize → faun-core → machine IR → target → image
//! ```
//!
//! Each stage is a crate that knows nothing of the next. The frontend sees a
//! target only as a [`Platform`], and the machine tier and the targets never
//! see source. This crate depends on no target, so the command chooses the
//! targets and back ends, and a target's own tests can run the whole pipeline.

use faun_core::ir;
use faun_core::targets::{Favour, SymbolTable, Target};
use faun_frontend::Diagnostic;
use faun_frontend::platform::Platform;

/// Describes `target` to the frontend.
#[must_use]
pub fn platform(target: &dyn Target) -> Platform {
    Platform::new(target.name())
}

/// Optimizes Barb from the frontend for `target`.
///
/// # Panics
/// Panics if the frontend passed a program that Barb rejects.
#[must_use]
pub fn optimize(barb: barb::Program, target: &dyn Target) -> barb::Optimized {
    faun_core::optimize(barb, &target.routines())
}

/// Lowers optimized Barb to the machine IR that `target` compiles.
///
/// # Errors
/// Reports what the machine tier cannot represent. Barb has no source
/// locations, so the error names only what it found.
pub fn lower_to_machine_ir(
    barb: &barb::Optimized,
    target: &dyn Target,
) -> Result<ir::Program, Diagnostic> {
    faun_core::lower_to_machine_ir(barb, &target.routines()).map_err(Diagnostic::compiler_bug)
}

/// [`lower_to_machine_ir`], passing each pass's name and the program it
/// produced to `watch`.
///
/// # Errors
/// Reports what the machine tier cannot represent.
pub fn lower_to_machine_ir_watched(
    barb: &barb::Optimized,
    target: &dyn Target,
    watch: ir::Watch<'_>,
) -> Result<ir::Program, Diagnostic> {
    faun_core::lower_to_machine_ir_watched(barb, &target.routines(), watch)
        .map_err(Diagnostic::compiler_bug)
}

/// Compiles an application's Barb to an image for `target`.
///
/// # Errors
/// Reports what the machine tier or the target cannot represent.
pub fn compile_barb(
    barb: barb::Program,
    target: &dyn Target,
    favour: Favour,
    symbols: SymbolTable,
) -> Result<Vec<u8>, Diagnostic> {
    let machine = lower_to_machine_ir(&optimize(barb, target), target)?;
    target
        .compile_machine_ir_with(&machine, favour, symbols)
        .map_err(Diagnostic::new)
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use faun_core::platform::Routines;

    #[test]
    fn lowers_entry_to_machine_ir() {
        let entry = Path::new(env!("CARGO_MANIFEST_DIR")).join("../frontend/examples/main.fn");
        let platform = Platform::new("x86_64-linux");
        let program = faun_frontend::lower_to_barb(&entry, &platform).unwrap();
        for bits in [16, 32, 64] {
            let routines = Routines::builtin().with_word(bits);
            let optimized = faun_core::optimize(program.clone(), &routines);
            let machine = faun_core::lower_to_machine_ir(&optimized, &routines).unwrap();
            assert_eq!(machine.parameter_names(machine.entry()).count(), 0);
            // A status is a byte, so the program reduces the count modulo 256
            // where it requests that, not by whatever the target keeps.
            let rendered = machine.render();
            assert!(rendered.contains("= convert v0 to 0..255"), "{rendered}");
            assert!(rendered.contains("call exit!(v1)"), "{rendered}");
        }
    }
}
