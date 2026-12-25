//! Sequences the Faun compiler's stages, from source to image.
//!
//! ```text
//! source → faun-frontend → Barb → barb::optimize → faun-machine → machine IR → target → image
//! ```
//!
//! Each stage is a crate that knows nothing of the next. The frontend sees a
//! target only as a [`Platform`], and the machine tier and the targets never
//! see source. This crate depends on no target, so the command chooses the
//! targets and back ends, and a target's own tests can run the whole pipeline.

mod expectations;
pub mod memory;
#[cfg(feature = "test-support")]
pub mod test_support;

pub use expectations::{Ran, Report, test};

use faun_diagnostics::Diagnostic;
use faun_diagnostics::commands::refused_by_target;
use faun_frontend::Snapshot;
use faun_frontend::platform::Platform;
use faun_machine::ir;
use faun_machine::targets::{SymbolTable, Target};

/// Compiles against the standard library and the target's host checked when
/// this crate was built, rather than check them again for each program.
/// `FAUN_LIBRARY` still selects sources on disk.
pub fn load_standard() {
    static LIBRARIES: &[Snapshot] = include!(concat!(env!("OUT_DIR"), "/snapshots.rs"));
    faun_frontend::use_snapshots(LIBRARIES);
}

/// Describes `target` to the frontend.
#[must_use]
pub fn platform(target: &dyn Target) -> Platform {
    Platform::new(target.name()).with_longest_list(target.routines().length().high)
}

/// Optimizes Barb from the frontend for `target`.
///
/// # Panics
/// Panics if the frontend passed a program that Barb rejects.
#[must_use]
pub fn optimize(barb: barb::Program, target: &dyn Target) -> barb::Optimized {
    faun_machine::optimize(barb, &target.routines())
}

/// Optimize Barb while inspecting each target-independent transformation.
///
/// # Panics
/// Panics for invalid Barb, as [`optimize`] does.
#[must_use]
pub fn optimize_watched(
    program: barb::Program,
    target: &dyn Target,
    watch: &mut dyn FnMut(&'static str, &barb::Program),
) -> barb::Optimized {
    let platform = ir::barb_target(&program, &target.routines());
    barb::optimize_watched(program, &platform, watch)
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
    faun_machine::lower_to_machine_ir(barb, &target.routines()).map_err(Diagnostic::compiler_bug)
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
    faun_machine::lower_to_machine_ir_watched(barb, &target.routines(), watch)
        .map_err(Diagnostic::compiler_bug)
}

/// Compiles an application's Barb to an image for `target`.
///
/// # Errors
/// Reports what the machine tier or the target cannot represent.
pub fn compile_barb(
    barb: barb::Program,
    target: &dyn Target,
    symbols: SymbolTable,
) -> Result<Vec<u8>, Diagnostic> {
    let optimized = optimize(barb, target);
    let machine = lower_to_machine_ir(&optimized, target)?;
    drop(optimized);
    target
        .compile_machine_ir_with(machine, symbols)
        .map_err(refused_by_target)
}

/// Record the choices made during optimization, lowering and target preparation.
///
/// # Errors
/// Reports what the machine tier or the target cannot represent.
pub fn report(
    barb: barb::Program,
    target: &dyn Target,
    report: &mut ir::Report,
) -> Result<(), Diagnostic> {
    let optimized = optimize(barb, target);
    report.variants(optimized.program());
    let machine =
        faun_machine::lower_to_machine_ir_reported(&optimized, &target.routines(), report)
            .map_err(Diagnostic::compiler_bug)?;
    target
        .prepare_reported(&machine, report)
        .map_err(refused_by_target)
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use faun_machine::platform::Routines;

    fn regex() -> std::path::PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/regex.fn")
    }

    /// Each function with a site, as its name, file and line.
    fn sites(platform: &Platform) -> Vec<(String, String, u32)> {
        let program = faun_frontend::lower_to_barb(&regex(), platform).unwrap();
        let routines = Routines::builtin();
        let optimized = faun_machine::optimize(program, &routines);
        let machine = faun_machine::lower_to_machine_ir(&optimized, &routines).unwrap();
        machine
            .functions()
            .iter()
            .filter_map(|function| {
                let at = machine.places().line(function.written?)?;
                let name = machine.name(function.name).to_owned();
                Some((name, machine.places().path(at.file).to_string(), at.line))
            })
            .collect()
    }

    #[test]
    fn machine_functions_keep_the_sites_barb_recorded() {
        let platform = Platform::new("x86_64-linux");
        assert_eq!(sites(&platform), []);

        let sites = sites(&platform.with_source_locations());
        let line = sites
            .iter()
            .find_map(|(name, file, line)| {
                (name == "Regex.derive" && Path::new(file) == regex().canonicalize().unwrap())
                    .then_some(*line)
            })
            .unwrap_or_else(|| panic!("no site for Regex.derive in {sites:?}"));
        let source = std::fs::read_to_string(regex()).unwrap();
        let before = usize::try_from(line - 1).unwrap();
        let defined = source.lines().nth(before).unwrap();
        assert!(defined.trim_start().starts_with("derive("), "{defined}");
    }

    /// The line of each call of `Regex.derive` that source wrote in the
    /// example.
    fn derive_lines(platform: &Platform) -> Vec<u32> {
        let program = faun_frontend::lower_to_barb(&regex(), platform).unwrap();
        let routines = Routines::builtin();
        let optimized = faun_machine::optimize(program, &routines);
        let machine = faun_machine::lower_to_machine_ir(&optimized, &routines).unwrap();
        let example = regex().canonicalize().unwrap();
        let bodies = machine.functions().iter().filter_map(ir::Function::body);
        bodies
            .flat_map(|body| machine.every(body))
            .filter_map(|op| match op {
                &ir::Op::Call { function, .. } => {
                    let at = machine.line(*op, &[])?;
                    let derive = machine.name(machine.function(function).name) == "Regex.derive";
                    let here = Path::new(&*machine.places().path(at.file)) == example;
                    (derive && here).then_some(at.line)
                }
                _ => None,
            })
            .collect()
    }

    #[test]
    fn machine_calls_keep_the_lines_barb_recorded() {
        let platform = Platform::new("x86_64-linux");
        assert_eq!(derive_lines(&platform), []);

        let lines = derive_lines(&platform.with_source_locations());
        assert!(!lines.is_empty());
        let source = std::fs::read_to_string(regex()).unwrap();
        for line in lines {
            let before = usize::try_from(line - 1).unwrap();
            let written = source.lines().nth(before).unwrap();
            assert!(written.contains("derive("), "{line}: {written}");
        }
    }

    #[test]
    fn lowers_entry_to_machine_ir() {
        let entry = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/main.fn");
        let platform = Platform::new("x86_64-linux");
        let program = faun_frontend::lower_to_barb(&entry, &platform).unwrap();
        for bits in [16, 32, 64] {
            let routines = Routines::builtin().with_word(bits);
            let optimized = faun_machine::optimize(program.clone(), &routines);
            let machine = faun_machine::lower_to_machine_ir(&optimized, &routines).unwrap();
            assert_eq!(machine.parameter_names(machine.entry()).count(), 0);
            // A status is a byte, so the program reduces the count modulo 256
            // where it requests that, not by whatever the target keeps.
            // The count is the length of the list `args!` builds, so where
            // it is held depends on that list; the status is what exit! gets.
            let rendered = machine.render();
            let status = rendered
                .lines()
                .find_map(|line| {
                    let (value, rest) = line.trim().split_once(": 0..255 = convert ")?;
                    rest.ends_with(" to 0..255").then_some(value)
                })
                .unwrap_or_else(|| panic!("no conversion to a byte\n{rendered}"));
            assert!(
                rendered.contains(&format!("call exit!({status})")),
                "{rendered}"
            );
        }
    }
}
