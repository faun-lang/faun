//! Machine IR, its optimization passes and the interface to each target.
//!
//! A program arrives here as Barb, the shared functional core, which is defined
//! in `faun-barb`. The `faun-frontend` crate handles the source language. This
//! crate gives Barb the facts it needs about a target, and `faun-driver` passes
//! back the [`barb::Optimized`] program. [`ir`] decides how each value is
//! stored, and [`platform`] describes what a target provides. Each target is a
//! separate crate that implements [`targets::Target`].

pub mod ir;
pub mod platform;
#[cfg(any(test, feature = "test-support"))]
pub mod programs;
pub mod targets;

/// Optimizes a frontend's Barb for the target that `routines` describe.
///
/// Barb's passes know only the facts about the target that [`ir::barb_target`]
/// returns.
///
/// # Panics
///
/// Panics if `program` isn't valid Barb, which is a bug in the frontend.
#[must_use]
pub fn optimize(program: barb::Program, routines: &platform::Routines) -> barb::Optimized {
    let target = ir::barb_target(&program, routines);
    barb::optimize(program, &target)
}

/// Lowers an optimized Barb program to machine IR and runs the machine
/// optimization passes.
///
/// The program must have been optimized for the same target.
///
/// # Errors
///
/// Returns a message naming what machine IR can't represent.
pub fn lower_to_machine_ir(
    program: &barb::Optimized,
    routines: &platform::Routines,
) -> Result<ir::Program, String> {
    lower_to_machine_ir_watched(program, routines, &mut |_, _| {})
}

/// Returns the names of the passes that [`lower_to_machine_ir`] runs, in order.
pub fn pass_names() -> impl Iterator<Item = &'static str> {
    std::iter::once("lower").chain(ir::pass_names())
}

/// Does the same as [`lower_to_machine_ir`], and calls `watch` after each pass
/// with the pass's name and the program it produced.
///
/// The names are those of [`pass_names`].
///
/// # Errors
///
/// Returns a message naming what machine IR can't represent.
pub fn lower_to_machine_ir_watched(
    program: &barb::Optimized,
    routines: &platform::Routines,
    watch: ir::Watch<'_>,
) -> Result<ir::Program, String> {
    lower_watching(program, routines, watch, None)
}

/// Lowers a program and records its value layouts in `report`.
///
/// # Errors
///
/// Returns a message naming what machine IR can't represent.
pub fn lower_to_machine_ir_reported(
    program: &barb::Optimized,
    routines: &platform::Routines,
    report: &mut ir::Report,
) -> Result<ir::Program, String> {
    lower_watching(program, routines, &mut |_, _| {}, Some(report))
}

fn lower_watching(
    program: &barb::Optimized,
    routines: &platform::Routines,
    watch: ir::Watch<'_>,
    report: Option<&mut ir::Report>,
) -> Result<ir::Program, String> {
    let lowered = ir::lower_reporting(program, routines, report)?;
    ir::validate_between_passes(&lowered)?;
    watch("lower", &lowered);
    let machine = ir::Lowered {
        word: Some(routines.word()),
        longest_list: routines.length().high,
    };
    Ok(ir::optimize_lowering(lowered, machine, watch))
}

/// Lowers a Barb program that a test built by hand. Only the steps that the
/// test ran have been applied, so a test can use a shape that Barb's own passes
/// would rewrite.
#[cfg(test)]
pub(crate) fn lower_built_to_machine_ir(
    program: &barb::Program,
    routines: &platform::Routines,
) -> Result<ir::Program, String> {
    lower_to_machine_ir(&ir::built(program, routines), routines)
}
