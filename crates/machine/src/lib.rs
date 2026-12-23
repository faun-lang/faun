//! Machine IR, its optimization passes and the interface to each target.
//!
//! Source-language policy lives in the sibling `faun-frontend` crate, and
//! Barb, the shared functional core, in `faun-barb`: this crate says what
//! Barb is told of a target, and takes the [`barb::Optimized`] program from
//! there, as `faun-driver` hands it on. [`ir`] decides how a value is
//! held, while [`platform`] describes what a target answers for. A target is
//! a separate crate implementing [`targets::Target`].

pub mod ir;
pub mod platform;
#[cfg(any(test, feature = "test-support"))]
pub mod programs;
pub mod targets;

/// Optimize a frontend's Barb for the target `routines` describe: Barb's
/// schedule, told of the target only what [`ir::barb_target`] says.
///
/// # Panics
/// Where `program` is not a valid Barb program, which is the frontend's
/// mistake.
#[must_use]
pub fn optimize(program: barb::Program, routines: &platform::Routines) -> barb::Optimized {
    let target = ir::barb_target(&program, routines);
    barb::optimize(program, &target)
}

/// Lower a Barb program optimized for the target to machine IR and run the machine
/// optimization passes: the middle stage of compiling, between a frontend's
/// Barb and a target's image.
///
/// # Errors
///
/// Names what the machine tier cannot represent.
pub fn lower_to_machine_ir(
    program: &barb::Optimized,
    routines: &platform::Routines,
) -> Result<ir::Program, String> {
    lower_to_machine_ir_watched(program, routines, &mut |_, _| {})
}

/// The passes [`lower_to_machine_ir`] runs, in order.
pub const MACHINE_PASSES: [&str; 26] = [
    "lower",
    "unbuilt-joins",
    "fronts",
    "agreed-params",
    "simplify",
    "steady-words",
    "index-sums",
    "common",
    "hoist",
    "echoes",
    "prune",
    "unread-params",
    "append-arms",
    "orders",
    "join-ifs",
    "thread",
    "guarded-naturals",
    "branch-bounds",
    "chains",
    "select-compares",
    "late-fields",
    "in-range",
    "called-loops",
    "unroll",
    "reduce",
    "accumulate",
];

/// [`lower_to_machine_ir`], passing each of [`MACHINE_PASSES`] and the
/// program it produced to `watch`.
///
/// # Errors
///
/// Names what the machine tier cannot represent.
pub fn lower_to_machine_ir_watched(
    program: &barb::Optimized,
    routines: &platform::Routines,
    watch: ir::Watch<'_>,
) -> Result<ir::Program, String> {
    lower_watching(program, routines, watch, None)
}

/// Lower a program while recording its value layouts.
///
/// # Errors
/// Names what the machine tier cannot represent.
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
    let optimized = ir::optimize_lowering(
        &lowered,
        Some(routines.word()),
        routines.length().high,
        watch,
    );
    let accumulated = ir::accumulate_if_needed(&optimized).unwrap_or(optimized);
    watch("accumulate", &accumulated);
    Ok(accumulated)
}

/// [`lower_to_machine_ir`], for a Barb program built by hand and optimized
/// by no more than the steps a test ran: what a test of a shape the
/// schedule would have rewritten lowers.
#[cfg(test)]
pub(crate) fn lower_built_to_machine_ir(
    program: &barb::Program,
    routines: &platform::Routines,
) -> Result<ir::Program, String> {
    lower_to_machine_ir(&ir::built(program, routines), routines)
}
