//! The Faun compiler core, down to the tier a target reads.
//!
//! Source-language policy lives in the sibling `faun-frontend` crate, and
//! Barb, the shared functional core, in `faun-barb`: this crate says what
//! Barb is told of a target, and takes the [`barb::Optimized`] program from
//! there, as `faun-driver` hands it on. [`ir`] decides how a value is
//! held, while [`platform`] describes what a target answers for. A target is
//! a separate crate implementing [`targets::Target`].

pub mod ir;
pub mod platform;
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
    let prepared = ir::Prepared::new(program, routines);
    let lowered = spread(prepared.build_with_arguments()?, routines);
    ir::validate(&lowered)?;
    let optimized = ir::optimize(&lowered);
    // A program that reads only how many arguments it has keeps no call
    // making them a list, and is lowered again without one, so that what
    // it holds is what it would have held counting them.
    let argument_builder_index = optimized
        .functions()
        .iter()
        .position(|function| optimized.name(function.name) == ir::BUILD_ARGUMENTS);
    if let Some(argument_builder_index) = argument_builder_index
        && !optimized.calls(ir::FunctionId::at(argument_builder_index))
    {
        let counted = spread(prepared.counted()?, routines);
        ir::validate(&counted)?;
        return Ok(ir::optimize(&counted));
    }
    Ok(optimized)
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

/// `program` with each cell answered only to be destructured answered as its
/// fields, for a target whose word is wide enough to hold them in registers:
/// see [`ir::spread`].
fn spread(program: ir::Program, routines: &platform::Routines) -> ir::Program {
    if routines.word() >= 32 {
        ir::spread(&program)
    } else {
        program
    }
}
