//! The Faun compiler core, down to the tier a target reads.
//!
//! Source-language policy lives in the sibling `faun-frontend` crate, and
//! Barb, the shared functional core, in `faun-barb`: this crate takes an
//! optimized [`barb::Program`] from there, as `faun-driver` hands it on. [`ir`] decides how a value is
//! held, while [`platform`] describes what a target answers for. A target is
//! a separate crate implementing [`targets::Target`].

pub mod ir;
pub mod platform;
pub mod programs;
pub mod targets;

/// Lower a validated Barb program to machine IR and run the machine
/// optimization passes: the middle stage of compiling, between a frontend's
/// Barb and a target's image.
///
/// # Errors
///
/// Names what the machine tier cannot represent.
pub fn lower_to_machine_ir(
    program: &barb::Program,
    routines: &platform::Routines,
) -> Result<ir::Program, String> {
    let prepared = ir::Prepared::new(program, routines)?;
    let held = spread(prepared.made()?, routines);
    ir::validate(&held)?;
    let optimized = ir::optimize(&held);
    // A program that reads only how many arguments it has keeps no call
    // making them a list, and is lowered again without one, so that what
    // it holds is what it would have held counting them.
    let made = optimized
        .functions()
        .iter()
        .position(|function| optimized.name(function.name) == ir::MAKE_ARGUMENTS);
    if let Some(made) = made
        && !optimized.calls(ir::FunctionId::at(made))
    {
        let counted = spread(prepared.counted()?, routines);
        ir::validate(&counted)?;
        return Ok(ir::optimize(&counted));
    }
    Ok(optimized)
}

/// `program` with each cell answered only to be taken apart answered as its
/// fields, for a target whose word is wide enough to hold them in registers:
/// see [`ir::spread`].
fn spread(program: ir::Program, routines: &platform::Routines) -> ir::Program {
    if routines.word().is_some_and(|bits| bits >= 32) {
        ir::spread(&program)
    } else {
        program
    }
}
