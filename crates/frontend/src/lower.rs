//! Specialize checked definitions and compile their patterns before emitting Barb.
//! Libraries also need these checks, even though they have no entry to emit.

use crate::context::Context;
use crate::{CheckedProgram, Diagnostic, Package, WithWarnings};
use crate::{
    barb_lower, callbacks, first_order, host, ignored_results, linearity, pattern_compile,
    second_class, specialize, typed,
};

pub(crate) struct Prepared {
    program: pattern_compile::Program,
    context: Context,
}

pub(crate) fn prepare(checked: CheckedProgram) -> Result<Prepared, Diagnostic> {
    let CheckedProgram {
        program,
        mut context,
        main,
    } = checked;
    let first_order = lower_callbacks(program, &mut context, main.as_ref())?;
    let program = pattern_compile::compile(first_order, &context)
        .map_err(|error| context.to_diagnostic(error))?;
    Ok(Prepared { program, context })
}

fn lower_callbacks(
    mut typed: typed::Program,
    cx: &mut Context,
    main: Option<&host::Main>,
) -> Result<first_order::Program, Diagnostic> {
    let entry = main
        .map(|main| host::start(&mut typed, cx, main))
        .transpose()?;
    let specialized = specialize::monomorphize_package(&typed, cx, entry)
        .map_err(|error| cx.to_diagnostic(error))?;
    ignored_results::warn(&typed, &specialized, cx);
    let to_diagnostic = |error| cx.to_diagnostic(error);
    second_class::check(&specialized, &typed, cx).map_err(to_diagnostic)?;
    let first_order = callbacks::lower(specialized).map_err(to_diagnostic)?;
    linearity::check(&first_order, &typed, cx)?;
    Ok(first_order)
}

impl Prepared {
    pub(crate) fn package(
        mut self,
        source_locations: bool,
    ) -> Result<WithWarnings<Package>, Diagnostic> {
        if self.program.entry.is_none() {
            return Ok(WithWarnings {
                output: Package::Library,
                warnings: self.context.take_warnings(),
            });
        }
        let WithWarnings { output, warnings } = self.emit(source_locations)?;
        Ok(WithWarnings {
            output: Package::Application(Box::new(output)),
            warnings,
        })
    }

    pub(crate) fn emit(
        mut self,
        source_locations: bool,
    ) -> Result<WithWarnings<barb::Program>, Diagnostic> {
        let output =
            barb_lower::lower_package_to_barb(self.program, &self.context, source_locations)
                .map_err(|error| self.context.to_diagnostic(error))?;
        Ok(WithWarnings {
            output,
            warnings: self.context.take_warnings(),
        })
    }
}
