//! Specialize checked definitions and compile their patterns before emitting Barb.
//! Libraries also need these checks, even though they have no entry to emit.

use crate::context::Context;
use crate::{CheckedProgram, Diagnostic, Package, WithWarnings};
use crate::{
    barb_lower, callbacks, host, ignored_results, linearity, pattern_compile, second_class,
    specialize, typed,
};

pub(crate) struct Prepared {
    program: pattern_compile::Program,
    context: Context,
}

pub(crate) fn prepare(checked: CheckedProgram) -> Result<Prepared, Diagnostic> {
    let CheckedProgram {
        program: mut typed,
        mut context,
        main,
    } = checked;
    let specialized = specialize_package(&mut typed, &mut context, main.as_ref())?;
    let diagnostic = |error| context.to_diagnostic(error);
    second_class::check(&specialized, &typed, &context).map_err(diagnostic)?;
    let first_order = callbacks::lower(specialized).map_err(diagnostic)?;
    linearity::check(&first_order, &typed, &context)?;
    drop(typed);
    let program = pattern_compile::compile(first_order, &context).map_err(diagnostic)?;
    Ok(Prepared { program, context })
}

fn specialize_package(
    typed: &mut typed::Program,
    cx: &mut Context,
    main: Option<&host::Main>,
) -> Result<specialize::Program, Diagnostic> {
    let entry = main.map(|main| host::start(typed, cx, main)).transpose()?;
    let specialized = specialize::monomorphize_package(typed, cx, entry)
        .map_err(|error| cx.to_diagnostic(error))?;
    ignored_results::warn(typed, &specialized, cx);
    Ok(specialized)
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
