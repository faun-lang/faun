//! Specialize checked definitions and compile their patterns before emitting Barb.
//! Libraries also need these checks, even though they have no entry to emit.

use crate::context::Context;
use crate::diagnostic::PassError;
use crate::{CheckedProgram, Diagnostic, Package, WithWarnings};
use crate::{
    Symbol, barb_lower, callbacks, host, ignored_results, linearity, pattern_compile, second_class,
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
    let entry = main
        .as_ref()
        .map(|main| host::start(&mut typed, &mut context, main))
        .transpose()?;
    let decisions = compile_patterns(typed, entry, &mut context);
    let program = context.report(decisions)?;
    Ok(Prepared { program, context })
}

fn compile_patterns(
    typed: typed::Program,
    entry: Option<Symbol>,
    cx: &mut Context,
) -> Result<pattern_compile::Program, PassError> {
    let specialized = specialize::monomorphize_package(&typed, cx, entry)?;
    ignored_results::warn(&typed, &specialized, cx);
    second_class::check(&specialized, &typed, &cx.package, &cx.symbols)?;
    let first_order = callbacks::lower(specialized)?;
    linearity::check(
        &first_order,
        &typed,
        &cx.symbols,
        &cx.prelude,
        &cx.host().opaque,
    )?;
    drop(typed);
    pattern_compile::compile(first_order, cx)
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
        let barb = barb_lower::lower_package_to_barb(self.program, &self.context, source_locations);
        let output = self.context.report(barb)?;
        Ok(WithWarnings {
            output,
            warnings: self.context.take_warnings(),
        })
    }
}
