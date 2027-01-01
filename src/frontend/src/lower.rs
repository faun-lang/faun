//! Specializes checked definitions and compiles their patterns, before Barb is
//! emitted. A library has no entry to emit, but needs the checks in these
//! stages too.

use crate::blocking;
use crate::context::Context;
use crate::diagnostic::PassError;
use crate::{CheckedProgram, Diagnostic, Package, Platform, WithWarnings};
use crate::{
    Symbol, barb_lower, callbacks, host, ignored_results, linearity, pattern_compile, second_class,
    specialize, tasks, typed, workers,
};
use faun_diagnostics::literals::oversized_list;

pub(crate) struct Prepared {
    program: pattern_compile::Program,
    /// Absent unless source locations were requested.
    written: Option<barb_lower::Definitions>,
    context: Context,
}

pub(crate) fn prepare(
    checked: CheckedProgram,
    platform: &Platform,
) -> Result<Prepared, Diagnostic> {
    let CheckedProgram {
        program: mut typed,
        mut context,
        main,
    } = checked;
    if let Some(longest) = platform.longest_list() {
        context.report(literals_fit(&typed, longest, platform.name()))?;
    }
    let entry = main
        .as_ref()
        .map(|main| host::start(&mut typed, &mut context, main))
        .transpose()?;
    let written = platform
        .source_locations()
        .then(|| barb_lower::Definitions::of(&typed));
    let decisions = compile_patterns(typed, entry, &mut context);
    let program = context.report(decisions)?;
    Ok(Prepared {
        program,
        written,
        context,
    })
}

/// Rejects a list literal that is longer than any list the target can store,
/// because the program could never build it.
///
/// Clauses that haven't been read yet belong to the standard library. A test
/// checks that none of its lists is nearly that long.
fn literals_fit(program: &typed::Program, longest: u64, target: &str) -> Result<(), PassError> {
    for function in &program.functions {
        let typed::Definition::Body(clauses) = &function.definition else {
            continue;
        };
        if !clauses.are_read() {
            continue;
        }
        let mut found = None;
        for expression in clauses.iter().flat_map(typed::Clause::exprs) {
            expression.for_each_within(&mut |inner| {
                if let typed::ExprKind::List(elements, _) = &inner.kind
                    && found.is_none()
                    && u64::try_from(elements.len()).is_ok_and(|count| count > longest)
                {
                    found = Some((inner.span, elements.len()));
                }
            });
        }
        if let Some((span, count)) = found {
            let error = oversized_list(count, target, longest);
            return Err(error.at(function.module, span));
        }
    }
    Ok(())
}

fn compile_patterns(
    typed: typed::Program,
    entry: Option<Symbol>,
    cx: &mut Context,
) -> Result<pattern_compile::Program, PassError> {
    let specialized = specialize::monomorphize_package(&typed, cx, entry)?;
    ignored_results::warn(&typed, &specialized, cx);
    second_class::check(&specialized, &typed, &cx.package, &cx.symbols)?;
    let callbacks::Lowered {
        program: mut first_order,
        passed,
    } = callbacks::lower_keeping_passed(specialized)?;
    tasks::lower(&mut first_order, &passed, cx);
    linearity::check(
        &first_order,
        &typed,
        &cx.symbols,
        &cx.prelude,
        &cx.host().opaque,
        &cx.package,
    )?;
    cx.marked = typed.marked();
    blocking::warn(&first_order, cx);
    drop(typed);
    let first_order = workers::lower(first_order, &passed, cx)?;
    pattern_compile::compile(first_order, cx)
}

impl Prepared {
    pub(crate) fn package(mut self) -> Result<WithWarnings<Package>, Diagnostic> {
        if self.program.entry.is_none() {
            return Ok(WithWarnings {
                output: Package::Library,
                warnings: self.context.take_warnings(),
            });
        }
        let WithWarnings { output, warnings } = self.emit()?;
        Ok(WithWarnings {
            output: Package::Application(Box::new(output)),
            warnings,
        })
    }

    pub(crate) fn emit(mut self) -> Result<WithWarnings<barb::Program>, Diagnostic> {
        let barb = barb_lower::lower_package_to_barb(&self.program, &self.context, self.written);
        let output = self.context.report(barb)?;
        Ok(WithWarnings {
            output,
            warnings: self.context.take_warnings(),
        })
    }
}
