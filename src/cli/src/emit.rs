//! `faun emit`: prints a program, or one of its definitions, as it is after a
//! stage of the compiler or after one pass of a stage.

mod storage;

use std::path::Path;

use faun_diagnostics::{Diagnostic, commands};
use faun_driver::memory;
use faun_machine::ir::{Detail, Program, Rendering, Report};
use faun_machine::targets::{self, Target};

use crate::args::{EmitCommand, Stage};
use crate::diagnostics::colors_stdout;
use crate::output::print;
use crate::resolve_packages;
use storage::Listing;

impl Stage {
    const fn name(self) -> &'static str {
        match self {
            Self::Barb => "barb",
            Self::Machine => "machine",
            Self::Claims => "claims",
            Self::Target => "target",
            Self::Storage => "storage",
        }
    }

    fn passes(self) -> Vec<&'static str> {
        match self {
            Self::Barb => barb::pass_names().chain(["for-target"]).collect(),
            Self::Machine => faun_machine::pass_names().collect(),
            Self::Claims => vec!["place"],
            Self::Target => targets::pass_names().collect(),
            Self::Storage => vec![],
        }
    }
}

/// A program after one pass. `emit` renders only the one that it prints.
enum View<'a> {
    Barb(&'a barb::Program),
    Optimized(&'a barb::Optimized),
    Machine(&'a Program),
}

impl View<'_> {
    fn render(&self, command: &EmitCommand) -> Result<String, Diagnostic> {
        let only = command.only.as_deref();
        match *self {
            Self::Barb(program) => render_barb(program, barb::Detail::Code, only),
            Self::Optimized(optimized) => {
                let detail = if command.facts {
                    barb::Detail::Facts(optimized)
                } else {
                    barb::Detail::Operations(optimized)
                };
                render_barb(optimized.program(), detail, only)
            }
            Self::Machine(program) => render_machine(program, only),
        }
    }
}

fn render_barb(
    program: &barb::Program,
    detail: barb::Detail<'_>,
    only: Option<&str>,
) -> Result<String, Diagnostic> {
    let chosen = only.map(|name| {
        named(name, program.functions_named(name), || {
            let defined = program.functions().iter();
            let defined = defined.filter(|function| function.body().is_some());
            defined
                .map(|function| program.name(function.name))
                .collect()
        })
    });
    Ok(program.render_with(barb::Rendering {
        functions: chosen.transpose()?.as_deref(),
        detail,
    }))
}

fn render_machine(program: &Program, only: Option<&str>) -> Result<String, Diagnostic> {
    let chosen = only.map(|name| {
        named(name, program.functions_named(name), || {
            let defined = program.functions().iter();
            let defined = defined.filter(|function| function.body().is_some());
            defined
                .map(|function| program.name(function.name))
                .collect()
        })
    });
    Ok(program.render_with(Rendering {
        functions: chosen.transpose()?.as_deref(),
        detail: Detail::Compact,
    }))
}

/// Returns `found`, the definitions called `name`. If there are none, the error
/// lists the names in `defined`.
fn named<'a, Id>(
    name: &str,
    found: Vec<Id>,
    defined: impl FnOnce() -> Vec<&'a str>,
) -> Result<Vec<Id>, Diagnostic> {
    if found.is_empty() {
        return Err(commands::unknown_definition(name, &defined()));
    }
    Ok(found)
}

fn visit(
    stage: Stage,
    source: &Path,
    target: &dyn Target,
    mut observe: impl FnMut(&'static str, View<'_>),
) -> Result<(), Diagnostic> {
    let platform = faun_driver::platform(target);
    let packages = resolve_packages(source)?;
    let checked = faun_frontend::lower_to_barb_using(source, &platform, packages)?;
    if stage == Stage::Barb {
        observe("input", View::Barb(&checked.output));
        let optimized =
            faun_driver::optimize_watched(checked.output, target, &mut |name, program| {
                observe(name, View::Barb(program));
            });
        observe("for-target", View::Optimized(&optimized));
        return Ok(());
    }
    let optimized = faun_driver::optimize(checked.output, target);
    if stage == Stage::Machine {
        observe("input", View::Optimized(&optimized));
        faun_driver::lower_to_machine_ir_watched(&optimized, target, &mut |name, program| {
            observe(name, View::Machine(program));
        })?;
        return Ok(());
    }
    let machine = faun_driver::lower_to_machine_ir(&optimized, target)?;
    observe("input", View::Machine(&machine));
    if stage == Stage::Claims {
        let claimed = targets::with_claims(target, &machine);
        observe("place", View::Machine(&claimed));
    } else {
        targets::prepare_watched(target, &machine, &mut |name, program| {
            observe(name, View::Machine(program));
        })
        .map_err(commands::refused_by_target)?;
    }
    Ok(())
}

pub(crate) fn emit(command: &EmitCommand) -> Result<(), Diagnostic> {
    let stage = command.stage;
    let after = command.after.as_deref();
    if stage == Stage::Storage {
        return emit_storage(command);
    }
    if command.facts && (stage != Stage::Barb || after.is_some_and(|pass| pass != "for-target")) {
        return Err(commands::facts_of_unfinished_barb(&command.source));
    }
    let passes = stage.passes();
    let pass = after.unwrap_or_else(|| passes.last().expect("each stage has passes"));
    if !passes.contains(&pass) {
        return Err(commands::unknown_pass(pass, stage.name(), &passes));
    }
    let mut output = None;
    visit(stage, &command.source, command.target, |name, view| {
        if name == pass {
            output = Some(view.render(command));
        }
    })?;
    let text =
        output.ok_or_else(|| Diagnostic::compiler_bug(format!("missing pass `{pass}`")))??;
    print(text)
}

fn emit_storage(command: &EmitCommand) -> Result<(), Diagnostic> {
    if command.after.is_some() {
        return Err(commands::storage_of_one_pass());
    }
    if command.facts {
        return emit_storage_facts(command);
    }
    let packages = resolve_packages(&command.source)?;
    let memory = memory::of_package(&command.source, packages, command.target)?;
    let only = command.only.as_deref();
    let listing = Listing::of(&memory, only, colors_stdout());
    print(listing.ok_or_else(|| unknown_storage(command))?)
}

fn unknown_storage(command: &EmitCommand) -> Diagnostic {
    let name = command.only.as_deref().unwrap_or_default();
    commands::unknown_storage(name, &command.source)
}

/// Prints the layouts and machine parameters that the compiler chose, and why.
fn emit_storage_facts(command: &EmitCommand) -> Result<(), Diagnostic> {
    let platform = faun_driver::platform(command.target).with_source_locations();
    let packages = resolve_packages(&command.source)?;
    let checked = faun_frontend::lower_to_barb_using(&command.source, &platform, packages)?;
    let mut report = Report::default();
    faun_driver::report(checked.output, command.target, &mut report)?;
    if let Some(name) = command.only.as_deref() {
        report = report.only(name).ok_or_else(|| unknown_storage(command))?;
    }
    print(format_args!("Target {}\n{report}", command.target.name()))
}
