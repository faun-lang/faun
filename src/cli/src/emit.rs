//! `faun emit`: print a stage of a program, whole or one definition of it.
//!
//! Enter through [`emit`]. Machine IR is printed as a reader wants it:
//! constants where they are read, and no line for a conversion that only
//! restates a value.

mod storage;

use std::path::Path;

use faun_diagnostics::{Diagnostic, commands};
use faun_driver::memory;
use faun_machine::ir::{Detail, Program, Rendering, Report};
use faun_machine::targets::Target;

use crate::args::{Color, EmitCommand, Stage};
use crate::diagnostics::colors_stdout;
use crate::output::{print, print_line};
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
            Self::Machine => faun_machine::MACHINE_PASSES.to_vec(),
            Self::Claims => vec!["place"],
            Self::Target => faun_machine::targets::PREPARATION_PASSES.to_vec(),
            // A summary of the whole compilation, with no passes of its own.
            Self::Storage => vec![],
        }
    }
}

const STAGES: [Stage; 4] = [Stage::Barb, Stage::Machine, Stage::Claims, Stage::Target];

pub(crate) fn list_passes() -> Result<(), Diagnostic> {
    STAGES.into_iter().try_for_each(|stage| {
        print_line(format_args!(
            "{}: {}",
            stage.name(),
            stage.passes().join(" ")
        ))
    })
}

/// A borrowed result. Only the requested snapshots need rendering.
enum View<'a> {
    Barb(&'a barb::Program),
    Optimized(&'a barb::Optimized),
    Machine(&'a Program),
}

impl View<'_> {
    fn render(&self, only: Option<&str>) -> Result<String, Diagnostic> {
        let text = match self {
            Self::Barb(program) => program.render(),
            Self::Optimized(program) => program.render(),
            Self::Machine(program) => return rendered(program, only),
        };
        match only {
            Some(name) => barb_definition(&text, name),
            None => Ok(text),
        }
    }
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
    let mut watch = |name, program: &Program| observe(name, View::Machine(program));
    if stage == Stage::Claims {
        target.with_claims_watched(&machine, &mut watch);
    } else {
        target
            .prepare_watched(&machine, &mut watch)
            .map_err(commands::refused_by_target)?;
    }
    Ok(())
}

pub(crate) fn emit(command: &EmitCommand, color: Color) -> Result<(), Diagnostic> {
    let stage = command.stage;
    let after = command.after.as_deref();
    let only = command.only.as_deref();
    if stage == Stage::Storage {
        return emit_storage(command, color);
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
            output = Some(match view {
                View::Optimized(program) if command.facts => {
                    let text = program.render_annotated();
                    match only {
                        Some(name) => barb_definition(&text, name),
                        None => Ok(text),
                    }
                }
                _ => view.render(only),
            });
        }
    })?;
    let text =
        output.ok_or_else(|| Diagnostic::compiler_bug(format!("missing pass `{pass}`")))??;
    print(text)
}

fn emit_storage(command: &EmitCommand, color: Color) -> Result<(), Diagnostic> {
    if command.after.is_some() {
        return Err(commands::storage_of_one_pass());
    }
    if command.facts {
        return emit_storage_facts(command);
    }
    let packages = resolve_packages(&command.source)?;
    let memory = memory::of_package(&command.source, packages, command.target)?;
    let only = command.only.as_deref();
    let listing = Listing::of(&memory, only, colors_stdout(color));
    print(listing.ok_or_else(|| unknown_storage(command))?)
}

fn unknown_storage(command: &EmitCommand) -> Diagnostic {
    let name = command.only.as_deref().unwrap_or_default();
    commands::unknown_storage(name, &command.source)
}

/// The compiler's own view: layouts, machine parameters and why.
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

fn rendered(program: &Program, only: Option<&str>) -> Result<String, Diagnostic> {
    let chosen = match only {
        Some(name) => {
            let named = program.functions_named(name);
            if named.is_empty() {
                let defined: Vec<&str> = program
                    .functions()
                    .iter()
                    .filter(|function| function.body().is_some())
                    .map(|function| program.name(function.name))
                    .collect();
                return Err(commands::unknown_definition(name, &defined));
            }
            Some(named)
        }
        None => None,
    };
    Ok(program.render_with(Rendering {
        functions: chosen.as_deref(),
        detail: Detail::Compact,
    }))
}

/// The definitions of Barb's text called `name`. Barb prints a definition
/// as a block that a blank line ends, its first line starting with its name.
fn barb_definition(text: &str, name: &str) -> Result<String, Diagnostic> {
    let blocks: Vec<&str> = text.split("\n\n").collect();
    let chosen: Vec<&str> = blocks
        .iter()
        .filter(|block| definition_name(block) == Some(name))
        .map(|block| block.trim_end())
        .collect();
    if chosen.is_empty() {
        let names: Vec<&str> = blocks
            .iter()
            .filter_map(|block| definition_name(block))
            .collect();
        return Err(commands::unknown_definition(name, &names));
    }
    Ok(format!("{}\n", chosen.join("\n\n")))
}

/// The name of the definition a block of Barb's text prints, if it prints
/// one and not a type.
fn definition_name(block: &str) -> Option<&str> {
    let header = block.lines().next().unwrap_or("");
    let (named, _) = header.split_once('(')?;
    (!named.contains(" = ")).then(|| named.trim_start_matches("start "))
}
