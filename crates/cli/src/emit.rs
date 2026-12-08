//! `faun emit`: print a stage of a program, whole or one definition of it.
//!
//! Enter through [`emit`]. Machine IR is printed as a reader wants it:
//! constants where they are read, and no line for a conversion that only
//! restates a value.

use std::path::Path;

use faun_core::ir::{Detail, Program, Rendering};
use faun_core::targets::Target;
use faun_frontend::diagnostic::Diagnostic;

use crate::args::Stage;
use crate::resolve_packages;

/// Print `stage` of the program at `source`: all of it, or the definition
/// called `only`.
pub(crate) fn emit(
    stage: Stage,
    source: &Path,
    target: &dyn Target,
    only: Option<&str>,
) -> Result<(), Diagnostic> {
    let barb = faun_frontend::lower_to_barb_using(
        source,
        &faun_driver::platform(target),
        &resolve_packages(source)?,
    )?
    .output;
    let barb = faun_driver::optimize(barb, target);
    let machine = || faun_driver::lower_to_machine_ir(&barb, target);
    let text = match stage {
        Stage::Barb => match only {
            Some(name) => barb_definition(&barb.render(), name)?,
            None => barb.render(),
        },
        Stage::Machine => rendered(&machine()?, only)?,
        Stage::Claims => rendered(
            &faun_core::ir::elide_claims(
                &faun_core::ir::place_claims(
                    &machine()?,
                    target.word(),
                    target.heap(),
                    target.tail_calls(),
                ),
                target.word(),
            ),
            only,
        )?,
        Stage::Target => rendered(&target.prepare(&machine()?).map_err(Diagnostic::new)?, only)?,
    };
    print!("{text}");
    Ok(())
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
                return Err(no_definition(name, &defined));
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

fn no_definition(name: &str, names: &[&str]) -> Diagnostic {
    Diagnostic::new(format!("this stage has no definition named `{name}`"))
        .note("a definition called in one place is written into its caller, and a copy made for one use is named for that use")
        .help(format!("it has: {}", names.join(", ")))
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
        return Err(no_definition(name, &names));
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
