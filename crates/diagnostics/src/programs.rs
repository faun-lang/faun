//! What can be wrong with `main!`, and with the expectations a run selects.

use std::path::Path;

use crate::diagnostic::{Advised, Diagnostic, Message};

/// `ty` is the type the host's `start!` takes.
#[must_use]
pub fn main_signature(ty: &str) -> Message {
    Message::from(format!("`main!` needs the signature `main! : {ty}`"))
}

#[must_use]
pub fn main_without_clause() -> Message {
    Message::from("`main!` needs a clause in this module")
        .help("write a clause: `main!(host) -> …`")
}

#[must_use]
pub fn library_without_main() -> Diagnostic {
    Diagnostic::new("a library has no `main!` to build").help("write a clause `main!(host) -> ...`")
}

#[must_use]
pub fn foreign_module(path: &Path) -> Diagnostic {
    Diagnostic::new(format!(
        "`{}` is not a module of this package",
        path.display()
    ))
    .help("a package is its root module and what that imports")
}

/// `nearest` is the line of the closest expectation in the module.
#[must_use]
pub fn no_expectation_at(line: usize, module: &Path, nearest: Option<usize>) -> Diagnostic {
    let error = Diagnostic::new(format!(
        "no `expect` is at line {line} of `{}`",
        module.display()
    ));
    match nearest {
        Some(nearest) => error.help(format!("the nearest is at line {nearest}")),
        None => error.note("the module has none"),
    }
}

/// The program that runs the expectations printed `record`, which says
/// neither that one passed nor that it failed.
#[must_use]
pub fn unknown_record(record: &str) -> Diagnostic {
    Diagnostic::new(format!(
        "the expectations answered `{}`",
        record.escape_debug()
    ))
}
