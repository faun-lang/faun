//! Mistakes with `main!`, and with the expectations that a run selects.

use std::path::Path;

use crate::diagnostic::{Advised, Diagnostic, Message, ModuleSite, PassError};

/// `ty` is the type the host's `start!` takes.
#[must_use]
pub fn main_signature(ty: &str) -> Message {
    Message::new(format!("`main!` needs the signature `main! : {ty}`"))
}

#[must_use]
pub fn main_without_clause() -> Message {
    Message::new("`main!` needs a clause in this module").help("write a clause: `main!(host) -> …`")
}

/// A whole program to start from. It is the same as `examples/hello.fn`.
pub const FIRST_PROGRAM: &str = "\
main!(host) -> (
  host.println!(\"Hello, world!\")
  host.exit!(0)
)";

/// The outline of a program, with `…` for the reader's own lines.
pub(crate) const PROGRAM_SHAPE: &str = "\
main!(host) -> (
  …
  host.exit!(0)
)";

fn with_program<E: Advised>(error: E, help: &str) -> E {
    error.help(format!("{help}:\n{FIRST_PROGRAM}"))
}

/// A file that is empty or has only comments.
#[must_use]
pub fn empty_file() -> Message {
    let error = Message::new("this file has no definitions");
    with_program(error, "write a program, which starts at `main!`")
}

/// A file to run or build that has other definitions but no `main!`.
#[must_use]
pub fn library_without_main(path: &Path) -> Diagnostic {
    let error = Message::new(format!("`{}` has no `main!`", path.display()));
    with_program(error, "add one, where the program starts").without_place()
}

/// The last line of `main!` returns, so the program would end without an exit.
#[must_use]
pub fn main_returns(ModuleSite { module, span }: ModuleSite) -> PassError {
    Message::new("`main!` ends without an exit")
        .label("nothing runs after this")
        .help(format!(
            "end the program with its exit status, `0` for success:\n{PROGRAM_SHAPE}"
        ))
        .at(module, span)
}

/// `path` is not a module of this package. `file` is the module that it names
/// once `.fn` is added, if there is one.
#[must_use]
pub fn foreign_module(path: &Path, file: Option<&Path>) -> Diagnostic {
    let error = Diagnostic::new(format!(
        "`{}` is not a module of this package",
        path.display()
    ));
    match file {
        Some(file) => error.help(format!("name the module's file: `{}`", file.display())),
        None => error.help("a package is its root module and what that imports"),
    }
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

/// The program that runs the expectations printed `record`, which is not the
/// number of an expectation followed by `+` or `-`.
#[must_use]
pub fn unknown_record(record: &str) -> Diagnostic {
    Diagnostic::new(format!(
        "the expectations answered `{}`",
        record.escape_debug()
    ))
}
