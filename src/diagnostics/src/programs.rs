//! What can be wrong with `main!`, and with the expectations a run selects.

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

/// The first program a reader writes, which `examples/hello.fn` is.
pub const FIRST_PROGRAM: &str = "\
main!(host) -> (
  host.println!(\"Hello, world!\")
  host.exit!(0)
)";

/// The shape of a program whose lines the reader has or will write.
pub(crate) const PROGRAM_SHAPE: &str = "\
main!(host) -> (
  …
  host.exit!(0)
)";

fn with_program<E: Advised>(error: E, help: &str) -> E {
    error.help(format!("{help}:\n{FIRST_PROGRAM}"))
}

/// A file with nothing but comments, if that.
#[must_use]
pub fn empty_file() -> Message {
    let error = Message::new("this file has no definitions");
    with_program(error, "write a program, which starts at `main!`")
}

/// A program to run or build has only other definitions.
#[must_use]
pub fn library_without_main(path: &Path) -> Diagnostic {
    let error = Message::new(format!("`{}` has no `main!`", path.display()));
    with_program(error, "add one, where the program starts").without_place()
}

/// The last line of `main!` returns, and nothing is left to run.
#[must_use]
pub fn main_returns(ModuleSite { module, span }: ModuleSite) -> PassError {
    Message::new("`main!` ends without an exit")
        .label("nothing runs after this")
        .help(format!(
            "end the program with its exit status, `0` for success:\n{PROGRAM_SHAPE}"
        ))
        .at(module, span)
}

/// `file` is the module that `path` names without its extension.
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

/// The program that runs the expectations printed `record`, which says
/// neither that one passed nor that it failed.
#[must_use]
pub fn unknown_record(record: &str) -> Diagnostic {
    Diagnostic::new(format!(
        "the expectations answered `{}`",
        record.escape_debug()
    ))
}
