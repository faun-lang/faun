//! Writes to standard output and standard error. Either can be closed before
//! the command ends.

use std::fmt::Display;
use std::io::{self, ErrorKind, Write};

use faun_diagnostics::{Diagnostic, commands};

/// Exits without an error if nothing reads the output any more, as when it's
/// piped to `head`.
pub(crate) fn print(text: impl Display) -> Result<(), Diagnostic> {
    let mut stdout = io::stdout().lock();
    match write!(stdout, "{text}").and_then(|()| stdout.flush()) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == ErrorKind::BrokenPipe => std::process::exit(0),
        Err(error) => Err(commands::cannot_print(&error)),
    }
}

pub(crate) fn print_line(text: impl Display) -> Result<(), Diagnostic> {
    print(format_args!("{text}\n"))
}

/// Ignores a failure, because there is nowhere left to report it.
pub(crate) fn report_line(text: impl Display) {
    writeln!(io::stderr(), "{text}").ok();
}
