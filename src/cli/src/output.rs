//! Write to standard output and standard error, which may be closed before
//! the command ends.

use std::fmt::Display;
use std::io::{self, ErrorKind, Write};

use faun_frontend::Diagnostic;

/// Exits quietly where nothing reads the output any more, as after `| head`.
pub(crate) fn print(text: impl Display) -> Result<(), Diagnostic> {
    let mut stdout = io::stdout().lock();
    match write!(stdout, "{text}").and_then(|()| stdout.flush()) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == ErrorKind::BrokenPipe => std::process::exit(0),
        Err(error) => Err(Diagnostic::new(format!(
            "cannot write standard output: {error}"
        ))),
    }
}

pub(crate) fn print_line(text: impl Display) -> Result<(), Diagnostic> {
    print(format_args!("{text}\n"))
}

/// Ignores a failure, which there is nowhere left to report.
pub(crate) fn report_line(text: impl Display) {
    writeln!(io::stderr(), "{text}").ok();
}
