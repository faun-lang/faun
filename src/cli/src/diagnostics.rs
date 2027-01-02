//! Prints diagnostics and the results of expectations.

use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;

use faun_diagnostics::{Diagnostic, colors, commands};
use faun_driver::Report;
use faun_frontend::highlight::highlight;
use faun_frontend::{Failure, WithWarnings};

use crate::args::OnWarnings;
use crate::output::{print_line, report_line};

pub(crate) fn report_diagnostic(diagnostic: Diagnostic) {
    let diagnostic = match working_directory() {
        Some(here) => diagnostic.relative_to(&here),
        None => diagnostic,
    };
    if colors_stderr() {
        report_line(diagnostic.colored(highlight));
    } else {
        report_line(diagnostic);
    }
}

fn report_failure(failure: Failure) {
    let failure = match working_directory() {
        Some(here) => failure.relative_to(&here),
        None => failure,
    };
    if colors_stderr() {
        report_line(failure.colored(highlight));
    } else {
        report_line(failure);
    }
    report_line("");
}

pub(crate) fn working_directory() -> Option<PathBuf> {
    std::env::current_dir().and_then(fs::canonicalize).ok()
}

fn colors_stderr() -> bool {
    colors(&io::stderr())
}

pub(crate) fn colors_stdout() -> bool {
    colors(&io::stdout())
}

/// Prints the warnings, then returns an error if there are any and
/// `on_warnings` is `Fail`.
pub(crate) fn report_warnings<T>(
    checked: WithWarnings<T>,
    on_warnings: OnWarnings,
) -> Result<T, Diagnostic> {
    let WithWarnings { output, warnings } = checked;
    let denied = on_warnings == OnWarnings::Fail && !warnings.is_empty();
    for warning in warnings {
        report_diagnostic(warning);
        report_line("");
    }
    if denied {
        return Err(commands::denied_warnings());
    }
    Ok(output)
}

/// Reports each false expectation, then how many there are.
pub(crate) fn report_tests(report: Report) -> Result<(), Diagnostic> {
    io::stderr().write_all(&report.stderr).ok();
    for failure in report.failures {
        report_failure(failure);
    }
    if let Some(error) = report.unexplained {
        report_diagnostic(error);
        report_line("");
    }
    print_line(report.summary?)
}
