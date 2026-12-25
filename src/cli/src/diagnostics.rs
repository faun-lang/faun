//! Prints diagnostics and the results of expectations.

use std::fs;
use std::io::{self, IsTerminal, Write};
use std::path::PathBuf;

use faun_diagnostics::{Diagnostic, commands};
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
        report_line(failure.colored());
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

fn colors(output: &impl IsTerminal) -> bool {
    let variable = |name: &str| std::env::var_os(name).filter(|value| !value.is_empty());
    let output = if output.is_terminal() {
        Output::Terminal
    } else {
        Output::Elsewhere
    };
    is_colored(variable, output)
}

/// Returns whether to colour the output. `variable` must return only variables
/// that aren't empty.
///
/// `CLICOLOR_FORCE` and `FORCE_COLOR` win over `NO_COLOR`, as in the `anstream`
/// crate, which cargo uses.
fn is_colored(variable: impl Fn(&str) -> Option<std::ffi::OsString>, output: Output) -> bool {
    let forced = ["CLICOLOR_FORCE", "FORCE_COLOR"]
        .into_iter()
        .any(|name| variable(name).is_some_and(|value| value != "0"));
    forced || (variable("NO_COLOR").is_none() && output == Output::Terminal)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Output {
    Terminal,
    Elsewhere,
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

#[cfg(test)]
mod tests {
    use super::{Output, is_colored};
    use std::ffi::OsString;

    #[test]
    fn environment_sets_colour() {
        let set = |names: &'static [(&'static str, &'static str)]| {
            move |name: &str| {
                names
                    .iter()
                    .find(|(set, _)| *set == name)
                    .map(|(_, value)| OsString::from(value))
            }
        };
        assert!(is_colored(set(&[]), Output::Terminal));
        assert!(!is_colored(set(&[]), Output::Elsewhere));
        assert!(!is_colored(set(&[("NO_COLOR", "1")]), Output::Terminal));
        assert!(is_colored(
            set(&[("CLICOLOR_FORCE", "1")]),
            Output::Elsewhere
        ));
        assert!(is_colored(
            set(&[("FORCE_COLOR", "1"), ("NO_COLOR", "1")]),
            Output::Elsewhere
        ));
        assert!(!is_colored(set(&[("FORCE_COLOR", "0")]), Output::Elsewhere));
    }
}
