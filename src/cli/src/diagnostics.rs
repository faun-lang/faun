//! Display compiler diagnostics and the results of Faun expectations.

use std::fs;
use std::io::{self, IsTerminal, Write};
use std::path::PathBuf;

use faun_diagnostics::{Diagnostic, commands};
use faun_driver::Report;
use faun_frontend::highlight::highlight;
use faun_frontend::{Failure, WithWarnings};

use crate::args::{Color, OnWarnings, Reports};
use crate::output::{print_line, report_line};

pub(crate) fn report_diagnostic(diagnostic: Diagnostic, color: Color) {
    let diagnostic = match working_directory() {
        Some(here) => diagnostic.relative_to(&here),
        None => diagnostic,
    };
    if colors_stderr(color) {
        report_line(diagnostic.colored(highlight));
    } else {
        report_line(diagnostic);
    }
}

fn report_failure(failure: Failure, color: Color) {
    let failure = match working_directory() {
        Some(here) => failure.relative_to(&here),
        None => failure,
    };
    if colors_stderr(color) {
        report_line(failure.colored());
    } else {
        report_line(failure);
    }
    report_line("");
}

pub(crate) fn working_directory() -> Option<PathBuf> {
    std::env::current_dir().and_then(fs::canonicalize).ok()
}

fn colors_stderr(color: Color) -> bool {
    colors(color, &io::stderr())
}

pub(crate) fn colors_stdout(color: Color) -> bool {
    colors(color, &io::stdout())
}

fn colors(color: Color, output: &impl IsTerminal) -> bool {
    let variable = |name: &str| std::env::var_os(name).filter(|value| !value.is_empty());
    let output = if output.is_terminal() {
        Output::Terminal
    } else {
        Output::Elsewhere
    };
    is_colored(color, variable, output)
}

/// `variable` returns only variables set to something. The precedence of
/// `CLICOLOR_FORCE` and `FORCE_COLOR` over `NO_COLOR` follows the `anstream`
/// crate, which cargo uses.
fn is_colored(
    color: Color,
    variable: impl Fn(&str) -> Option<std::ffi::OsString>,
    output: Output,
) -> bool {
    match color {
        Color::Always => true,
        Color::Never => false,
        Color::Auto => {
            let forced = ["CLICOLOR_FORCE", "FORCE_COLOR"]
                .into_iter()
                .any(|name| variable(name).is_some_and(|value| value != "0"));
            forced || (variable("NO_COLOR").is_none() && output == Output::Terminal)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Output {
    Terminal,
    Elsewhere,
}

/// Reports the warnings before anything the output goes on to print.
pub(crate) fn report_warnings<T>(
    checked: WithWarnings<T>,
    reports: Reports,
) -> Result<T, Diagnostic> {
    let WithWarnings { output, warnings } = checked;
    let denied = reports.on_warnings == OnWarnings::Fail && !warnings.is_empty();
    for warning in warnings {
        report_diagnostic(warning, reports.color);
        report_line("");
    }
    if denied {
        return Err(commands::denied_warnings());
    }
    Ok(output)
}

/// Reports each false expectation, then how many there are.
pub(crate) fn report_tests(report: Report, color: Color) -> Result<(), Diagnostic> {
    io::stderr().write_all(&report.stderr).ok();
    for failure in report.failures {
        report_failure(failure, color);
    }
    if let Some(error) = report.unexplained {
        report_diagnostic(error, color);
        report_line("");
    }
    print_line(report.summary?)
}

#[cfg(test)]
mod tests {
    use super::{Color, Output, is_colored};
    use std::ffi::OsString;

    #[test]
    fn flag_and_env_set_colour() {
        let set = |names: &'static [(&'static str, &'static str)]| {
            move |name: &str| {
                names
                    .iter()
                    .find(|(set, _)| *set == name)
                    .map(|(_, value)| OsString::from(value))
            }
        };
        assert!(is_colored(Color::Auto, set(&[]), Output::Terminal));
        assert!(!is_colored(Color::Auto, set(&[]), Output::Elsewhere));
        assert!(!is_colored(
            Color::Auto,
            set(&[("NO_COLOR", "1")]),
            Output::Terminal
        ));
        assert!(is_colored(
            Color::Auto,
            set(&[("CLICOLOR_FORCE", "1")]),
            Output::Elsewhere
        ));
        assert!(is_colored(
            Color::Auto,
            set(&[("FORCE_COLOR", "1"), ("NO_COLOR", "1")]),
            Output::Elsewhere
        ));
        assert!(!is_colored(
            Color::Auto,
            set(&[("FORCE_COLOR", "0")]),
            Output::Elsewhere
        ));
        assert!(is_colored(
            Color::Always,
            set(&[("NO_COLOR", "1")]),
            Output::Elsewhere
        ));
        assert!(!is_colored(
            Color::Never,
            set(&[("FORCE_COLOR", "1")]),
            Output::Terminal
        ));
    }
}
