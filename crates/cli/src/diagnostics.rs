//! Display compiler diagnostics and the results of Faun expectations.

use std::fs;
use std::io::{self, IsTerminal, Write};
use std::path::PathBuf;
use std::process::Output;

use faun_frontend::highlight::highlight;
use faun_frontend::{Diagnostic, Failure, TestResults, Tests, WithWarnings};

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

fn working_directory() -> Option<PathBuf> {
    std::env::current_dir().and_then(fs::canonicalize).ok()
}

fn colors_stderr(color: Color) -> bool {
    let variable = |name: &str| std::env::var_os(name).filter(|value| !value.is_empty());
    let stderr = if io::stderr().is_terminal() {
        Stderr::Terminal
    } else {
        Stderr::Elsewhere
    };
    is_colored(color, variable, stderr)
}

/// `variable` returns only variables set to something. The precedence of
/// `CLICOLOR_FORCE` and `FORCE_COLOR` over `NO_COLOR` follows the `anstream`
/// crate, which cargo uses.
fn is_colored(
    color: Color,
    variable: impl Fn(&str) -> Option<std::ffi::OsString>,
    stderr: Stderr,
) -> bool {
    match color {
        Color::Always => true,
        Color::Never => false,
        Color::Auto => {
            let forced = ["CLICOLOR_FORCE", "FORCE_COLOR"]
                .into_iter()
                .any(|name| variable(name).is_some_and(|value| value != "0"));
            forced || (variable("NO_COLOR").is_none() && stderr == Stderr::Terminal)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stderr {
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
        return Err(Diagnostic::new("the package has warnings")
            .note("`--deny-warnings` makes a warning a failure"));
    }
    Ok(output)
}

/// Reports each false expectation, with what `explain` finds its parts to be,
/// then how many there are.
pub(crate) fn report_tests(
    tests: Tests,
    output: &Output,
    color: Color,
    explain: impl FnOnce(Tests, Vec<usize>) -> Result<Vec<Failure>, Diagnostic>,
) -> Result<(), Diagnostic> {
    // Standard output carries the expectations' records, so what the `dbg`s
    // wrote is on standard error, passed on unchanged.
    io::stderr().write_all(&output.stderr).ok();
    let TestResults { completed, failed } = tests
        .parse_output(&output.stdout)
        .map_err(Diagnostic::new)?;
    let count = tests.expectations.len();
    let failures = failed.len();
    // Each record is printed as its expectation ends, so the one after the
    // last record is the one that stopped.
    let running = tests.expectations.get(completed).cloned();
    if !failed.is_empty() {
        let expectations = tests.expectations.clone();
        let unexplained = failed.clone();
        let (failures, error) = match explain(tests, failed) {
            Ok(failures) => (failures, None),
            Err(error) => {
                let failures = unexplained
                    .into_iter()
                    .map(|index| Failure::of(expectations[index].clone()))
                    .collect();
                (failures, Some(error))
            }
        };
        for failure in failures {
            report_failure(failure, color);
        }
        if let Some(error) = error {
            report_diagnostic(error.note("so no values are shown"), color);
            report_line("");
        }
    }
    if !output.status.success() {
        let status = format!("the program ended with {}", output.status);
        return Err(match running {
            Some(running) => Diagnostic::new("this expectation stops the program")
                .at_location(running.location)
                .note(status),
            None => Diagnostic::new("the expectations stop the program").note(status),
        });
    }
    report_summary(failures, count)
}

fn report_summary(failures: usize, count: usize) -> Result<(), Diagnostic> {
    let counted = if count == 1 {
        "1 expectation".to_owned()
    } else {
        format!("{count} expectations")
    };
    if failures == 0 {
        let verb = if count == 1 { "passes" } else { "pass" };
        return print_line(format_args!("{counted} {verb}"));
    }
    let verb = if failures == 1 { "fails" } else { "fail" };
    let message = format!("{failures} of {counted} {verb}");
    Err(Diagnostic::new(message))
}

#[cfg(test)]
mod tests {
    use super::{Color, Stderr, is_colored};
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
        assert!(is_colored(Color::Auto, set(&[]), Stderr::Terminal));
        assert!(!is_colored(Color::Auto, set(&[]), Stderr::Elsewhere));
        assert!(!is_colored(
            Color::Auto,
            set(&[("NO_COLOR", "1")]),
            Stderr::Terminal
        ));
        assert!(is_colored(
            Color::Auto,
            set(&[("CLICOLOR_FORCE", "1")]),
            Stderr::Elsewhere
        ));
        assert!(is_colored(
            Color::Auto,
            set(&[("FORCE_COLOR", "1"), ("NO_COLOR", "1")]),
            Stderr::Elsewhere
        ));
        assert!(!is_colored(
            Color::Auto,
            set(&[("FORCE_COLOR", "0")]),
            Stderr::Elsewhere
        ));
        assert!(is_colored(
            Color::Always,
            set(&[("NO_COLOR", "1")]),
            Stderr::Elsewhere
        ));
        assert!(!is_colored(
            Color::Never,
            set(&[("FORCE_COLOR", "1")]),
            Stderr::Terminal
        ));
    }
}
