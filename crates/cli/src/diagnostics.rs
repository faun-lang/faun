//! Display compiler diagnostics and the results of Faun expectations.

use std::fs;
use std::io::{self, IsTerminal, Write};
use std::process::Output;

use faun_frontend::{Comparison, Diagnostic, Failure, Side, Tests, WithWarnings};

use crate::args::{Color, OnWarnings, Reports};
use crate::output::{print_line, report_line};

pub(crate) fn report_diagnostic(diagnostic: Diagnostic, color: Color) {
    let here = std::env::current_dir().and_then(fs::canonicalize);
    let diagnostic = match here {
        Ok(here) => diagnostic.relative_to(&here),
        Err(_) => diagnostic,
    };
    let variable = |name: &str| std::env::var_os(name).filter(|value| !value.is_empty());
    let stderr = if io::stderr().is_terminal() {
        Stderr::Terminal
    } else {
        Stderr::Elsewhere
    };
    if is_colored(color, variable, stderr) {
        report_line(diagnostic.colored());
    } else {
        report_line(diagnostic);
    }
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

pub(crate) fn report_tests(tests: &Tests, output: &Output, color: Color) -> Result<(), Diagnostic> {
    // Standard output carries the expectations' records, so what the `dbg`s
    // wrote is on standard error, passed on unchanged.
    io::stderr().write_all(&output.stderr).ok();
    let results = tests
        .parse_output(&output.stdout)
        .map_err(Diagnostic::new)?;
    if !output.status.success() {
        report_failures(&results.failed, color);
        // Each record is printed as its expectation ends, so the one after the
        // last record is the one that stopped.
        let status = format!("the program ended with {}", output.status);
        return Err(match tests.expectations.get(results.completed) {
            Some(running) => Diagnostic::new("this expectation stops the program")
                .at_location(running.location.clone())
                .note(status),
            None => Diagnostic::new("the expectations stop the program").note(status),
        });
    }
    report_summary(&results.failed, tests.expectations.len(), color)
}

fn report_failures(failed: &[Failure<'_>], color: Color) {
    for failure in failed {
        let diagnostic = Diagnostic::new("this expectation is false");
        let expectation = failure.expectation;
        let mut diagnostic = diagnostic.at_location(expectation.location.clone());
        if let Some(definition) = &expectation.example_of {
            diagnostic = diagnostic.note(format!("it is an example of `{definition}`"));
        }
        match &failure.sides {
            Some(Comparison {
                left: Side::Shown(left),
                right: Side::Shown(right),
            }) => {
                diagnostic = diagnostic
                    .note(format!("left:  {left}"))
                    .note(format!("right: {right}"));
            }
            Some(
                Comparison {
                    left: Side::Unshown(ty),
                    ..
                }
                | Comparison {
                    right: Side::Unshown(ty),
                    ..
                },
            ) => {
                diagnostic =
                    diagnostic.note(format!("`{ty}` has no `inspect`, so neither side is shown"));
            }
            None => {}
        }
        report_diagnostic(diagnostic, color);
        report_line("");
    }
}

fn report_summary(failed: &[Failure<'_>], count: usize, color: Color) -> Result<(), Diagnostic> {
    report_failures(failed, color);
    let counted = if count == 1 {
        "1 expectation".to_owned()
    } else {
        format!("{count} expectations")
    };
    let failures = failed.len();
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
