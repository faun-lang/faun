//! Decides whether to color what the compiler prints.

use std::io::IsTerminal;

/// Returns whether to color text for `output`.
pub fn colors(output: &impl IsTerminal) -> bool {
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
