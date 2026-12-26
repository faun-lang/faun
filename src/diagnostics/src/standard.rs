//! Mistakes in the standard library or in a target's host module. A user's
//! program can't cause any of these.

use std::fmt::Display;

use crate::Diagnostic;

pub fn unreadable_snapshot(error: impl Display) -> Diagnostic {
    Diagnostic::new(format!(
        "the standard library's snapshot is unreadable: {error}"
    ))
}

pub fn missing_name(name: &str) -> Diagnostic {
    Diagnostic::new(format!("the standard library has no name `{name}`"))
}

pub fn unexported_type(name: &str) -> Diagnostic {
    Diagnostic::new(format!("the prelude needs to export type `{name}`"))
}

pub fn no_constructors(name: &str) -> Diagnostic {
    Diagnostic::new(format!("standard type `{name}` has no constructors"))
}

pub fn missing_constructor(owner: &str, name: &str) -> Diagnostic {
    Diagnostic::new(format!(
        "standard type `{owner}` has no constructor `{name}`"
    ))
}

pub fn missing_method(owner: &str, name: &str) -> Diagnostic {
    Diagnostic::new(format!("standard type `{owner}` has no method `{name}`"))
}

pub fn no_host_package(target: &str) -> Diagnostic {
    Diagnostic::new(format!("no Faun package for target `{target}`"))
}

pub fn host_without_start() -> Diagnostic {
    Diagnostic::new("the host module needs to define `start!`")
}

pub fn start_without_main() -> Diagnostic {
    Diagnostic::new("`start!` needs to take a `main!` alone")
}
