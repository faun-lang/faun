//! The compiler's warnings. `docs/diagnostics.md` describes the kind of code
//! that deserves one.

use crate::ERRORS_SHOWN;
use crate::Span;
use crate::diagnostic::{Advised, Diagnostic, Message, ModuleSite, PassError};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Warning {
    /// Nothing reads a name that a line or a parameter binds.
    UnusedBinding {
        name: String,
        kind: UnusedBinding,
    },
    /// A line whose value is a `Result`, which nothing reads. `value` is the
    /// line's code.
    IgnoredResult {
        value: String,
        around: Around,
    },
    /// A task calls what leads to a routine of the target that stops the whole thread.
    BlocksInTask {
        routine: String,
    },
    /// A line is `x = x`.
    SelfBinding {
        name: String,
    },
    UnusedImport {
        name: String,
    },
    /// A definition that no export, `main!`, method or expectation reaches.
    UnusedDefinition {
        name: String,
    },
    /// A pattern in an `is` matches every value.
    CertainTest {
        instead: InsteadOfTest,
    },
    /// A test of numbers that has the same result for all of them, such as
    /// `n >= 0` for a `Nat`.
    DecidedTest {
        result: Always,
        certainty: Certainty,
        /// The test that was likely meant.
        instead: Option<String>,
    },
    ComparedWithItself {
        result: Always,
        /// The method that the operator calls. Code that calls it directly
        /// shows that the comparison is deliberate.
        method: &'static str,
        /// The test `x.is_nan()`, if the comparison may be meant as one.
        nan: Option<String>,
    },
    /// Both branches of an `if` are the same code.
    SameBranches,
    /// A line returns early what the lines after it return.
    SameEarlyReturn,
    /// A test is repeated where the first one is known to have failed.
    FailedTest {
        first: Span,
    },
    /// A function reads a parameter only to call itself.
    IdleParameter {
        name: String,
        function: String,
        passed: Span,
    },
    /// A function calls itself with the arguments that it was called with.
    EndlessCall {
        function: String,
    },
    /// An expectation's two sides are written alike.
    SelfComparison,
    /// An expectation is `True` whatever the code does.
    CertainExpectation,
    /// A `dbg` is left in the program. It gets a warning even in a build, where
    /// it writes nothing.
    LeftInDbg,
}

/// The function around a line that ignores a `Result`. It decides how the line
/// can handle the error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Around {
    /// It returns a `Result`, so `?` returns the error.
    Result,
    /// `main!`, which takes the host by this name.
    Main {
        host: String,
    },
    Other,
}

/// The one result of a test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Always {
    True,
    False,
}

/// The reason that a test of numbers has only one result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Certainty {
    /// `kind` is the value tested, such as "a `Nat`" or "a remainder by 4".
    NeverBelow {
        kind: String,
        least: String,
    },
    NeverAbove {
        kind: String,
        greatest: String,
    },
    AlwaysIs {
        kind: String,
        value: String,
    },
    /// Two tests, as written, that no number passes together.
    NeverBoth {
        first: String,
        second: String,
    },
    /// Two tests, as written, of which every number passes one.
    AlwaysOne {
        first: String,
        second: String,
    },
    /// Three tests or more of one value.
    Together,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InsteadOfTest {
    Nothing,
    /// The line that binds the pattern's names, `(a, _) = pair`.
    Binding(String),
    /// The pattern names a value and also matches it, as in `x is (A | B)`. A
    /// binding cannot do both, so the help suggests an arm for each alternative.
    Arms {
        value: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnusedBinding {
    /// The line binds only this name.
    Whole,
    /// The rest of the line must stay, as in `(x, _) = pair` or the result of
    /// an effect.
    Part,
    /// The name is also the field's, as in `{x, *} = point`.
    Field,
    /// Each alternative of the pattern binds the name, as `Ok(x) | Error(x)`
    /// does.
    InAlternatives,
    /// The line gives the name its next value.
    Again,
    /// A string in the same definition contains `{name}`.
    InBraces,
}

impl Warning {
    pub fn at(self, ModuleSite { module, span }: ModuleSite) -> PassError {
        let other = match self {
            Self::FailedTest { first } => Some((first, "first tested here")),
            Self::IdleParameter { passed, .. } => Some((passed, "passed on here")),
            _ => None,
        };
        let warning = Message::from(self).at(module, span);
        match other {
            Some((other, label)) => warning.also(module, other, label),
            None => warning,
        }
    }
}

impl From<Warning> for Message {
    #[expect(clippy::too_many_lines, reason = "one arm for each warning")]
    fn from(warning: Warning) -> Self {
        match warning {
            Warning::BlocksInTask { routine } => {
                Self::new("this call may stop every task on the thread")
                    .note(format!("it leads to the system's `{routine}`, which blocks"))
            }
            Warning::IgnoredResult { value, around } => {
                let warning = Self::new("this `Result` is ignored");
                let value = shortened(&value);
                warning.help(match around {
                    Around::Result => {
                        format!("return its error with `?`, or discard it: `_ = {value}`")
                    }
                    Around::Main { host } => format!(
                        "test it, `{value} is Ok(_) else return {host}.exit!(1)`, or discard it: `_ = {value}`"
                    ),
                    Around::Other => format!(
                        "test it, `{value} is Ok(_) else return …`, or discard it: `_ = {value}`"
                    ),
                })
            }
            Warning::SelfBinding { name } => {
                Self::new(format!("this line binds `{name}` to itself")).help("remove the line")
            }
            Warning::UnusedImport { name } => {
                Self::new(format!("this import of `{name}` is unused")).help("remove it")
            }
            Warning::UnusedDefinition { name } => {
                Self::new(format!("this definition of `{name}` is unused"))
                    .help(format!("remove it, or name it `_{name}`"))
            }
            Warning::CertainTest { instead } => {
                let warning = Self::new("this test is always true");
                match instead {
                    InsteadOfTest::Nothing => warning.help("remove the test"),
                    InsteadOfTest::Binding(line) => {
                        warning.help(format!("write a binding on its own line: `{line}`"))
                    }
                    InsteadOfTest::Arms { value } => warning.help(format!(
                        "match each alternative in an arm of its own: `{} is ( … )`",
                        shortened(&value)
                    )),
                }
            }
            Warning::DecidedTest {
                result,
                certainty,
                instead,
            } => decided_test(result, &certainty, instead),
            Warning::ComparedWithItself {
                result,
                method,
                nan,
            } => compared_with_itself(result, method, nan),
            Warning::SameBranches => Self::new("both branches of this `if` are the same")
                .help("write the code once, without the `if`"),
            Warning::SameEarlyReturn => {
                Self::new("this line returns what the lines after it return").help("remove it")
            }
            Warning::FailedTest { .. } => {
                Self::new("this test is always false here").label("tested again here")
            }
            Warning::IdleParameter { name, function, .. } => Self::new(format!(
                "`{name}` is read only to call `{function}` again"
            ))
            .help(format!(
                "remove it, here and where `{function}` is called, or name it `_{name}`"
            )),
            Warning::EndlessCall { function } => {
                Self::new(format!("this call of `{function}` never returns")).note(format!(
                    "`{function}` is called again with the same arguments"
                ))
            }
            Warning::SelfComparison => Self::new("this expectation compares a value with itself")
                .help("compare it with the value it should be, or call `equals` to test that"),
            Warning::CertainExpectation => Self::new("this expectation is always true")
                .help("remove the `True`, or the expectation"),
            Warning::LeftInDbg => Self::new("this `dbg` is left in")
                .note("it writes its value in `faun run` and `faun test`, and nothing in a built program")
                .help("remove it"),
            Warning::UnusedBinding { name, kind } => unused_binding(&name, &kind),
        }
    }
}

impl Always {
    const fn text(self) -> &'static str {
        match self {
            Self::True => "true",
            Self::False => "false",
        }
    }
}

fn decided_test(result: Always, certainty: &Certainty, instead: Option<String>) -> Message {
    let warning = Message::new(format!("this test is always {}", result.text()));
    let warning = match certainty {
        Certainty::NeverBelow { kind, least } => {
            warning.note(format!("{kind} is never below {least}"))
        }
        Certainty::NeverAbove { kind, greatest } => {
            warning.note(format!("{kind} is never above {greatest}"))
        }
        Certainty::AlwaysIs { kind, value } => warning.note(format!("{kind} is always {value}")),
        Certainty::NeverBoth { first, second } => {
            warning.note(format!("`{first}` and `{second}` are never both true"))
        }
        Certainty::AlwaysOne { first, second } => {
            warning.note(format!("one of `{first}` and `{second}` is always true"))
        }
        Certainty::Together => warning.note(match result {
            Always::True => "every number passes one of them",
            Always::False => "no number passes them all",
        }),
    };
    match (instead, result) {
        (Some(test), _) => warning.help(format!("write `{test}`")),
        (None, Always::True) => warning.help("remove the test"),
        (None, Always::False) => warning,
    }
}

fn compared_with_itself(result: Always, method: &str, nan: Option<String>) -> Message {
    let warning = Message::new("this test compares a value with itself")
        .label(format!("this is always {}", result.text()));
    match nan {
        Some(test) => warning
            .note("the NaN equals itself")
            .help(format!("test for the NaN: `{test}`")),
        None => warning.help(format!(
            "compare it with another value, or call `{method}` to compare it with itself"
        )),
    }
}

/// Returns the code, or `…` if it is too long for a help.
fn shortened(code: &str) -> &str {
    const LONGEST: usize = 40;
    if code.contains('\n') || code.chars().count() > LONGEST {
        "…"
    } else {
        code
    }
}

fn unused_binding(name: &str, kind: &UnusedBinding) -> Message {
    let warning = Message::new(format!("this binding of `{name}` is unused"));
    match kind {
        UnusedBinding::Whole => warning.help(format!("remove the line, or name it `_{name}`")),
        UnusedBinding::Part => warning.help(format!("name it `_{name}`")),
        UnusedBinding::Field => warning.help(format!(
            "write `{name}: _`, or leave the field out with `*`"
        )),
        UnusedBinding::InAlternatives => {
            warning.help(format!("name it `_{name}` in each alternative"))
        }
        UnusedBinding::Again => warning.label("bound again here").help(format!(
            "read `{name}` after this line, or remove the binding"
        )),
        UnusedBinding::InBraces => warning
            .note(format!("`{{{name}}}` in a string is only text"))
            .help(format!("insert the value into the string: `${{{name}}}`")),
    }
}

/// A comment directly above the header. A comment describes the module only if
/// a blank line follows it.
pub fn comment_above_header() -> Message {
    Message::new("the comment above this line is not in the documentation")
        .help("leave a blank line below the comment, which makes it the module's")
}

pub fn undocumented(name: &str) -> Message {
    Message::new(format!("`{name}` has no comment"))
        .help("write what it returns in a comment directly above it")
}

/// Adds a note with the total number of warnings to the last one shown.
pub fn last_shown(warning: Diagnostic, count: usize) -> Diagnostic {
    warning.note(format!(
        "these are the first {ERRORS_SHOWN} of {count} warnings"
    ))
}
