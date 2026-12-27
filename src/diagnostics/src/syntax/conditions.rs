//! `if`, `is`, `else` and `return`, and the arms and guards they choose
//! between.

use crate::diagnostic::{Advised, Message};

include!(concat!(env!("OUT_DIR"), "/conditions.rs"));

/// What the conditions of an `if` choose the result of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    Clause,
    Arm,
    Value,
    /// An `if` that is the whole body of a function.
    Body,
}

impl Case {
    /// What to write where a condition's result would be a `return`, which
    /// `line` does.
    fn early_return_help(self, line: &str) -> String {
        match self {
            Self::Clause => "write `then`: the result is already the function's".to_owned(),
            Self::Arm => {
                format!("write a block after `then`, and return early on a line of it: `{line}`")
            }
            Self::Body => {
                format!("a body that returns early is a block: `-> ( {line} … )`")
            }
            Self::Value => {
                format!("return early on a line of its own, above this one: `{line}`")
            }
        }
    }
}

/// Where an `if` stands that must be grouped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NestedIf {
    Operand,
    AfterThen,
    AfterReturn,
    /// After an arm's `then`, where a guard before the `then` says the same.
    AfterArmThen,
    /// After an arm's `then`, where the condition has an effect's call or a
    /// `?`, which a guard cannot have.
    AfterArmThenWithStep,
}

/// `written` is the whole `if`, where it is short enough to show.
pub fn if_needs_parentheses(place: NestedIf, written: Option<&str>) -> Message {
    let written = written.unwrap_or("if a then b else c");
    let error = Message::new("this `if` needs parentheses");
    match place {
        NestedIf::Operand => error.help(format!("group it: `({written})`")),
        NestedIf::AfterThen | NestedIf::AfterArmThenWithStep => {
            error.help(format!("group it: `then ({written})`"))
        }
        NestedIf::AfterReturn => error.help(format!("group it: `return ({written})`")),
        NestedIf::AfterArmThen => Message::new("this `if` cannot follow an arm's `then`")
            .help(format!("remove the `then`: `pattern {written}`")),
    }
}

/// What the `then` of an `if` with no `else` does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OnlyBranch {
    /// It calls an effect for what it does, so nothing is the other branch.
    Effect,
    Value,
}

/// `written` is the `if` up to where its `else` would be.
pub fn if_needs_else(branch: OnlyBranch, written: Option<&str>) -> Message {
    let error = Message::new("this `if` needs an `else`");
    match (branch, written) {
        (OnlyBranch::Effect, Some(written)) => error.help(format!(
            "do nothing where the condition is false: `{written} else {{}}`"
        )),
        (OnlyBranch::Effect, None) => {
            error.help("do nothing where the condition is false: write `else {}` after it")
        }
        (OnlyBranch::Value, written) => {
            let written = written.unwrap_or("if a then b");
            error.help(format!(
                "write the value for a false condition: `{written} else …`"
            ))
        }
    }
}

/// An `if` with no `else` before another line of a block, which `early` is
/// with a `return`.
pub fn if_needs_else_or_return(written: Option<&str>, early: Option<&str>) -> Message {
    let early = early.unwrap_or("if a return b");
    if_needs_else(OnlyBranch::Value, written).help(format!("return early: `{early}`"))
}

/// An `if` with no `else` above a line `if … return …`.
pub fn if_needs_else_before_return(branch: OnlyBranch, written: Option<&str>) -> Message {
    if_needs_else(branch, written)
        .help("to return early, write `if condition return …` on a line above this `if`")
}

/// `if condition return result`, which `written` is.
pub fn condition_with_return(case: Case, written: Option<&str>) -> Message {
    let line = written.unwrap_or("if condition return …");
    Message::new("this condition needs `then`, not `return`").help(case.early_return_help(line))
}

/// `if condition then value else return result`, as `written` in a line that
/// returns early, `condition else return result`.
pub fn else_with_return(case: Case, written: Option<&str>) -> Message {
    let error = Message::new("this `else` cannot have a `return`");
    match case {
        Case::Clause | Case::Body => {
            error.help("remove `return`: the result is already the function's")
        }
        Case::Arm | Case::Value => {
            error.help(case.early_return_help(written.unwrap_or("condition else return …")))
        }
    }
}

/// `if a then name = b`, as `written` with the name first.
pub fn if_binds_name(name: &str, written: Option<&str>) -> Message {
    let error = Message::new(format!("this `if` cannot bind `{name}` in only one branch"));
    match written {
        Some(written) => error.help(format!("bind the result of the `if`: `{written}`")),
        None => error.help(format!(
            "bind the result of the `if`: `{name} = if … then … else {name}`"
        )),
    }
}

/// An operator that binds no looser than the `is` before it, with the test
/// and the operand on each side of it.
pub fn test_needs_parentheses(operator: &str, [test, operand]: [&str; 2]) -> Message {
    Message::new(format!(
        "this `{operator}` needs parentheses around the `is` before it"
    ))
    .help(format!("group the `is`: `({test}) {operator} {operand}`"))
}

/// `value is (…)?` or `value is (…).method()`, whose arms have `after` them
/// what begins with `next`.
pub fn arms_need_parentheses(next: &str, value: Option<&str>, after: Option<&str>) -> Message {
    let value = value.unwrap_or("value");
    let after = after.unwrap_or(next);
    Message::new(format!(
        "this `{next}` needs parentheses around the `is` before it"
    ))
    .help(format!("group the `is`: `({value} is (…)){after}`"))
}

/// A test as written, `value is pattern`.
#[derive(Clone, Copy, Debug)]
pub struct Test<'a> {
    pub value: &'a str,
    pub pattern: &'a str,
}

/// `value is pattern | alternative`.
pub fn ungrouped_alternative(test: Test<'_>, alternative: &str) -> Message {
    let Test { value, pattern } = test;
    Message::new("this alternative is outside the `is` before it")
        .label("this is read as a condition")
        .help(format!(
            "group the alternatives: `{value} is ({pattern} | {alternative})`"
        ))
}

/// Where a step might be skipped, and so may not stand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Skipped {
    /// The right of `&` or `|`, which on `Bool` runs only where the left
    /// does not decide.
    RightSide,
    /// A clause's guard, tried only where the patterns before it match.
    ClauseGuard,
    /// An arm's guard, tried only where its pattern matches.
    ArmGuard,
}

impl Skipped {
    const fn why(self) -> &'static str {
        match self {
            Self::RightSide => {
                "the rule is one for every type, because a `Bool` on the left can decide alone"
            }
            Self::ClauseGuard | Self::ArmGuard => {
                "a guard runs only where the patterns before it match"
            }
        }
    }
}

/// A `?` where it might be skipped.
pub fn skipped_try(place: Skipped) -> Message {
    let message = match place {
        Skipped::RightSide => "`?` cannot return early from the right side of `&` or `|`",
        Skipped::ClauseGuard | Skipped::ArmGuard => "this guard cannot return early with `?`",
    };
    Message::new(message).note(place.why()).help(match place {
        Skipped::RightSide => "bind the value with `?` on the line above, and use its name here",
        Skipped::ClauseGuard => "match the `Result` in the clause's body",
        Skipped::ArmGuard => {
            "try the value in the arm's result: `pattern then (if … then … else …)`"
        }
    })
}

/// An effect's call where it might be skipped.
pub fn skipped_effect(effect: &str, place: Skipped) -> Message {
    let message = match place {
        Skipped::RightSide => {
            format!("effect `{effect}` cannot run on the right side of `&` or `|`")
        }
        Skipped::ClauseGuard | Skipped::ArmGuard => {
            format!("effect `{effect}` cannot run in a guard")
        }
    };
    Message::new(message).note(place.why()).help(match place {
        Skipped::RightSide => "call it on the line above, and use its result here",
        Skipped::ClauseGuard => "call it in the clause's body, and test its result there",
        Skipped::ArmGuard => "call it in the arm's result: `pattern then (if … then … else …)`",
    })
}
