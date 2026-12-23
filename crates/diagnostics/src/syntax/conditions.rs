//! `if`, `is`, `else` and `return`, and the arms and guards they choose
//! between.

use crate::diagnostic::{Advised, Message};

/// What the conditions of an `if` choose the result of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    Clause,
    Arm,
    Value,
}

impl Case {
    /// What to write where a condition's result would be a `return`.
    const fn early_return_help(self) -> &'static str {
        match self {
            Self::Clause => "write `then`: a clause's result is the function's",
            Self::Arm => {
                "write a block after `then`, and return early on a line of it: \
                 `if condition return …`"
            }
            Self::Value => {
                "return early on a line of its own, above this one: `if condition return …`"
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
}

#[must_use]
pub fn if_needs_parentheses(place: NestedIf) -> Message {
    Message::from("this `if` needs parentheses").help(match place {
        NestedIf::Operand => "group it: `(if a then b else c)`",
        NestedIf::AfterThen => "group it: `then (if a then b else c)`",
        NestedIf::AfterReturn => "group it: `return (if a then b else c)`",
        NestedIf::AfterArmThen => "write it before `then` instead: `pattern if a then b else c`",
    })
}

#[must_use]
pub fn if_needs_else() -> Message {
    Message::from("this `if` needs an `else`")
        .help("write the value for a false condition: `if a then b else c`")
}

/// An `if` with no `else` above a line `if … return …`.
#[must_use]
pub fn if_needs_else_before_return() -> Message {
    if_needs_else().help("to return early, write `if condition return …` on a line above this `if`")
}

#[must_use]
pub fn if_after_else() -> Message {
    Message::from("this `if` cannot follow `else`")
        .help("remove the `else`: conditions are tried in order")
}

#[must_use]
pub fn if_with_second_else() -> Message {
    Message::from("this `if` has a second `else`").help(
        "group the `if` to return early where it is false: \
         `(if a then b else c) else return …`",
    )
}

#[must_use]
pub fn if_as_pattern() -> Message {
    Message::from("this `if` is a value, not a pattern")
}

#[must_use]
pub fn condition_with_return(case: Case) -> Message {
    Message::from("this condition needs `then`, not `return`").help(case.early_return_help())
}

#[must_use]
pub fn condition_with_arrow() -> Message {
    Message::from("this condition needs `then`, not `->`")
        .help("write `then` before its result: `if condition then …`")
}

#[must_use]
pub fn condition_after_result() -> Message {
    Message::from("this condition is after the clause's result")
        .help("write the result that needs no condition last, after `else`")
}

#[must_use]
pub fn else_with_return(case: Case) -> Message {
    Message::from("this `else` cannot have a `return`").help(match case {
        Case::Clause => "remove `return`: a clause's result is the function's",
        Case::Arm | Case::Value => case.early_return_help(),
    })
}

#[must_use]
pub fn early_return_with_else() -> Message {
    Message::from("this early return cannot have an `else`")
        .help("remove the `else`: the lines below run where the condition is false")
}

#[must_use]
pub fn early_return_without_return() -> Message {
    Message::from("this early return needs `return` and a value")
}

#[must_use]
pub fn return_needs_condition() -> Message {
    Message::from("this `return` needs a condition")
        .help("return early on a line of its own: `if condition return …`")
}

/// A `return` before what a body returns without it.
#[must_use]
pub fn return_of_last_value() -> Message {
    Message::from("this `return` needs a condition")
        .help("remove `return`: a body returns its last value")
}

#[must_use]
pub fn arm_with_arrow() -> Message {
    Message::from("this arm needs `then`, not `->`")
        .help("write `then` before an arm's result: `pattern then …`")
}

#[must_use]
pub fn arm_needs_pattern() -> Message {
    Message::from("this condition needs a pattern before it")
        .help("write the pattern on the same line: `pattern if condition then …`")
}

#[must_use]
pub fn else_as_arm() -> Message {
    Message::from("this `else` needs a condition before it")
        .help("match what the other arms leave with `_`: `_ then …`")
}

#[must_use]
pub fn arms_need_value() -> Message {
    Message::from("these arms need a value to match")
        .help("write the value and `is` before them: `value is (pattern then result …)`")
}

#[must_use]
pub fn arm_returns_inside_expression() -> Message {
    Message::from("this arm cannot return early from inside an expression")
        .help("bind the result of the `is` on its own line, and use its name here")
}

/// `a is P is Q`.
#[must_use]
pub fn test_of_test() -> Message {
    Message::from("this `is` cannot test the result of another `is`")
        .help("join two tests with `&`: `a is P & b is Q`")
}

/// An operator that binds tighter than the `is` before it.
#[must_use]
pub fn test_needs_parentheses(operator: &str) -> Message {
    Message::from(format!(
        "this `{operator}` needs parentheses around the test before it"
    ))
    .help(format!("group the test: `(x is pattern) {operator} y`"))
}

/// A test as written, `value is pattern`.
#[derive(Clone, Copy, Debug)]
pub struct Test<'a> {
    pub value: &'a str,
    pub pattern: &'a str,
}

/// `value is pattern | alternative`.
#[must_use]
pub fn ungrouped_alternative(test: Option<Test<'_>>, alternative: &str) -> Message {
    let error = Message::from("this alternative is outside the `is` before it")
        .label("this is read as a condition");
    match test {
        Some(Test { value, pattern }) => error.help(format!(
            "group the alternatives: `{value} is ({pattern} | {alternative})`"
        )),
        None => error.help("group the alternatives: `x is (A | B)`"),
    }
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
            Self::RightSide => "this side runs only where the left does not decide",
            Self::ClauseGuard | Self::ArmGuard => {
                "a guard runs only where the patterns before it match"
            }
        }
    }
}

/// A `?` where it might be skipped.
#[must_use]
pub fn skipped_try(place: Skipped) -> Message {
    let message = match place {
        Skipped::RightSide => "`?` cannot return early from the right side of `&` or `|`",
        Skipped::ClauseGuard | Skipped::ArmGuard => "this guard cannot return early with `?`",
    };
    Message::from(message).note(place.why()).help(match place {
        Skipped::RightSide => "bind the value with `?` on the line above, and use its name here",
        Skipped::ClauseGuard => "match the `Result` in the clause's body",
        Skipped::ArmGuard => "bind the value with `?` above the `is`, and use its name here",
    })
}

/// An effect's call where it might be skipped.
#[must_use]
pub fn skipped_effect(effect: &str, place: Skipped) -> Message {
    let message = match place {
        Skipped::RightSide => {
            format!("effect `{effect}` cannot run on the right side of `&` or `|`")
        }
        Skipped::ClauseGuard | Skipped::ArmGuard => {
            format!("effect `{effect}` cannot run in a guard")
        }
    };
    Message::from(message).note(place.why()).help(match place {
        Skipped::RightSide => "call it on the line above, and use its result here",
        Skipped::ClauseGuard => "call it in the clause's body, and test its result there",
        Skipped::ArmGuard => "call it above the `is`, and use its result here",
    })
}
