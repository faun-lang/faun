//! Signatures and declared types, and the clauses that follow them.

use crate::diagnostic::{Advised, Message, ModuleSite, PassError, counted, with_article};
use crate::methods::INSPECT_NOTE;

pub fn miscounted_parameters(name: &str, expected: usize, written: usize) -> Message {
    Message::new(format!(
        "`{name}` takes {}, but this clause has {written}",
        counted(expected, "parameter")
    ))
}

/// The code that sets how many parameters every clause of a definition has.
#[derive(Clone, Copy, Debug)]
pub enum ParameterCount {
    FirstClause(usize),
    Signature(usize),
}

pub fn because_of_count(
    error: PassError,
    ModuleSite { module, span }: ModuleSite,
    decided: ParameterCount,
) -> PassError {
    let parameters = |count| counted(count, "parameter");
    let label = match decided {
        ParameterCount::FirstClause(0) => "this clause has no parameters".to_owned(),
        ParameterCount::FirstClause(count) => format!("this clause has {}", parameters(count)),
        ParameterCount::Signature(0) => "the signature has no parameters".to_owned(),
        ParameterCount::Signature(count) => format!("the signature has {}", parameters(count)),
    };
    error.also(module, span, label)
}

/// A clause takes a tuple where the signature has several parameters, or the
/// other way around.
pub fn parameters_or_tuple(error: PassError) -> PassError {
    error.note("`(A, B) -> C` takes 2 parameters, and `((A, B)) -> C` takes one tuple")
}

/// The definition `name` has a signature but no clause. `member` is the name
/// that a clause is written with.
pub fn needs_clause(name: &str, member: &str, parameters: usize) -> Message {
    let clause = match parameters {
        0 => format!("{member} = …"),
        _ => format!("{member}({}) -> …", vec!["_"; parameters].join(", ")),
    };
    let error = Message::new(format!("`{name}` needs a clause"))
        .help(format!("write a clause: `{clause}`"));
    if name == member {
        return error;
    }
    error.note("the compiler derives only `equals`, `compare`, `inspect` and `hash_into`")
}

/// The clauses below the signature of `name` are named `similar`.
pub fn clauses_named_otherwise(name: &str, similar: &str) -> Message {
    Message::new(format!("`{name}` needs a clause")).help(format!(
        "name its clauses alike: `{similar}` has no signature"
    ))
}

/// The definition `name!` has a signature without parameters.
pub fn effect_without_parameters(name: &str, member: &str) -> Message {
    Message::new(format!("effect `{name}` needs a parameter"))
        .note("a value runs nothing, so only a function can be an effect")
        .help(format!("give it one, and define it: `{member}(host) -> …`"))
}

/// The definition `name` is `T.to_str`.
pub fn to_str_needs_clause(name: &str) -> Message {
    Message::new(format!("`{name}` needs a clause"))
        .note(INSPECT_NOTE)
        .help("rename it `inspect`, which the compiler derives")
}

pub fn hole_with_where() -> Message {
    Message::new("this signature cannot have both `_` and `where`")
        .note("the compiler infers the bounds of a signature with `_`")
        .help("write a type in place of `_`, or remove the `where`")
}

/// Only the `where` names `variable`.
pub fn unnamed_variable(variable: &str) -> Message {
    Message::new(format!(
        "`where` bounds `{variable}`, but no parameter or result names it"
    ))
    .help(format!(
        "name `{variable}` in a parameter or the result, or remove the bound"
    ))
}

pub fn open_declaration(name: &str) -> Message {
    Message::new(format!("type `{name}` cannot contain `*`"))
        .note("a declared type lists all of its fields and tags")
        .help("remove the `*`, and write it in the signature of a function that takes other fields or tags")
}

pub fn growing_type(name: &str, parameters: &[&str]) -> Message {
    Message::new(format!("type `{name}` contains itself at a larger type"))
        .note("each level would be a larger type, without end")
        .help(format!(
            "write the inner type as it is declared: `{name}({})`",
            parameters.join(", ")
        ))
}

pub fn uninhabited_type(name: &str) -> Message {
    Message::new(format!("type `{name}` has no values"))
        .note(format!(
            "{} would contain recursive values without end",
            with_article(name)
        ))
        .help("add a constructor without recursive fields, such as `Empty`")
}

/// `where Waits`, `where Consumes(T)` or `where Blocks` on a function with a body.
pub fn mark_on_definition() -> Message {
    Message::new("only a target's routine can say `Waits`, `Consumes` or `Blocks`")
        .help("the compiler finds out what a function with a body does from the routines it calls")
}
