//! The lines of a file and of a type's method block: values, functions,
//! signatures, types and constraints.

use crate::diagnostic::{Advised, Message};
use crate::programs::PROGRAM_SHAPE;

/// A file's line that begins with no name.
#[must_use]
pub fn line_needs_name() -> Message {
    Message::from("this line needs a name to define")
        .help("start with a name: `name = …` or `name(x) -> …`")
}

/// An indented line of a file, taken for one of a body above it.
#[must_use]
pub fn indented_line_defines_nothing() -> Message {
    Message::from("this line defines nothing")
        .help("write a body of several lines in parentheses: `-> ( … )`")
}

#[must_use]
pub fn name_defines_nothing(name: &str) -> Message {
    Message::from("this line defines nothing").help(format!("give it a value: `{name} = …`"))
}

#[must_use]
pub fn call_defines_nothing() -> Message {
    Message::from("this line defines nothing").help("call it from a function: `main!(host) -> …`")
}

/// `f() -> …`.
#[must_use]
pub fn function_needs_parameter(name: &str) -> Message {
    let error = Message::from(format!("function `{name}` needs a parameter"));
    if name == "main" {
        return error.help(format!(
            "a program starts at `main!`, which takes the host:\n{PROGRAM_SHAPE}"
        ));
    }
    error.help(format!("define a value: `{name} = …`"))
}

/// `f!() -> …`.
#[must_use]
pub fn effect_needs_parameter(name: &str) -> Message {
    Message::from(format!("effect `{name}` needs a parameter"))
        .help(format!("take the host: `{name}(host) -> …`"))
}

/// `f -> …`.
#[must_use]
pub fn arrow_needs_parameters(head: &str) -> Message {
    Message::from(format!("`{head}` needs parameters before its `->`"))
        .help(format!("define a value: `{head} = …`"))
        .help(format!("define a function: `{head}(x) -> …`"))
}

/// `f! -> …`.
#[must_use]
pub fn effect_arrow_needs_parameters(head: &str) -> Message {
    Message::from(format!("`{head}` needs parameters before its `->`"))
        .help(format!("write its parameters: `{head}(host) -> …`"))
}

/// `f(x) = …`.
#[must_use]
pub fn function_with_equals(head: &str) -> Message {
    Message::from(format!("function `{head}` needs `->`, not `=`"))
        .help(format!("write `{head} -> …`"))
}

/// `name! = …`, where `pure` is the name without its `!`.
#[must_use]
pub fn effect_as_value(effect: &str, pure: &str) -> Message {
    Message::from(format!("value `{effect}` cannot be an effect"))
        .help(format!("remove the `!`: `{pure} = …`"))
        .help(format!(
            "define an effect with parameters: `{effect}(host) -> …`"
        ))
}

/// `f = (a, b) -> …`.
#[must_use]
pub fn parameters_after_name(function: &str, parameters: &str) -> Message {
    Message::from(format!(
        "function `{function}` needs its parameters beside its name"
    ))
    .help(format!("write `{function}({parameters}) -> …`"))
}

#[must_use]
pub fn effect_passed_to_pure(function: &str, effect: &str) -> Message {
    Message::from(format!(
        "`{function}` is pure, so it cannot take the effect `{effect}`"
    ))
    .help(format!(
        "rename `{function}` to `{function}!`, here and where it is called"
    ))
}

/// `Name(x) -> …`.
#[must_use]
pub fn type_name_as_function(name: &str) -> Message {
    Message::from(format!("`{name}` is a type's name, not a function's"))
        .help("start a function's name with a lowercase letter")
}

/// `name : Type = value`.
#[must_use]
pub fn signature_with_value(name: &str) -> Message {
    Message::from(format!("signature `{name}` cannot have a value")).help(format!(
        "write the value on its own line, below the signature: `{name} = …`"
    ))
}

/// `name(x) : …`.
#[must_use]
pub fn signature_with_parameters(name: &str) -> Message {
    Message::from(format!("signature `{name}` cannot name parameters"))
        .help(format!("write only the types: `{name} : … -> …`"))
}

#[must_use]
pub fn signature_with_methods(name: &str) -> Message {
    Message::from(format!("signature `{name}` cannot have a method block"))
}

#[must_use]
pub fn not_a_type_name(written: &str) -> Message {
    Message::from(format!("`{written}` is not a type's name"))
}

#[must_use]
pub fn not_a_type_parameter(written: &str) -> Message {
    Message::from(format!("`{written}` cannot be a type parameter"))
        .help("write a lowercase name: `a`")
}

#[must_use]
pub fn type_as_function(name: &str) -> Message {
    Message::from(format!("type `{name}` cannot be a function"))
}

#[must_use]
pub fn type_with_constraints(name: &str) -> Message {
    Message::from(format!("type `{name}` cannot have `where` constraints"))
        .help("move them to the signatures that need them")
}

/// `Name : [A, *]`.
#[must_use]
pub fn type_with_open_tags(name: &str) -> Message {
    Message::from(format!("type `{name}` cannot end its tags with `*`"))
        .help("list every tag here, and write `*` in the signatures that take more")
}

#[must_use]
pub fn constraint_alias_needs_parameter(name: &str) -> Message {
    Message::from(format!("constraint alias `{name}` needs a parameter"))
        .help(format!("write `{name}(a) = where …`"))
}

#[must_use]
pub fn constraints_with_comma() -> Message {
    Message::from("constraints are joined by `&`").help("write `&` for the comma")
}

/// A constraint on its own line, which no `&` joins to the one above.
#[must_use]
pub fn constraint_needs_ampersand() -> Message {
    Message::from("this constraint needs `&` before it")
        .help("write `&` at the end of the line above")
}

/// What only a file may define.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileItem {
    PackageHeader,
    Import,
    Export,
    Type,
    Alias,
    ConstraintAlias,
}

impl FileItem {
    const fn noun(self) -> &'static str {
        match self {
            Self::PackageHeader => "a package header",
            Self::Import => "an import",
            Self::Export => "an export",
            Self::Type => "a type",
            Self::Alias => "an alias",
            Self::ConstraintAlias => "a constraint alias",
        }
    }
}

#[must_use]
pub fn item_in_method_block(item: FileItem) -> Message {
    let item = item.noun();
    Message::from(format!("this method block cannot contain {item}"))
        .help("move it out of the block")
}

/// A type written as a list of members that a `*` may leave open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowKind {
    Tags,
    Fields,
}

impl RowKind {
    const fn noun(self) -> &'static str {
        match self {
            Self::Tags => "tag row",
            Self::Fields => "record type",
        }
    }

    const fn members(self) -> &'static str {
        match self {
            Self::Tags => "tags",
            Self::Fields => "fields",
        }
    }
}

/// What is wrong with where a row's `*` stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MisplacedStar {
    BeforeMember,
    Second,
    WithoutComma,
}

/// `written` holds the row's members, those after the `*` too.
#[must_use]
pub fn misplaced_star(row: RowKind, star: MisplacedStar, written: &[&str]) -> Message {
    let (noun, members) = (row.noun(), row.members());
    let error = match star {
        MisplacedStar::BeforeMember => {
            Message::from(format!("this {noun} cannot have {members} after its `*`"))
        }
        MisplacedStar::Second => Message::from(format!("this {noun} cannot have a second `*`")),
        MisplacedStar::WithoutComma => Message::from("this `*` needs a comma before it"),
    };
    if written.is_empty() {
        return error.help(match row {
            RowKind::Tags => "write `[*]` for any tags",
            RowKind::Fields => "write `{*}` for any fields",
        });
    }
    let written = written.join(", ");
    error.help(match row {
        RowKind::Tags => format!("write `[{written}, *]` for these tags or any others"),
        RowKind::Fields => format!("write `{{{written}, *}}` for these fields or any others"),
    })
}
