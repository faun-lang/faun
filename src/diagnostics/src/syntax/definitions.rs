//! The lines of a file and of a type's method block: values, functions,
//! signatures, types and bounds.

use crate::diagnostic::{Advised, Message};
use crate::programs::PROGRAM_SHAPE;

include!(concat!(env!("OUT_DIR"), "/definitions.rs"));

/// The name that other languages give the function where a program starts.
const MAIN: &str = "main";

fn start_at_main(error: Message) -> Message {
    error.help(format!(
        "a program starts at `main!`, which takes the host:\n{PROGRAM_SHAPE}"
    ))
}

pub fn name_defines_nothing(name: &str) -> Message {
    let error = Message::new("this line defines nothing");
    if name == MAIN {
        return start_at_main(error);
    }
    error.help(format!("give it a value: `{name} = …`"))
}

/// `f() -> …`.
pub fn function_needs_parameter(name: &str) -> Message {
    let error = Message::new(format!("function `{name}` needs a parameter"));
    if name == MAIN {
        return start_at_main(error);
    }
    error.help(format!("define a value: `{name} = …`"))
}

/// `f -> …`.
pub fn arrow_needs_parameters(head: &str, body: Option<&str>) -> Message {
    let error = Message::new(format!("`{head}` needs parameters before its `->`"));
    if head == MAIN {
        return start_at_main(error);
    }
    let body = body.unwrap_or("…");
    error
        .help(format!("define a value: `{head} = {body}`"))
        .help(format!("define a function: `{head}(x) -> {body}`"))
}

/// `name! = …`, where `pure` is the name without its `!`.
pub fn effect_as_value(effect: &str, pure: &str, value: Option<&str>) -> Message {
    let value = value.unwrap_or("…");
    Message::new(format!("value `{effect}` cannot be an effect"))
        .help(format!("remove the `!`: `{pure} = {value}`"))
        .help(format!(
            "define an effect with parameters: `{effect}(host) -> …`"
        ))
}

/// A function written as a lambda with a name, `f = (a, b) -> …` or `f = |a, b|
/// …`.
#[derive(Clone, Copy, Debug)]
pub struct NamedFunction<'a> {
    pub name: &'a str,
    pub parameters: &'a str,
    /// The code of its result, or `None` if that is too long to show.
    pub body: Option<&'a str>,
}

/// `f = (a, b) -> …` outside a block.
pub fn parameters_after_name(function: NamedFunction<'_>) -> Message {
    let NamedFunction {
        name,
        parameters,
        body,
    } = function;
    let body = body.unwrap_or("…");
    Message::new(format!(
        "function `{name}` needs its parameters beside its name"
    ))
    .help(format!("write `{name}({parameters}) -> {body}`"))
}

/// `name(x) : types`.
pub fn signature_with_parameters(name: &str, types: Option<&str>, result: Option<&str>) -> Message {
    let result = || format!("… -> {}", result.unwrap_or("…"));
    let types = types.map_or_else(result, str::to_owned);
    Message::new(format!("signature `{name}` cannot name parameters"))
        .help(format!("write only the types: `{name} : {types}`"))
}

/// An item that only the top level of a file can contain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileItem {
    PackageHeader,
    Import,
    Export,
    Type,
    Alias,
    Bounds,
}

impl FileItem {
    const fn noun(self) -> &'static str {
        match self {
            Self::PackageHeader => "a package header",
            Self::Import => "an import",
            Self::Export => "an export",
            Self::Type => "a type",
            Self::Alias => "an alias",
            Self::Bounds => "a name for bounds",
        }
    }
}

pub fn item_in_method_block(item: FileItem) -> Message {
    let item = item.noun();
    Message::new(format!("this method block cannot contain {item}"))
        .help("move it out of the block")
}

/// A type that lists its members and can end with a `*`, such as `[A, *]` or
/// `{x: Nat, *}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowKind {
    Tags,
    Fields,
}

impl RowKind {
    pub(super) const fn noun(self) -> &'static str {
        match self {
            Self::Tags => "tag row",
            Self::Fields => "record type",
        }
    }

    pub(super) const fn members(self) -> &'static str {
        match self {
            Self::Tags => "tags",
            Self::Fields => "fields",
        }
    }
}

/// The mistake in the position of a row's `*`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MisplacedStar {
    BeforeMember,
    Second,
    WithoutComma,
}

/// `written` has all the row's members, including those after the `*`.
pub fn misplaced_star(row: RowKind, star: MisplacedStar, written: &[&str]) -> Message {
    let (noun, members) = (row.noun(), row.members());
    let error = match star {
        MisplacedStar::BeforeMember => {
            Message::new(format!("this {noun} cannot have {members} after its `*`"))
        }
        MisplacedStar::Second => Message::new(format!("this {noun} cannot have a second `*`")),
        MisplacedStar::WithoutComma => Message::new("this `*` needs a comma before it"),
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
