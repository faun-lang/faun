//! The lines of a file and of a type's method block: values, functions,
//! signatures, types and bounds.

use crate::diagnostic::{Advised, Message};
use crate::programs::PROGRAM_SHAPE;

/// The name that other languages give the function where a program starts.
const MAIN: &str = "main";

fn start_at_main(error: Message) -> Message {
    error.help(format!(
        "a program starts at `main!`, which takes the host:\n{PROGRAM_SHAPE}"
    ))
}

/// A line at the top level that does not start with a name.
#[must_use]
pub fn line_needs_name() -> Message {
    Message::new("this line needs a name to define")
        .help("start with a name: `name = …` or `name(x) -> …`")
}

/// An indented line at the top level. It was probably meant as part of a body
/// above it.
#[must_use]
pub fn indented_line_defines_nothing() -> Message {
    Message::new("this line defines nothing")
        .help("write a body of several lines in parentheses: `-> ( … )`")
}

#[must_use]
pub fn name_defines_nothing(name: &str) -> Message {
    let error = Message::new("this line defines nothing");
    if name == MAIN {
        return start_at_main(error);
    }
    error.help(format!("give it a value: `{name} = …`"))
}

/// `f`, whose `(x) -> …` is on the next line.
#[must_use]
pub fn name_above_parenthesis(name: &str) -> Message {
    Message::new("this line defines nothing")
        .help(format!("write the `(` right after the name: `{name}(…)`"))
}

#[must_use]
pub fn call_defines_nothing() -> Message {
    Message::new("this line defines nothing").help("call it from a function: `main!(host) -> …`")
}

/// `f() -> …`.
#[must_use]
pub fn function_needs_parameter(name: &str) -> Message {
    let error = Message::new(format!("function `{name}` needs a parameter"));
    if name == MAIN {
        return start_at_main(error);
    }
    error.help(format!("define a value: `{name} = …`"))
}

/// `f!() -> …`.
#[must_use]
pub fn effect_needs_parameter(name: &str, body: Option<&str>) -> Message {
    let body = body.unwrap_or("…");
    Message::new(format!("effect `{name}` needs a parameter"))
        .help(format!("take the host: `{name}(host) -> {body}`"))
}

/// `f -> …`.
#[must_use]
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

/// `f! -> …`.
#[must_use]
pub fn effect_arrow_needs_parameters(head: &str, body: Option<&str>) -> Message {
    let body = body.unwrap_or("…");
    Message::new(format!("`{head}` needs parameters before its `->`"))
        .help(format!("write its parameters: `{head}(host) -> {body}`"))
}

/// `f(x) = …`.
#[must_use]
pub fn function_with_equals(head: &str, body: Option<&str>) -> Message {
    let body = body.unwrap_or("…");
    Message::new(format!("function `{head}` needs `->`, not `=`"))
        .help(format!("write `{head} -> {body}`"))
}

/// `name! = …`, where `pure` is the name without its `!`.
#[must_use]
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
#[must_use]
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

#[must_use]
pub fn effect_passed_to_pure(function: &str, effect: &str) -> Message {
    Message::new(format!(
        "`{function}` is pure, so it cannot take the effect `{effect}`"
    ))
    .help(format!(
        "rename `{function}` to `{function}!`, here and where it is called"
    ))
}

/// `Name(x) -> …`, where `lowercase` is a name for the function.
#[must_use]
pub fn type_name_as_function(name: &str, lowercase: &str) -> Message {
    Message::new(format!("`{name}` is a type's name, not a function's")).help(format!(
        "start a function's name with a lowercase letter: `{lowercase}`"
    ))
}

/// `name : Type = value`.
#[must_use]
pub fn signature_with_value(name: &str, value: Option<&str>) -> Message {
    let value = value.unwrap_or("…");
    Message::new(format!("signature `{name}` cannot have a value")).help(format!(
        "write the value on its own line, below the signature: `{name} = {value}`"
    ))
}

/// `name(x) : types`.
#[must_use]
pub fn signature_with_parameters(name: &str, types: Option<&str>, result: Option<&str>) -> Message {
    let result = || format!("… -> {}", result.unwrap_or("…"));
    let types = types.map_or_else(result, str::to_owned);
    Message::new(format!("signature `{name}` cannot name parameters"))
        .help(format!("write only the types: `{name} : {types}`"))
}

#[must_use]
pub fn signature_with_methods(name: &str) -> Message {
    Message::new(format!("signature `{name}` cannot have a method block"))
}

#[must_use]
pub fn not_a_type_name(written: &str) -> Message {
    Message::new(format!("`{written}` is not a type's name"))
}

#[must_use]
pub fn not_a_type_parameter(written: &str) -> Message {
    Message::new(format!("`{written}` cannot be a type parameter"))
        .help("write a lowercase name: `a`")
}

/// `Name() : …`.
#[must_use]
pub fn type_with_empty_parentheses(name: &str) -> Message {
    Message::new(format!(
        "type `{name}` needs a parameter in its parentheses"
    ))
    .help(format!("remove the parentheses: `{name}`"))
}

/// `Name : a -> b`, where `function` is the function's type.
#[must_use]
pub fn type_as_function(name: &str, function: Option<&str>) -> Message {
    let function = function.unwrap_or("… -> …");
    Message::new(format!("type `{name}` cannot be a function")).help(format!(
        "name a function's type with `=`: `{name} = {function}`"
    ))
}

#[must_use]
pub fn type_with_bounds(name: &str) -> Message {
    Message::new(format!("type `{name}` cannot have a `where`"))
        .help("move its bounds to the signatures that need them")
}

/// `Name : [A, *]`.
#[must_use]
pub fn type_with_open_tags(name: &str) -> Message {
    Message::new(format!("type `{name}` cannot end its tags with `*`"))
        .help("list every tag here, and write `*` in the signatures that take more")
}

/// `Name = where bounded.member : …`, where `bounds` is what follows the `=`.
#[must_use]
pub fn named_bounds_need_parameter(name: &str, bounded: &str, bounds: Option<&str>) -> Message {
    let bounds = bounds.unwrap_or("where …");
    Message::new(format!("set of bounds `{name}` needs a parameter")).help(format!(
        "name what they bound: `{name}({bounded}) = {bounds}`"
    ))
}

#[must_use]
pub fn bounds_with_comma() -> Message {
    Message::new("these bounds need `&` between them, not a comma").help("write `&` for the comma")
}

/// A bound on its own line, which no `&` joins to the one above.
#[must_use]
pub fn bound_needs_ampersand() -> Message {
    Message::new("this bound needs `&` before it").help("write `&` at the end of the line above")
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

#[must_use]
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
#[must_use]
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
