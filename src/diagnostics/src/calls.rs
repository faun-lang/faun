//! Calls whose arguments do not fit what is called.

use crate::Span;
use crate::diagnostic::{
    Advised, Message, ModuleSite, PassError, Piece, Rewrite, counted, given, with_article,
};
use crate::types::wrong_type;

/// The function or constructor that a call names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Called<'a> {
    Named(&'a str),
    Unnamed,
    Constructor(&'a str),
}

#[must_use]
pub fn miscounted(called: Called<'_>, expected: usize, written: usize) -> Message {
    let written = given(written);
    let arguments = || counted(expected, "argument");
    Message::new(match called {
        Called::Named(name) => format!("`{name}` takes {}, but {written} given", arguments()),
        Called::Unnamed => format!("this function takes {}, but {written} given", arguments()),
        Called::Constructor(name) => format!(
            "constructor `{name}` takes {}, but {written} given",
            counted(expected, "field")
        ),
    })
}

/// An argument beyond those that the callee takes.
#[derive(Clone, Debug)]
pub struct ExtraArgument {
    pub at: ModuleSite,
    /// The type, or `_` if it is not known. The type of a numeral is not known.
    pub ty: String,
}

#[must_use]
pub fn extra_arguments(error: PassError, extra: &[ExtraArgument]) -> PassError {
    remove_extra_arguments(mark_extra_arguments(error, extra), extra.len())
}

#[must_use]
pub fn mark_extra_arguments(error: PassError, extra: &[ExtraArgument]) -> PassError {
    extra.iter().fold(error, |error, ExtraArgument { at, ty }| {
        let label = if ty == "_" {
            "unexpected argument".to_owned()
        } else {
            format!("unexpected argument of type `{ty}`")
        };
        error.also(at.module, at.span, label)
    })
}

#[must_use]
pub fn remove_extra_arguments(error: PassError, count: usize) -> PassError {
    error.help(if count == 1 {
        "remove the extra argument"
    } else {
        "remove the extra arguments"
    })
}

/// Suggests `m.get(k).ok_or(0)` for `m.get(k, 0)`. `call` is the code
/// `m.get(k`, and `fallback` is `0`.
#[must_use]
pub fn fallback_after(call: Span, fallback: Span) -> Rewrite {
    Rewrite {
        help: "give the value for an `Error` to `ok_or`".to_owned(),
        code: vec![
            Piece::Source(call),
            Piece::text(").ok_or("),
            Piece::Source(fallback),
            Piece::text(")"),
        ],
    }
}

/// The lambda at `lambda` is before `value` in a call of the method `name`.
#[must_use]
pub fn lambda_last(lambda: ModuleSite, name: &str, value: Span) -> PassError {
    Message::new(format!("`{name}` takes its function last"))
        .at(lambda.module, lambda.span)
        .rewritten(Rewrite {
            help: "swap the arguments".to_owned(),
            code: vec![
                Piece::Text(format!("{name}(")),
                Piece::Source(value),
                Piece::text(", "),
                Piece::Source(lambda.span),
                Piece::text(")"),
            ],
        })
}

/// `dbg` takes one argument. The call has none if `extra` is empty. Otherwise
/// `extra` has the places of the arguments after the first.
#[must_use]
pub fn miscounted_dbg(callee: ModuleSite, extra: &[ModuleSite]) -> PassError {
    let given = if extra.is_empty() { 0 } else { extra.len() + 1 };
    let error = miscounted(Called::Named("dbg"), 1, given).at(callee.module, callee.span);
    if extra.is_empty() {
        return error.help("pass the value to write: `dbg(…)`");
    }
    let extra: Vec<_> = extra
        .iter()
        .map(|&at| ExtraArgument {
            at,
            ty: "_".to_owned(),
        })
        .collect();
    extra_arguments(error, &extra)
}

#[must_use]
pub fn dbg_as_callback() -> Message {
    Message::new("`dbg` cannot be passed as a function")
        .note("`dbg` writes the code of its argument, so each needs a call of its own")
        .help("write a lambda: `|x| dbg(x)`")
}

#[derive(Clone, Copy, Debug)]
pub struct MissingArguments<'a> {
    pub called: Called<'a>,
    /// The place of the written arguments, if there are any.
    pub list: Option<ModuleSite>,
    /// The code that names the callee, if a name does.
    pub callee: Option<&'a str>,
    /// The code of the arguments that are written.
    pub given: &'a [String],
    /// The types of the missing arguments. There is at least one, and a type
    /// that is not known is `_`.
    pub types: &'a [String],
    /// The position of each missing argument, from zero.
    pub at: &'a [usize],
}

#[must_use]
pub fn missing_arguments(
    error: PassError,
    MissingArguments {
        called,
        list,
        callee,
        given,
        types,
        at,
    }: MissingArguments<'_>,
) -> PassError {
    let count = types.len();
    let (article, noun) = match called {
        Called::Constructor(_) => ("a", "field"),
        Called::Named(_) | Called::Unnamed => ("an", "argument"),
    };
    let label = match types {
        [one] if one == "_" => format!("{article} {noun} is missing"),
        [one] => format!("{article} {noun} of type `{one}` is missing"),
        [init @ .., last] => format!(
            "{count} {noun}s of types `{}` and `{last}` are missing",
            init.join("`, `")
        ),
        [] => unreachable!("an argument is missing"),
    };
    let error = match list {
        Some(ModuleSite { module, span }) => error.also(module, span, label),
        None => error.label(label),
    };
    let Some(callee) = callee else {
        return error;
    };
    let mut arguments = given.to_vec();
    for &at in at {
        arguments.insert(at.min(arguments.len()), "…".to_owned());
    }
    let plural = if count == 1 { "" } else { "s" };
    error.help(format!(
        "provide the {noun}{plural}: `{callee}({})`",
        arguments.join(", ")
    ))
}

/// The constructor `name`, which takes one record, is given its fields.
#[must_use]
pub fn one_record(error: PassError, name: &str, fields: &[(&str, String)]) -> PassError {
    let fields: Vec<String> = fields
        .iter()
        .map(|(field, value)| format!("{field}: {value}"))
        .collect();
    error.help(format!(
        "pass one record: `{name}({{{}}})`",
        fields.join(", ")
    ))
}

#[must_use]
pub fn suggest_builder(error: PassError, function: &str) -> PassError {
    error.help(format!(
        "to build the record a field at a time, write `{function}.{{…}}`"
    ))
}

/// Suggests `|x| f(a, x)` for `f(a)`. `callee` and `given` are the code of the
/// call. The parameter's name is one that `given` does not contain.
#[must_use]
pub fn pass_rest_later(
    error: PassError,
    callee: &str,
    given: &[String],
    missing: usize,
) -> PassError {
    let is_free = |name: &&str| !given.iter().any(|argument| argument.contains(name));
    let Some(name) = ["x", "y", "z"].into_iter().find(is_free) else {
        return error;
    };
    let rest = parameter_names(name, missing);
    error.help(format!(
        "write a lambda to pass the rest later: `|{rest}| {callee}({}, {rest})`",
        given.join(", ")
    ))
}

/// Returns `name` for one parameter, and `name1, name2` and so on for several.
pub(crate) fn parameter_names(name: &str, count: usize) -> String {
    if count == 1 {
        return name.to_owned();
    }
    let names: Vec<String> = (1..=count).map(|at| format!("{name}{at}")).collect();
    names.join(", ")
}

/// `arguments` runs from the first argument to the last.
#[must_use]
pub fn one_tuple(callee: Span, arguments: Span) -> Rewrite {
    Rewrite {
        help: "pass one tuple".to_owned(),
        code: vec![
            Piece::Source(callee),
            Piece::text("(("),
            Piece::Source(arguments),
            Piece::text("))"),
        ],
    }
}

#[must_use]
pub fn tuple_parts(callee: Span, tuple: Span) -> Rewrite {
    Rewrite {
        help: "pass the tuple's parts".to_owned(),
        code: vec![Piece::Source(callee), Piece::Source(tuple)],
    }
}

#[must_use]
pub fn destructured_tuple(tuple: Span, parts: usize) -> Rewrite {
    Rewrite {
        help: "destructure the tuple, then pass its parts".to_owned(),
        code: vec![
            Piece::Text(format!("({}) = ", parameter_names("x", parts))),
            Piece::Source(tuple),
        ],
    }
}

#[must_use]
pub fn not_a_function(ty: &str) -> Message {
    Message::new(format!(
        "this value is {}, not a function",
        with_article(ty)
    ))
}

/// Names for the parameters in suggested code.
const NAMES: [&str; 6] = ["a", "b", "c", "d", "e", "f"];

fn callback_takes(parameters: usize, arguments: usize) -> Message {
    Message::new(format!(
        "this callback takes {}, but the call passes {}",
        counted(parameters, "parameter"),
        counted(arguments, "argument")
    ))
}

#[must_use]
pub fn miscounted_callback(parameters: usize, arguments: usize) -> Message {
    let error = callback_takes(parameters, arguments);
    match NAMES.get(..arguments) {
        None | Some([]) => error,
        Some(names) => error.help(format!(
            "write a lambda with {}: `|{}| …`",
            counted(arguments, "parameter"),
            names.join(", ")
        )),
    }
}

/// The callback takes several values, and is passed one tuple of them.
#[must_use]
pub fn callback_takes_members(callback: ModuleSite, parameters: usize) -> PassError {
    let error = callback_takes(parameters, 1).at(callback.module, callback.span);
    let Some(names) = NAMES.get(..parameters) else {
        return error;
    };
    let names = names.join(", ");
    error.rewritten(Rewrite {
        help: "take the tuple apart".to_owned(),
        code: vec![
            Piece::Text(format!("|({names})| ")),
            Piece::Source(callback.span),
            Piece::Text(format!("({names})")),
        ],
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CalleeKind {
    Function,
    Method,
    Constructor,
}

impl CalleeKind {
    const fn noun(self) -> &'static str {
        match self {
            Self::Function => "function",
            Self::Method => "method",
            Self::Constructor => "constructor",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Callee<'a> {
    pub kind: CalleeKind,
    pub name: Option<&'a str>,
    pub defined: Option<ModuleSite>,
}

impl Callee<'_> {
    /// The argument at `position`, which is `None` for the only one.
    fn argument(self, position: Option<usize>) -> String {
        match (self.name, position) {
            (Some(name), Some(position)) => format!("argument {position} of `{name}`"),
            (Some(name), None) => format!("the argument of `{name}`"),
            (None, _) => "this argument".to_owned(),
        }
    }

    fn mark_definition(self, error: PassError) -> PassError {
        match self.defined {
            Some(ModuleSite { module, span }) => {
                error.also(module, span, format!("{} defined here", self.kind.noun()))
            }
            None => error,
        }
    }
}

/// `position` counts from one, and is `None` for the only argument.
#[must_use]
pub fn because_of_callee(
    error: PassError,
    callee: Callee<'_>,
    position: Option<usize>,
) -> PassError {
    callee.mark_definition(wrong_type(error, &callee.argument(position)))
}

#[derive(Clone, Debug)]
pub struct WrongArgument {
    /// Its position counts from one.
    pub position: usize,
    pub at: ModuleSite,
    pub expected: String,
    /// The type found, or `None` for a numeral.
    pub found: Option<String>,
}

impl WrongArgument {
    fn label(&self) -> String {
        let expected = &self.expected;
        self.found.as_ref().map_or_else(
            || format!("expected `{expected}`, found a number"),
            |found| format!("expected `{expected}`, found `{found}`"),
        )
    }
}

#[must_use]
pub fn wrong_arguments(callee: Callee<'_>, wrong: &[WrongArgument]) -> PassError {
    let [before @ .., last] = wrong else {
        unreachable!("an argument is wrong")
    };
    let positions: Vec<String> = before
        .iter()
        .map(|argument| argument.position.to_string())
        .collect();
    let of = callee
        .name
        .map_or_else(String::new, |name| format!(" of `{name}`"));
    let title = format!(
        "arguments {} and {}{of} have the wrong types",
        positions.join(", "),
        last.position
    );
    let first = &wrong[0];
    let error = Message::new(title)
        .label(first.label())
        .at(first.at.module, first.at.span);
    let error = wrong[1..].iter().fold(error, |error, other| {
        error.also(other.at.module, other.at.span, other.label())
    });
    callee.mark_definition(error)
}

/// A function without a signature reads fields of a parameter, so it takes a
/// record. The call passes it a value of the declared type `passed`.
#[derive(Clone, Copy, Debug)]
pub struct FieldReader<'a> {
    pub function: &'a str,
    pub arrow: &'a str,
    pub parameters: usize,
    /// The position of the parameter, from zero.
    pub at: usize,
    pub passed: &'a str,
}

#[must_use]
pub fn reads_fields(
    error: PassError,
    FieldReader {
        function,
        arrow,
        parameters,
        at,
        passed,
    }: FieldReader<'_>,
) -> PassError {
    let mut types = vec!["_"; parameters];
    types[at] = passed;
    let types = match types.as_slice() {
        [one] => (*one).to_owned(),
        all => format!("({})", all.join(", ")),
    };
    error
        .note(format!("`{function}` reads the fields of a record"))
        .help(format!(
            "give `{function}` a signature naming the type, `{function} : {types} {arrow} _`, or read the field where the type is known and pass it"
        ))
}

/// A field in a record builder, `f.{a: x, b: y}`, whose value has a type that
/// `f` does not take.
#[derive(Clone, Copy, Debug)]
pub struct BuiltField<'a> {
    pub field: &'a str,
    pub found: &'a str,
    pub expected: &'a str,
    pub function: Option<&'a str>,
}

#[must_use]
pub fn built_field(
    BuiltField {
        field,
        found,
        expected,
        function,
    }: BuiltField<'_>,
) -> Message {
    let function = function.unwrap_or("the function");
    Message::new(format!(
        "field `{field}` is {}, not {}",
        with_article(found),
        with_article(expected)
    ))
    .label(format!("expected `{expected}`"))
    .note(format!(
        "`{function}` is passed each field, so each needs to be {}",
        with_article(expected)
    ))
}

#[must_use]
pub fn miscounted_builder(function: Option<&str>, parameters: usize) -> Message {
    let parameters = counted(parameters, "argument");
    Message::new(function.map_or_else(
        || format!("this function takes {parameters}, and a builder passes three"),
        |function| format!("`{function}` takes {parameters}, and a builder passes three"),
    ))
    .note("a builder passes its function two values and a function that combines them, as `Result.map2(a, b, |x, y| …)`")
    .help("name a function of three parameters before `.{`, such as `Result.map2`")
}

/// A member with no parameters is called.
#[must_use]
pub fn value_called(name: &str) -> Message {
    Message::new(format!("`{name}` is a value, not a function"))
        .help(format!("remove the parentheses: `{name}`"))
}

/// `name(x)`, where the module defines `name = …` and the call passes `count`
/// arguments.
#[must_use]
pub fn value_called_with(name: &str, count: usize) -> Message {
    let parameters = NAMES
        .get(..count)
        .map_or_else(|| "…".to_owned(), |names| names.join(", "));
    Message::new(format!("`{name}` is a value, not a function")).help(format!(
        "define it with its parameters: `{name}({parameters}) -> …`"
    ))
}

/// A member with parameters is used without a call.
#[must_use]
pub fn function_uncalled(name: &str) -> Message {
    Message::new(format!("`{name}` is a function, not a value"))
        .help(format!("call it: `{name}(…)`"))
}
