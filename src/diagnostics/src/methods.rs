//! Methods, fields and associated members that a type lacks.

use crate::Span;
use crate::calls::parameter_names;
use crate::diagnostic::{
    Advised, HasAdvice, Message, ModuleSite, PassError, Piece, Rewrite, listed, with_article,
};
use crate::modules::DEPENDS_ON_TARGET;

pub(crate) const INSPECT_NOTE: &str = "`inspect` writes a value as source does, a `Str` in quotes";

#[must_use]
pub fn unknown(name: &str) -> Message {
    Message::new(format!("unknown method `{name}`"))
}

/// How the code asks for a member.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemberKind {
    /// `v.name`
    Field,
    /// `v.name()`
    Method,
    /// `T.name`
    Member,
}

impl MemberKind {
    const fn noun(self) -> &'static str {
        match self {
            Self::Field => "field",
            Self::Method => "method",
            Self::Member => "member",
        }
    }
}

#[must_use]
pub fn lacks(receiver: &str, kind: MemberKind, name: &str) -> Message {
    Message::new(format!("`{receiver}` has no {} `{name}`", kind.noun()))
}

/// The members of the type `owner` that a value of it has.
#[derive(Clone, Copy, Debug)]
pub struct Members<'a> {
    pub owner: &'a str,
    pub methods: &'a [&'a str],
    pub fields: &'a [&'a str],
}

/// Name every member that the reader could have meant, unless there are many.
#[must_use]
pub fn name_members(error: PassError, members: Members<'_>) -> PassError {
    const FEW: usize = 12;
    let Members {
        owner,
        methods,
        fields,
    } = members;
    if methods.len() + fields.len() > FEW {
        return error;
    }
    let named = |noun: &str, names: &[&str]| match names {
        [one] => format!("the {noun} `{one}`"),
        several => format!("the {noun}s {}", listed(several, "and")),
    };
    match (methods, fields) {
        ([], []) => error,
        ([], fields) => error.note(format!("`{owner}` has {}", named("field", fields))),
        (methods, []) => error.note(format!("`{owner}` has {}", named("method", methods))),
        (methods, fields) => error.note(format!(
            "`{owner}` has {}, and {}",
            named("method", methods),
            named("field", fields)
        )),
    }
}

/// Other targets' hosts may have the member.
#[must_use]
pub fn lacks_on_target(error: PassError) -> PassError {
    error.note(DEPENDS_ON_TARGET)
}

/// Several fields of the marked value have the method.
#[must_use]
pub fn fields_with_method(error: PassError, fields: &[&str], name: &str) -> PassError {
    error.note(format!(
        "the fields {} have a method `{name}`",
        listed(fields, "and")
    ))
}

/// The method's name mentions the `field`, which has `methods` of its own.
#[must_use]
pub fn mentioned_field(error: PassError, field: &str, methods: &[&str]) -> PassError {
    error.note(match methods {
        [one] => format!("field `{field}` has the method `{one}`"),
        several => format!("field `{field}` has the methods {}", listed(several, "and")),
    })
}

/// The method is one of the `field` of the receiver.
#[must_use]
pub fn method_of_field(receiver: Span, field: &str, call: Span) -> Rewrite {
    Rewrite {
        help: format!("call the method of its field `{field}`"),
        code: vec![
            Piece::Receiver(receiver),
            Piece::Text(format!(".{field}.")),
            Piece::Source(call),
        ],
    }
}

/// `path` names the file, and `open` begins the call that opens it on the
/// receiver.
#[must_use]
pub fn open_first(receiver: Span, open: &str, path: Span) -> Rewrite {
    Rewrite {
        help: "open the file first, which returns a `Result`".to_owned(),
        code: vec![
            Piece::Receiver(receiver),
            Piece::text(open),
            Piece::Source(path),
            Piece::text(")"),
        ],
    }
}

/// A tuple of `parts` parts has no field.
#[must_use]
pub fn destructure(tuple: Span, parts: usize) -> Rewrite {
    Rewrite {
        help: "destructure the tuple".to_owned(),
        code: vec![
            Piece::Text(format!("({}) = ", parameter_names("x", parts))),
            Piece::Source(tuple),
        ],
    }
}

/// The marked value has the type `ty`.
#[must_use]
pub fn this_is(error: Message, ty: &str) -> Message {
    error.label(format!("this is {}", with_article(ty)))
}

/// The marked definition calls the member `name` at the site, on a value of a
/// type that has none.
#[must_use]
pub fn needed_here(
    error: PassError,
    ModuleSite { module, span }: ModuleSite,
    definition: &str,
    name: &str,
) -> PassError {
    error.also(module, span, format!("`{definition}` needs `{name}` here"))
}

/// `definition` calls the member `name` of what it is given.
#[must_use]
pub fn because_of_definition(error: PassError, definition: &str, name: &str) -> PassError {
    error.note(format!("`{definition}` needs `{name}`"))
}

#[must_use]
pub fn because_of_operator(error: PassError, name: &str) -> PassError {
    error.note(format!("this operator calls `{name}`"))
}

/// An operator on bits is written for an `Int` or a fraction.
#[must_use]
pub fn no_bits(error: PassError) -> PassError {
    error.help("work on the bits of a `Nat`, or of a word such as `U32`")
}

/// The member is a method that takes only its receiver.
#[must_use]
pub fn call_getter(error: PassError) -> PassError {
    error.complete("call the method", "()")
}

#[must_use]
pub fn call_method(error: PassError, name: &str) -> PassError {
    only_called(error, name).complete("call it", "(…)")
}

/// A method is read where a function of `parameters` is needed.
#[must_use]
pub fn call_method_in_lambda(
    error: PassError,
    name: &str,
    read: Span,
    parameters: usize,
) -> PassError {
    let parameters = parameter_names("x", parameters);
    let code = vec![
        Piece::Text(format!("|{parameters}| ")),
        Piece::Source(read),
        Piece::Text(format!("({parameters})")),
    ];
    only_called(error, name).rewrite("pass a lambda that calls it", code)
}

fn only_called(error: PassError, name: &str) -> PassError {
    error.note(format!("`{name}` is a method, which can only be called"))
}

/// The member has a name that other languages give to `inspect`.
#[must_use]
pub fn call_inspect(error: PassError, value: Option<Span>) -> PassError {
    let error = error.note(INSPECT_NOTE);
    let Some(value) = value else {
        return error.help("call `inspect()`");
    };
    error.rewrite(
        "call `inspect()`, or insert the value into a string",
        vec![
            Piece::text("\"${"),
            Piece::Interpolation(value),
            Piece::text("}\""),
        ],
    )
}

/// Why a value is a `Nat` where an `Int` has the method.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NatOrigin {
    /// A numeral defaults to it.
    Default,
    Known,
}

/// `value` is the receiver, if the code writes one.
#[must_use]
pub fn method_of_int(
    error: PassError,
    name: &str,
    origin: NatOrigin,
    value: Option<Span>,
) -> PassError {
    let error = error.note(format!("`Int` has a method `{name}`"));
    let help = match origin {
        NatOrigin::Default => "give the number the type `Int` in a signature, or convert it",
        NatOrigin::Known => "convert the number to an `Int`",
    };
    let value = value.map_or_else(|| Piece::text("…"), Piece::Source);
    let code = vec![Piece::text("Int.of_nat("), value, Piece::text(")")];
    error.rewrite(help, code)
}

/// A member that the compiler derives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Derived {
    Equals,
    Compare,
    Inspect,
    HashInto,
}

/// The type `owner` takes `variables`.
#[must_use]
pub fn derive_member(
    error: PassError,
    derived: Derived,
    owner: &str,
    variables: &[&str],
) -> PassError {
    let ty = if variables.is_empty() {
        owner.to_owned()
    } else {
        format!("{owner}({})", variables.join(", "))
    };
    let member = match derived {
        Derived::Equals => format!("equals : ({ty}, {ty}) -> Bool"),
        Derived::Compare => format!("compare : ({ty}, {ty}) -> Order"),
        Derived::Inspect => format!("inspect : {ty} -> Str"),
        Derived::HashInto => format!("hash_into : ({ty}, h) -> h"),
    };
    let bounds = variables.iter().map(|variable| match derived {
        Derived::Equals => format!("Equatable({variable})"),
        Derived::Compare => format!("Ordered({variable})"),
        Derived::Inspect => format!("Printable({variable})"),
        Derived::HashInto => format!("{variable}.hash_into : ({variable}, h) -> h"),
    });
    let hasher = (derived == Derived::HashInto).then(|| "Hasher(h)".to_owned());
    let bounds: Vec<String> = hasher.into_iter().chain(bounds).collect();
    error.with_one_fix().help(if bounds.is_empty() {
        format!("derive it in the block of `{owner}`: `{member}`")
    } else {
        let bounds = bounds.join(" & ");
        format!("derive it in the block of `{owner}`: `{member} where {bounds}`")
    })
}

/// A type that needs a `compare` of its own.
#[derive(Clone, Copy, Debug)]
pub struct Uncompared<'a> {
    pub owner: &'a str,
    pub record: Option<ComparedRecord<'a>>,
}

/// The record that the type contains, and its fields.
#[derive(Clone, Copy, Debug)]
pub struct ComparedRecord<'a> {
    pub constructor: &'a str,
    pub fields: &'a [&'a str],
}

impl Uncompared<'_> {
    fn write_compare(self) -> String {
        let owner = self.owner;
        let Some(ComparedRecord {
            constructor,
            fields,
        }) = self.record
        else {
            return format!("write a `compare` clause in the block of `{owner}`");
        };
        // `compare` decides `equals` too, so it reads every field.
        let read = |record: &str| {
            let read: Vec<_> = fields
                .iter()
                .map(|field| format!("{record}.{field}"))
                .collect();
            read.join(", ")
        };
        let (left, right) = match fields {
            [_] => (read("a"), read("b")),
            _ => (format!("({})", read("a")), format!("({})", read("b"))),
        };
        format!(
            "write a `compare` clause in the block of `{owner}`: `compare({constructor}(a), {constructor}(b)) -> {left}.compare({right})`"
        )
    }
}

#[must_use]
pub fn wrapped_record_has_no_order(error: PassError, uncompared: Uncompared<'_>) -> PassError {
    error
        .note(format!(
            "`{}` contains a record, which has no order",
            uncompared.owner
        ))
        .help(uncompared.write_compare())
}

/// `record` is a record that the type contains.
#[must_use]
pub fn compare_not_derivable(uncompared: Uncompared<'_>, record: &str) -> Message {
    let owner = uncompared.owner;
    Message::new(format!(
        "the compiler cannot derive `compare` for `{owner}`"
    ))
    .note(format!(
        "`{owner}` contains `{record}`, and a record has no order"
    ))
    .help(uncompared.write_compare())
}

/// How to order records. A key is read from the record `r`.
#[derive(Clone, Copy, Debug)]
pub enum RecordOrder<'a> {
    SortByKey(&'a str),
    CompareKeys(&'a str),
    Wrapper,
}

#[must_use]
pub fn record_has_no_order(error: PassError, order: RecordOrder<'_>) -> PassError {
    error.note("a record has no order").help(match order {
        RecordOrder::SortByKey(key) => format!("sort by a key: `sort_on(|r| {key})`"),
        RecordOrder::CompareKeys(key) => {
            format!("compare a key of each record, such as `{key}`")
        }
        RecordOrder::Wrapper => "wrap the record in a type with a `compare` clause".to_owned(),
    })
}

/// What leaves the type of a call's receiver unknown.
#[derive(Clone, Copy, Debug)]
pub enum Unknown<'a> {
    Receiver,
    /// The call is one that `member` makes on a part of `receiver`.
    Part {
        receiver: &'a str,
        member: &'a str,
    },
}

#[must_use]
pub fn undecided(name: &str, unknown: Unknown<'_>) -> Message {
    let error = Message::new(match unknown {
        Unknown::Receiver => format!("`{name}` is called on a value of unknown type"),
        Unknown::Part { receiver, member } => format!(
            "`{member}` on {} needs the `{name}` of an unknown type",
            with_article(receiver)
        ),
    });
    error.help("give the value a type in a signature")
}

/// The marked value is a parameter without a type. `signature` is one that
/// gives it the type which has the method, if only one does.
#[must_use]
pub fn untyped_parameter(error: PassError, signature: Option<&str>) -> PassError {
    let help = "give the parameter its type in a signature";
    error.help(signature.map_or_else(
        || help.to_owned(),
        |signature| format!("{help}: `{signature}`"),
    ))
}

#[must_use]
pub fn endless_requirement(name: &str) -> Message {
    Message::new(format!(
        "this call needs `{name}` at larger and larger types"
    ))
    .note(format!("each `{name}` needs another, through its `where`"))
    .help("write the bound with types no larger than the method's own")
}

/// A member of a type that no value of the type can call.
#[derive(Clone, Copy, Debug)]
pub struct TypeMember<'a> {
    pub owner: &'a str,
    pub name: &'a str,
    pub kind: TypeMemberKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeMemberKind {
    Value,
    Function,
}

/// The member is called as a method.
#[must_use]
pub fn no_method(TypeMember { owner, name, kind }: TypeMember<'_>) -> Message {
    Message::new(match kind {
        TypeMemberKind::Value => format!("`{owner}.{name}` is a value, not a method"),
        TypeMemberKind::Function => format!("`{owner}.{name}` is a function, not a method"),
    })
}

#[must_use]
pub fn name_through_type(
    error: PassError,
    TypeMember { owner, name, kind }: TypeMember<'_>,
) -> PassError {
    error.help(match kind {
        TypeMemberKind::Value => format!("read it from the type: `{owner}.{name}`"),
        TypeMemberKind::Function => format!("call it on the type: `{owner}.{name}(…)`"),
    })
}

#[must_use]
pub fn needs_method(error: PassError, definition: &str, name: &str) -> PassError {
    error.note(format!("`{definition}` needs `{name}` to be a method"))
}

#[must_use]
pub fn used_as_method(
    error: PassError,
    ModuleSite { module, span }: ModuleSite,
    TypeMember { owner, name, kind }: TypeMember<'_>,
) -> PassError {
    let owner = with_article(owner);
    let label = match kind {
        TypeMemberKind::Value => format!("this reads `{name}` from {owner}"),
        TypeMemberKind::Function => format!("this calls `{name}` on {owner}"),
    };
    error.also(module, span, label)
}

/// What a bound's member is given, where no argument is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Given {
    Receiver,
    /// The position counts from one.
    Argument(usize),
}

#[must_use]
pub fn because_of_given(error: PassError, given: Given, name: &str) -> PassError {
    error.note(match given {
        Given::Receiver => format!("`{name}` is called on this value"),
        Given::Argument(position) => format!("this is argument {position} of `{name}`"),
    })
}

#[must_use]
pub fn returns_other_type(name: &str, found: &str, expected: &str) -> Message {
    Message::new(format!("`{name}` returns `{found}`, not `{expected}`"))
}

/// The subject of a message about a type variable, which may have no name.
fn type_variable(name: Option<&str>) -> String {
    name.map_or_else(|| "this type".to_owned(), |name| format!("type `{name}`"))
}

#[must_use]
pub fn variable_lacks(variable: Option<&str>, kind: MemberKind, name: &str) -> Message {
    Message::new(format!(
        "{} has no {} `{name}`",
        type_variable(variable),
        kind.noun()
    ))
}

/// `variable.name` is written, and no bound names it.
#[must_use]
pub fn unbounded_member(variable: &str, name: &str) -> Message {
    let error = variable_lacks(Some(variable), MemberKind::Member, name);
    add_bound(error, &format!("{variable}.{name} : …"))
}

/// `variable.name(x)` is written, for a method that a value of the type has.
#[must_use]
pub fn method_of_variable_called(variable: &str, name: &str) -> Message {
    Message::new(format!(
        "`{variable}.{name}` is a method of a value, not of the type"
    ))
}

/// `x.name(y)` for `a.name(x, y)`, whose code after the first argument is
/// `rest`.
#[must_use]
pub fn call_on_first(first: Span, name: &str, rest: Option<Span>) -> Rewrite {
    let call = format!(".{name}(");
    let mut code = vec![Piece::Receiver(first), Piece::Text(call)];
    code.push(rest.map_or_else(|| Piece::text(")"), Piece::Source));
    Rewrite {
        help: "call it on the value".to_owned(),
        code,
    }
}

/// `name(x, y)` for `x.name(y)`, whose code after the name is `rest`.
#[must_use]
pub fn call_as_function(name: Span, first: Span, rest: Option<Span>) -> Rewrite {
    let mut code = vec![Piece::Source(name), Piece::text("("), Piece::Source(first)];
    match rest {
        Some(rest) => code.extend([Piece::text(", "), Piece::Source(rest)]),
        None => code.push(Piece::text(")")),
    }
    Rewrite {
        help: "call it as a function".to_owned(),
        code,
    }
}

/// A call of a method that other languages have, whose name is in Faun's
/// case.
#[derive(Clone, Copy, Debug)]
pub struct ForeignCall<'a> {
    pub name: &'a str,
    pub receiver: Span,
    pub arguments: &'a [Span],
}

impl ForeignCall<'_> {
    #[must_use]
    pub fn on_list(self) -> Option<Rewrite> {
        let (help, after) = match (self.name, self.arguments) {
            (
                "iter" | "into_iter" | "iterator" | "stream" | "lazy" | "collect" | "to_list"
                | "to_vec" | "to_array",
                [],
            ) => ("remove the call, as a list has the methods itself", ""),
            ("tail" | "rest", []) => ("drop its first element", ".drop(1)"),
            _ => return None,
        };
        Some(Rewrite {
            help: help.to_owned(),
            code: vec![Piece::Receiver(self.receiver), Piece::text(after)],
        })
    }

    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each method that another language has"
    )]
    pub fn on_text(self) -> Option<Rewrite> {
        let receiver = Piece::Receiver(self.receiver);
        let (help, code) = match (self.name, self.arguments) {
            ("join", &[list]) => (
                "call it on the list",
                vec![
                    Piece::Receiver(list),
                    Piece::text(".join("),
                    Piece::Source(self.receiver),
                    Piece::text(")"),
                ],
            ),
            ("replace" | "replace_all", &[old, new]) => (
                "split it, and join the parts",
                vec![
                    receiver,
                    Piece::text(".split("),
                    Piece::Source(old),
                    Piece::text(").join("),
                    Piece::Source(new),
                    Piece::text(")"),
                ],
            ),
            ("contains" | "includes", &[part]) => (
                "test whether it can be split there",
                vec![
                    receiver,
                    Piece::text(".split_once("),
                    Piece::Source(part),
                    Piece::text(").is_ok()"),
                ],
            ),
            (
                "chars" | "get" | "at" | "char_at" | "slice" | "substring" | "substr" | "reverse"
                | "first" | "last" | "index_of" | "map" | "fold" | "keep" | "drop",
                _,
            ) => (
                "work on its UTF-8 bytes, a `List(U8)`",
                vec![receiver, Piece::text(".to_utf8()")],
            ),
            _ => return None,
        };
        Some(Rewrite {
            help: help.to_owned(),
            code,
        })
    }
}

/// `variable.name` is a value that is passed, for a method that takes `count`
/// values with its own.
#[must_use]
pub fn method_of_variable_passed(variable: &str, name: &str, count: usize) -> Message {
    let error = method_of_variable_called(variable, name);
    match count {
        0 | 1 => error.help(format!("pass a lambda that calls it: `|x| x.{name}()`")),
        2 => error.help(format!("pass a lambda that calls it: `|x, y| x.{name}(y)`")),
        _ => error.help(format!("pass a lambda that calls it: `|x, …| x.{name}(…)`")),
    }
}

/// `variable.name` is written, and `variable` names no value. A value that it
/// may misspell is `similar`.
#[must_use]
pub fn unknown_variable(variable: &str, similar: Option<&str>) -> Message {
    let error = Message::new(format!("unknown name `{variable}`"));
    match similar {
        Some(similar) => error.did_you_mean(Some(similar)),
        None => {
            error.note("a type variable is in scope only where the signature's `where` bounds it")
        }
    }
}

/// The note on what a type variable of a signature stands for.
pub(crate) fn any_type<E: Advised>(error: E, variable: Option<&str>) -> E {
    match variable {
        Some(variable) => error.note(format!("`{variable}` can be any type")),
        None => error,
    }
}

/// A field that a signature's type variable cannot have.
#[must_use]
pub fn write_record(error: PassError, variable: Option<&str>, field: &str) -> PassError {
    any_type(error, variable).help(format!(
        "write the type of a record with the field: `{{{field}: _, *}}`"
    ))
}

/// A bound that a signature lacks.
#[derive(Clone, Copy, Debug)]
pub enum MissingBound<'a> {
    /// `a.compare : (a, a) -> Order`
    Written(&'a str),
    /// `Ordered(a)`
    Alias { alias: &'a str, variable: &'a str },
    /// The type of this member is not known.
    Member(&'a str),
}

/// Arithmetic between numbers has a type variable's type only by its `bound`.
#[must_use]
pub fn numbers_need_bound(error: PassError, bound: &str) -> PassError {
    error.note(format!(
        "this needs a bound in the signature's `where`: `{bound}`"
    ))
}

#[must_use]
pub fn needs_bound(error: PassError, bound: MissingBound<'_>) -> PassError {
    match bound {
        MissingBound::Written(bound) => add_bound(error, bound),
        MissingBound::Alias { alias, variable } => {
            add_bound(error, &format!("{alias}({variable})"))
        }
        MissingBound::Member(name) => error.help(format!(
            "add a bound for `{name}` to the signature's `where`"
        )),
    }
}

pub(crate) fn add_bound<E: Advised>(error: E, bound: &str) -> E {
    error.help(format!("add a bound to the signature's `where`: `{bound}`"))
}
