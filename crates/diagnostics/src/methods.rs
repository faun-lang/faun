//! Methods, fields and associated members that a type lacks.

use crate::Span;
use crate::calls::parameter_names;
use crate::diagnostic::{Advised, Message, ModuleSite, PassError, Piece, with_article};

pub(crate) const INSPECT_NOTE: &str = "`inspect` writes a value as source does, a `Str` in quotes";

#[must_use]
pub fn unknown(name: &str) -> Message {
    Message::from(format!("unknown method `{name}`"))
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
    Message::from(format!("`{receiver}` has no {} `{name}`", kind.noun()))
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
pub fn call_inspect(error: PassError) -> PassError {
    error
        .note(INSPECT_NOTE)
        .help("call `inspect()`, or splice the value into a string to insert its text: `\"${…}\"`")
}

/// Why a value is a `Nat` where an `Int` has the method.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NatOrigin {
    /// A numeral defaults to it.
    Default,
    Known,
}

#[must_use]
pub fn method_of_int(error: PassError, name: &str, origin: NatOrigin) -> PassError {
    error
        .note(format!("`Int` has a method `{name}`"))
        .help(match origin {
            NatOrigin::Default => {
                "give it the type `Int` in a signature, or convert it: `Int.of_nat(…)`"
            }
            NatOrigin::Known => "convert it to an `Int`: `Int.of_nat(…)`",
        })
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
    error.help(if bounds.is_empty() {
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
    Message::from(format!(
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
    Message::from(format!(
        "the compiler cannot infer which `{name}` this calls"
    ))
    .note(match unknown {
        Unknown::Receiver => "nothing decides the type of the value it is called on".to_owned(),
        Unknown::Part { receiver, member } => format!(
            "`{member}` on {} needs the `{name}` of an unknown type, `_`",
            with_article(receiver)
        ),
    })
    .help("give the value a type in a signature")
}

#[must_use]
pub fn endless_requirement(name: &str) -> Message {
    Message::from(format!(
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
    Message::from(match kind {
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
        TypeMemberKind::Value => format!("write it without a receiver: `{owner}.{name}`"),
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
        Given::Receiver => format!("this is the receiver of `{name}`"),
        Given::Argument(position) => format!("this is argument {position} of `{name}`"),
    })
}

#[must_use]
pub fn returns_other_type(name: &str, found: &str, expected: &str) -> Message {
    Message::from(format!(
        "`{name}` returns `{found}`, but this call needs `{expected}`"
    ))
}

/// The subject of a message about a type variable, which may have no name.
pub(crate) fn type_variable(name: Option<&str>) -> String {
    name.map_or_else(
        || "this type variable".to_owned(),
        |name| format!("type variable `{name}`"),
    )
}

#[must_use]
pub fn variable_lacks(variable: Option<&str>, kind: MemberKind, name: &str) -> Message {
    Message::from(format!(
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

/// `variable.name` is written, and `variable` names no value. A value that it
/// may misspell is `similar`.
#[must_use]
pub fn unknown_variable(variable: &str, similar: Option<&str>) -> Message {
    let error = Message::from(format!("unknown name `{variable}`"));
    match similar {
        Some(similar) => error.did_you_mean(Some(similar)),
        None => {
            error.note("a type variable is in scope only where the signature's `where` bounds it")
        }
    }
}

/// A field that a signature's type variable cannot have.
#[must_use]
pub fn write_record(error: PassError, field: &str) -> PassError {
    error.note("a signature cannot bound a field").help(format!(
        "write a record with the field: `{{{field}: _, *}}`"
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
