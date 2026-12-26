//! The generated program as a tree. Every expression has a type, so the
//! generator and the shrinker can replace one by another of the same type.

use std::fmt::Write as _;

/// The error type of every generated `Result`. Each program declares it.
pub(crate) const FAULT: &str = "Fault";

/// The tags of that row, with their values' types.
pub(crate) const FAULT_TAGS: [(&str, &[Ty]); 2] = [("Bad", &[]), ("Worse", &[Ty::Nat])];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Word {
    U8,
    U16,
    U32,
    U64,
}

impl Word {
    pub(crate) const ALL: [Self; 4] = [Self::U8, Self::U16, Self::U32, Self::U64];

    pub(crate) const fn bits(self) -> u32 {
        match self {
            Self::U8 => 8,
            Self::U16 => 16,
            Self::U32 => 32,
            Self::U64 => 64,
        }
    }

    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::U8 => "U8",
            Self::U16 => "U16",
            Self::U32 => "U32",
            Self::U64 => "U64",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Ty {
    Nat,
    Int,
    Word(Word),
    Bool,
    Str,
    List(Box<Self>),
    Tuple(Vec<Self>),
    /// A closed record. [`field_name`] gives the names of its fields.
    Record(Vec<Self>),
    /// A `Result` with this type for `Ok` and the program's `Fault` for
    /// `Error`.
    Result(Box<Self>),
    Fault,
    /// The declared type at this index in [`Program::types`].
    Named(usize),
    Float(Float),
    /// The type a generic helper's callers choose, written `a`.
    Open,
    /// A map from the first type to the second.
    Map(Container, Box<Self>, Box<Self>),
    Set(Container, Box<Self>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Float {
    F32,
    F64,
}

/// The order a map or a set keeps its keys in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Container {
    /// `Map` and `Set`: the order they were inserted in.
    Inserted,
    /// `SortedMap` and `SortedSet`.
    Sorted,
}

impl Container {
    const fn prefix(self) -> &'static str {
        match self {
            Self::Inserted => "",
            Self::Sorted => "Sorted",
        }
    }
}

impl Ty {
    pub(crate) fn list(element: Self) -> Self {
        Self::List(Box::new(element))
    }

    pub(crate) fn result(value: Self) -> Self {
        Self::Result(Box::new(value))
    }

    pub(crate) fn map(container: Container, key: Self, value: Self) -> Self {
        Self::Map(container, Box::new(key), Box::new(value))
    }

    pub(crate) fn set(container: Container, key: Self) -> Self {
        Self::Set(container, Box::new(key))
    }

    /// Whether the type can be a key of `container`.
    pub(crate) fn is_key(&self, container: Container, types: &[Declared]) -> bool {
        self.is_key_within(container, types, types.len())
    }

    /// Whether it can where the declared type `itself` can.
    fn is_key_within(&self, container: Container, types: &[Declared], itself: usize) -> bool {
        let is_key = |part: &Self| part.is_key_within(container, types, itself);
        let is_hashed = container == Container::Inserted;
        // An error's row, or what an empty list holds, may be written nowhere
        // else, and a key's type must be known.
        let is_declared = itself < types.len();
        match self {
            Self::Nat | Self::Int | Self::Word(_) | Self::Float(_) | Self::Bool | Self::Str => true,
            Self::Tuple(parts) => parts.iter().all(is_key),
            Self::Fault => is_hashed && is_declared,
            Self::Result(part) => is_hashed && is_declared && is_key(part),
            Self::List(part) => is_hashed && is_key(part),
            Self::Record(fields) => {
                let is_known = |field: &Self| is_declared || !matches!(field, Self::List(_));
                is_hashed && fields.iter().all(|field| is_known(field) && is_key(field))
            }
            Self::Named(declared) if *declared == itself => true,
            Self::Named(declared) => types
                .get(*declared)
                .is_some_and(|found| found.is_key(container, types, *declared)),
            Self::Map(..) | Self::Set(..) | Self::Open => false,
        }
    }

    /// Returns whether the type contains no list, string or declared type. A
    /// loop can make values of those types larger and larger.
    pub(crate) fn is_flat(&self) -> bool {
        match self {
            Self::Nat | Self::Int | Self::Word(_) | Self::Float(_) | Self::Bool | Self::Fault => {
                true
            }
            Self::List(_)
            | Self::Named(_)
            | Self::Str
            | Self::Map(..)
            | Self::Set(..)
            | Self::Open => false,
            Self::Tuple(parts) | Self::Record(parts) => parts.iter().all(Self::is_flat),
            Self::Result(value) => value.is_flat(),
        }
    }

    /// The list a map's or a set's `to_list` returns.
    pub(crate) fn entries(&self) -> Self {
        match self {
            Self::Map(_, key, value) => {
                Self::list(Self::Tuple(vec![(**key).clone(), (**value).clone()]))
            }
            Self::Set(_, key) => Self::list((**key).clone()),
            _ => unreachable!("only a map or a set has entries"),
        }
    }

    /// Whether the open type is part of this one.
    pub(crate) fn is_open(&self) -> bool {
        self.closed(&Self::Nat) != *self
    }

    /// This with `chosen` for the open type.
    pub(crate) fn closed(&self, chosen: &Self) -> Self {
        let all = |parts: &[Self]| parts.iter().map(|part| part.closed(chosen)).collect();
        match self {
            Self::Open => chosen.clone(),
            Self::List(part) => Self::list(part.closed(chosen)),
            Self::Result(part) => Self::result(part.closed(chosen)),
            Self::Tuple(parts) => Self::Tuple(all(parts)),
            Self::Record(parts) => Self::Record(all(parts)),
            Self::Map(container, key, value) => {
                Self::map(*container, key.closed(chosen), value.closed(chosen))
            }
            Self::Set(container, key) => Self::set(*container, key.closed(chosen)),
            _ => self.clone(),
        }
    }

    /// What the open type must be for this to be `wanted`, where it can be.
    pub(crate) fn chosen_for(&self, wanted: &Self) -> Option<Self> {
        let chosen = match (self, wanted) {
            (Self::Open, _) => wanted.clone(),
            (Self::List(part), Self::List(wanted)) | (Self::Result(part), Self::Result(wanted)) => {
                part.chosen_for(wanted)?
            }
            (Self::Map(_, _, value), Self::Map(_, _, wanted)) => value.chosen_for(wanted)?,
            (Self::Tuple(parts), Self::Tuple(wanted))
            | (Self::Record(parts), Self::Record(wanted)) => {
                let mut pairs = parts.iter().zip(wanted);
                pairs.find_map(|(part, wanted)| part.chosen_for(wanted))?
            }
            _ => return None,
        };
        (self.closed(&chosen) == *wanted).then_some(chosen)
    }

    pub(crate) const fn is_number(&self) -> bool {
        matches!(self, Self::Nat | Self::Word(_))
    }

    pub(crate) fn render(&self) -> String {
        match self {
            Self::Nat => "Nat".to_owned(),
            Self::Int => "Int".to_owned(),
            Self::Word(word) => word.name().to_owned(),
            Self::Bool => "Bool".to_owned(),
            Self::Str => "Str".to_owned(),
            Self::List(element) => format!("List({})", element.render()),
            Self::Tuple(parts) => format!("({})", joined(parts.iter().map(Self::render))),
            Self::Record(fields) => format!("{{{}}}", labelled(fields.iter().map(Self::render))),
            Self::Result(value) => format!("Result({}, {FAULT})", value.render()),
            Self::Fault => FAULT.to_owned(),
            Self::Named(index) => type_name(*index),
            Self::Open => "a".to_owned(),
            Self::Float(Float::F32) => "F32".to_owned(),
            Self::Float(Float::F64) => "F64".to_owned(),
            Self::Map(container, key, value) => {
                let prefix = container.prefix();
                format!("{prefix}Map({}, {})", key.render(), value.render())
            }
            Self::Set(container, key) => format!("{}Set({})", container.prefix(), key.render()),
        }
    }
}

pub(crate) fn type_name(index: usize) -> String {
    format!("T{index}")
}

/// The name of a variant's constructor, such as `B0`. The letter is for the
/// variant, and the number is the type's index.
pub(crate) fn constructor_name(declared: usize, variant: usize) -> String {
    let letter = char::from(b'A' + u8::try_from(variant).expect("a few variants"));
    format!("{letter}{declared}")
}

fn joined(parts: impl Iterator<Item = String>) -> String {
    parts.collect::<Vec<_>>().join(", ")
}

/// The name of a record's field at position `at`. The names sort in the order
/// of their positions, so a record prints its fields in the order they were
/// generated.
pub(crate) fn field_name(at: usize) -> char {
    char::from(b'a' + u8::try_from(at).expect("a few fields"))
}

/// Writes the fields of a record, each after its name.
fn labelled(fields: impl Iterator<Item = String>) -> String {
    joined(
        fields
            .enumerate()
            .map(|(at, field)| format!("{}: {field}", field_name(at))),
    )
}

/// A declared type, as the field types of each variant. The first variant never
/// contains the type itself, so every type has a value that can be written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Declared {
    pub(crate) variants: Vec<Vec<Ty>>,
}

impl Declared {
    /// Whether this, the type `itself`, can be a key of `container`.
    fn is_key(&self, container: Container, types: &[Self], itself: usize) -> bool {
        let mut fields = self.variants.iter().flatten();
        fields.all(|field| field.is_key_within(container, types, itself))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Expr {
    pub(crate) ty: Ty,
    pub(crate) kind: Kind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Number(u128),
    Truth(bool),
    Text(&'static str),
    /// A string with values in it: one text more than there are values, which
    /// are of any type.
    Template(Vec<&'static str>, Vec<Expr>),
    Var(String),
    /// A library function or an operator, as source text. `{0}` and `{1}` are
    /// its operands, and `{T}` is the type of the expression.
    Apply(&'static str, Vec<Expr>),
    /// A call of one of the program's helpers.
    Call(String, Vec<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<Arm>),
    /// Whether the value matches, which binds the pattern's names where it is
    /// known to.
    Is(Box<Expr>, Pattern),
    Block(Vec<Line>, Box<Expr>),
    Tuple(Vec<Expr>),
    Record(Vec<Expr>),
    List(Vec<Expr>),
    Construct(String, Vec<Expr>),
    /// Used only as an operand of an `Apply`. The type of the expression is the
    /// type of the lambda's body.
    Lambda(Vec<Pattern>, Box<Expr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Arm {
    pub(crate) pattern: Pattern,
    pub(crate) guard: Option<Expr>,
    pub(crate) body: Expr,
}

/// A line of a block before its last.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Line {
    Bind(Binding),
    Leave(Leave),
}

/// Returns `value` from the clause or the lambda where `test` is `on`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Leave {
    pub(crate) test: Expr,
    pub(crate) on: bool,
    pub(crate) value: Expr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Binding {
    pub(crate) pattern: Pattern,
    pub(crate) value: Expr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Pattern {
    Wildcard,
    Bind(String),
    Number(u128),
    /// An `Int` this far below zero, which is not zero itself.
    Negative(u128),
    /// Integers from the first to the second, both included.
    Range(Box<Self>, Box<Self>),
    Truth(bool),
    Text(&'static str),
    /// A printable ASCII character, which is a `U8`.
    Character(char),
    /// A value equal to that of a variable in scope.
    Equal(String),
    Tuple(Vec<Self>),
    Record(Vec<Self>),
    Construct(String, Vec<Self>),
    List(ListPattern),
    /// Any of these, which bind the same names.
    Either(Vec<Self>),
    /// What the pattern matches, bound whole to the name too.
    Whole(String, Box<Self>),
}

/// A list's first elements and its last ones, with what `rest` matches
/// between them: a list of exactly those elements where there is none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ListPattern {
    pub(crate) front: Vec<Pattern>,
    pub(crate) rest: Option<Box<Pattern>>,
    pub(crate) back: Vec<Pattern>,
}

impl Pattern {
    pub(crate) const EMPTY: Self = Self::List(ListPattern {
        front: Vec::new(),
        rest: None,
        back: Vec::new(),
    });

    /// A list's first element and the rest.
    pub(crate) fn front(first: Self, rest: Self) -> Self {
        Self::List(ListPattern {
            front: vec![first],
            rest: Some(Box::new(rest)),
            back: Vec::new(),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Helper {
    pub(crate) name: String,
    pub(crate) parameters: Vec<Ty>,
    pub(crate) result: Ty,
    pub(crate) clauses: Vec<Clause>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Clause {
    pub(crate) patterns: Vec<Pattern>,
    /// Where it is false, the next clause is tried.
    pub(crate) guard: Option<Expr>,
    pub(crate) body: Expr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Statement {
    Bind(Binding),
    Print(Expr),
    /// Ends the program with a status computed from a `Nat`.
    Exit(Expr),
}

/// The variable that contains the program's size, which is its one argument.
pub(crate) const SIZE: &str = "n";

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Program {
    pub(crate) types: Vec<Declared>,
    pub(crate) helpers: Vec<Helper>,
    pub(crate) main: Vec<Statement>,
}

impl Expr {
    pub(crate) const fn new(ty: Ty, kind: Kind) -> Self {
        Self { ty, kind }
    }

    pub(crate) fn var(name: &str, ty: Ty) -> Self {
        Self::new(ty, Kind::Var(name.to_owned()))
    }

    pub(crate) const fn number(ty: Ty, value: u128) -> Self {
        Self::new(ty, Kind::Number(value))
    }

    pub(crate) const fn apply(ty: Ty, template: &'static str, operands: Vec<Self>) -> Self {
        Self::new(ty, Kind::Apply(template, operands))
    }
}

/// A map or a set of a list's entries, by what it is.
pub(crate) const fn of_list(ty: &Ty) -> &'static str {
    match ty {
        Ty::Map(Container::Inserted, ..) => "Map.of_list({0})",
        Ty::Map(Container::Sorted, ..) => "SortedMap.of_list({0})",
        Ty::Set(Container::Inserted, _) => "Set.of_list({0})",
        _ => "SortedSet.of_list({0})",
    }
}

/// A generic helper's first parameter: the one value of its open type that
/// is always in scope.
pub(crate) const WITNESS: &str = "whole";

/// The source of an empty list, where `{0}` is an element that shows the type.
/// A bare `[]` has no type unless the code around it gives one.
pub(crate) const EMPTY: &str = "List.repeat({0}, 0)";

impl Expr {
    /// The simplest value of a type.
    pub(crate) fn least(ty: &Ty, types: &[Declared]) -> Self {
        let construct = |name: &str, fields| Kind::Construct(name.to_owned(), fields);
        let kind = match ty {
            Ty::Nat | Ty::Int | Ty::Word(_) => Kind::Number(0),
            Ty::Bool => Kind::Truth(false),
            Ty::Float(_) => Kind::Apply("{T}.zero", Vec::new()),
            Ty::Open => Kind::Var(WITNESS.to_owned()),
            Ty::Str => Kind::Text(""),
            Ty::List(element) => Kind::Apply(EMPTY, vec![Self::least(element, types)]),
            Ty::Tuple(parts) => {
                Kind::Tuple(parts.iter().map(|part| Self::least(part, types)).collect())
            }
            Ty::Record(fields) => Kind::Record(
                fields
                    .iter()
                    .map(|field| Self::least(field, types))
                    .collect(),
            ),
            Ty::Result(value) => construct("Ok", vec![Self::least(value, types)]),
            Ty::Map(..) | Ty::Set(..) => {
                Kind::Apply(of_list(ty), vec![Self::least(&ty.entries(), types)])
            }
            Ty::Fault => construct("Bad", Vec::new()),
            Ty::Named(declared) => {
                // The shrinker may have removed the type. It then has no fields
                // to write.
                let fields = types.get(*declared).map_or(&[][..], |ty| &ty.variants[0]);
                let fields = fields.iter().map(|field| Self::least(field, types));
                construct(&constructor_name(*declared, 0), fields.collect())
            }
        };
        Self::new(ty.clone(), kind)
    }

    /// Adds what the expression needs to have a type without the code around
    /// it. A bare `Error(Bad)` doesn't say what `Ok` contains, so it becomes
    /// `if False then Ok(0) else Error(Bad)` for a `Result` of a `Nat`.
    pub(crate) fn typed(self, types: &[Declared]) -> Self {
        let all_typed = |parts: Vec<Self>| parts.into_iter().map(|part| part.typed(types));
        let kind = match self.kind {
            Kind::Construct(name, fields) if name == "Error" => {
                let ok = Self::least(&self.ty, types);
                let error = Self::new(self.ty.clone(), Kind::Construct(name, fields));
                let never = Self::new(Ty::Bool, Kind::Truth(false));
                Kind::If(Box::new(never), Box::new(ok), Box::new(error))
            }
            Kind::Construct(name, fields) => Kind::Construct(name, all_typed(fields).collect()),
            Kind::Apply(template, operands) => {
                let reads_field = matches!(template, "{0}.a" | "{0}.b");
                let operands = operands.into_iter().map(|operand| {
                    if operand.ty == self.ty || reads_field {
                        operand.typed(types)
                    } else {
                        operand
                    }
                });
                Kind::Apply(template, operands.collect())
            }
            Kind::Tuple(parts) => Kind::Tuple(all_typed(parts).collect()),
            Kind::Record(fields) => Kind::Record(all_typed(fields).collect()),
            Kind::List(mut elements) => {
                if let Some(first) = elements.first_mut() {
                    *first = first.clone().typed(types);
                }
                Kind::List(elements)
            }
            Kind::If(test, yes, no) => Kind::If(test, Box::new(yes.typed(types)), no),
            Kind::Match(value, mut arms) => {
                if let Some(arm) = arms.first_mut() {
                    arm.body = arm.body.clone().typed(types);
                }
                Kind::Match(value, arms)
            }
            Kind::Block(lines, result) => Kind::Block(lines, Box::new(result.typed(types))),
            kind => kind,
        };
        Self::new(self.ty, kind)
    }

    /// Writes an empty list as `[]`, for a place where a signature gives its
    /// type.
    pub(crate) fn bare(self) -> Self {
        match self.kind {
            Kind::Apply(EMPTY, _) => Self::new(self.ty, Kind::List(Vec::new())),
            _ => self,
        }
    }
}

impl Program {
    /// The program as Faun source.
    pub(crate) fn render(&self) -> String {
        let mut out = String::from("package {}\n\nimport faun {Succ}\n");
        if self.helpers.iter().any(|helper| helper.name.ends_with('!')) {
            out.push_str("import faun.host {Host}\n");
        }
        out.push('\n');
        out.push_str("Fault = [Bad, Worse(Nat)]\n\n");
        for index in 0..self.types.len() {
            out.push_str(&render_declared(index, &self.types));
        }
        for helper in &self.helpers {
            out.push_str(&render_helper(helper));
        }
        out.push_str("main!(host) -> (\n");
        out.push_str("  args = host.args!()\n");
        out.push_str("  n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(7)\n");
        for (index, statement) in self.main.iter().enumerate() {
            out.push_str(&render_statement(index, statement));
        }
        if !self
            .main
            .iter()
            .any(|statement| matches!(statement, Statement::Exit(_)))
        {
            out.push_str("  host.exit!(0)\n");
        }
        out.push_str(")\n");
        out
    }
}

fn render_declared(index: usize, types: &[Declared]) -> String {
    let declared = &types[index];
    let name = type_name(index);
    let variants = declared.variants.iter().enumerate().map(|(at, fields)| {
        let constructor = constructor_name(index, at);
        if fields.is_empty() {
            constructor
        } else {
            format!("{constructor}({})", joined(fields.iter().map(Ty::render)))
        }
    });
    // An order says what is equal too.
    let compared = if declared.is_key(Container::Sorted, types, index) {
        format!("compare : ({name}, {name}) -> Order")
    } else {
        format!("equals : ({name}, {name}) -> Bool")
    };
    let hashed = if declared.is_key(Container::Inserted, types, index) {
        format!("  hash_into : ({name}, h) -> h where Hasher(h)\n")
    } else {
        String::new()
    };
    format!(
        "{name} : [{}].(\n  {compared}\n{hashed}  inspect : {name} -> Str\n)\n\n",
        joined(variants)
    )
}

/// The host as `written`, which a helper with effects is passed first.
fn host_of(name: &str, written: &str) -> Option<String> {
    name.ends_with('!').then(|| written.to_owned())
}

fn render_helper(helper: &Helper) -> String {
    let Helper {
        name,
        parameters,
        result,
        clauses,
    } = helper;
    let host = host_of(name, "host");
    let arrow = if host.is_some() { "=>" } else { "->" };
    let host_type = host_of(name, "Host").into_iter();
    let signature = joined(host_type.chain(parameters.iter().map(Ty::render)));
    let is_open = helper.parameters.iter().any(Ty::is_open);
    let bounds = if is_open {
        " where Equatable(a) & Printable(a)"
    } else {
        ""
    };
    let mut out = format!(
        "{name} : ({signature}) {arrow} {}{bounds}\n",
        result.render()
    );
    for clause in clauses {
        let patterns = clause.patterns.iter().map(render_pattern);
        let patterns = joined(host.iter().cloned().chain(patterns));
        let body = render(&clause.body, 1);
        let _ = match &clause.guard {
            None => writeln!(out, "{name}({patterns}) -> {body}"),
            Some(guard) => writeln!(
                out,
                "{name}({patterns})\n  if {} then {body}",
                render(guard, 1)
            ),
        };
    }
    out.push('\n');
    out
}

fn render_statement(index: usize, statement: &Statement) -> String {
    match statement {
        Statement::Bind(binding) => format!("  {}\n", render_binding(binding, 1)),
        Statement::Print(value) => format!(
            "  p{index} = {}\n  host.println!(\"${{p{index}}}\")\n",
            render(value, 1)
        ),
        Statement::Exit(value) => format!(
            "  host.exit!(U8.wrap({} + ({} % {})))\n",
            FIRST_STATUS,
            render(value, 1),
            STATUSES
        ),
    }
}

/// The lowest status that a program's own `Exit` can have. The runtime uses
/// lower ones, for example when the heap is full.
pub(crate) const FIRST_STATUS: i32 = 16;

/// The number of statuses that a program's own `Exit` can have. All are below
/// 126, because `wasmtime` reports 126 and above as 1, and a shell uses 126 and
/// 127 if it couldn't run the program.
const STATUSES: i32 = 100;

fn render_binding(binding: &Binding, depth: usize) -> String {
    let value = render(&binding.value, depth);
    format!("{} = {value}", render_pattern(&binding.pattern))
}

pub(crate) fn render_pattern(pattern: &Pattern) -> String {
    match pattern {
        Pattern::Wildcard => "_".to_owned(),
        Pattern::Bind(name) => name.clone(),
        Pattern::Number(value) => value.to_string(),
        Pattern::Negative(value) => format!("-{value}"),
        Pattern::Range(low, high) => {
            format!("{}..{}", render_pattern(low), render_pattern(high))
        }
        Pattern::Truth(truth) => render_truth(*truth).to_owned(),
        Pattern::Text(text) => format!("\"{text}\""),
        Pattern::Character(character) => format!("'{character}'"),
        Pattern::Equal(name) => format!("=={name}"),
        Pattern::Tuple(parts) => format!("({})", joined(parts.iter().map(render_pattern))),
        Pattern::Record(fields) => format!("{{{}}}", labelled(fields.iter().map(render_pattern))),
        Pattern::Construct(name, fields) if fields.is_empty() => name.clone(),
        Pattern::Construct(name, fields) => {
            format!("{name}({})", joined(fields.iter().map(render_pattern)))
        }
        Pattern::List(ListPattern { front, rest, back }) => {
            let front = front.iter().map(render_pattern);
            let rest = rest.iter().map(|rest| format!("*{}", render_pattern(rest)));
            let back = back.iter().map(render_pattern);
            format!("[{}]", joined(front.chain(rest).chain(back)))
        }
        Pattern::Either(patterns) => {
            let patterns: Vec<String> = patterns.iter().map(render_pattern).collect();
            format!("({})", patterns.join(" | "))
        }
        Pattern::Whole(name, pattern) => format!("({name} is {})", render_pattern(pattern)),
    }
}

const fn render_truth(truth: bool) -> &'static str {
    if truth { "True" } else { "False" }
}

/// `pattern` where it begins a line, as a sign there would subtract.
fn render_first(pattern: &Pattern) -> String {
    let text = render_pattern(pattern);
    if text.starts_with('-') {
        format!("({text})")
    } else {
        text
    }
}

fn indent(depth: usize) -> String {
    "  ".repeat(depth)
}

/// Writes `expr` as source, inside `depth` levels of blocks.
pub(crate) fn render(expr: &Expr, depth: usize) -> String {
    match &expr.kind {
        Kind::Number(value) => render_number(&expr.ty, *value),
        Kind::Truth(truth) => render_truth(*truth).to_owned(),
        Kind::Text(text) => format!("\"{text}\""),
        Kind::Template(texts, values) => render_template(texts, values, depth),
        Kind::Var(name) => name.clone(),
        Kind::Apply(template, operands) => render_apply(&expr.ty, template, operands, depth),
        Kind::Call(name, operands) => {
            let host = host_of(name, "host");
            let operands = operands.iter().map(|operand| render_bare(operand, depth));
            format!("{name}({})", joined(host.into_iter().chain(operands)))
        }
        Kind::If(condition, yes, no) => format!(
            "(if {} then {} else {})",
            render(condition, depth),
            render(yes, depth),
            render(no, depth)
        ),
        Kind::Match(value, arms) => render_match(value, arms, depth),
        Kind::Is(value, pattern) => {
            format!("({} is {})", render(value, depth), render_pattern(pattern))
        }
        Kind::Block(lines, result) => render_block(lines, result, depth),
        Kind::Tuple(parts) => format!("({})", render_all(parts, depth)),
        Kind::Record(fields) => format!(
            "{{{}}}",
            labelled(fields.iter().map(|field| render(field, depth)))
        ),
        Kind::List(elements) => format!("[{}]", render_all(elements, depth)),
        Kind::Construct(name, fields) if fields.is_empty() => name.clone(),
        Kind::Construct(name, fields) => format!("{name}({})", render_all(fields, depth)),
        Kind::Lambda(parameters, body) => format!(
            "|{}| {}",
            joined(parameters.iter().map(render_pattern)),
            render(body, depth)
        ),
    }
}

fn render_template(texts: &[&str], values: &[Expr], depth: usize) -> String {
    let mut out = format!("\"{}", texts[0]);
    for (value, text) in values.iter().zip(&texts[1..]) {
        let _ = write!(out, "${{{}}}{text}", render(value, depth));
    }
    out.push('"');
    out
}

fn render_all(parts: &[Expr], depth: usize) -> String {
    joined(parts.iter().map(|part| render(part, depth)))
}

/// Writes a numeral with its type, as in `U8.wrap(3)`, because a numeral alone
/// is a `Nat`.
fn render_number(ty: &Ty, value: u128) -> String {
    match ty {
        Ty::Word(word) => format!("{}.wrap({value})", word.name()),
        Ty::Int => format!("Int.of_nat({value})"),
        _ => value.to_string(),
    }
}

/// Writes a numeral without its type, for a place where the code around it
/// gives one.
fn render_bare(expr: &Expr, depth: usize) -> String {
    match expr.kind {
        Kind::Number(value) if expr.ty != Ty::Int => value.to_string(),
        _ => render(expr, depth),
    }
}

/// Returns whether `expr` may be arithmetic on numerals alone, perhaps through
/// names. The compiler rejects such arithmetic if a step doesn't fit the type.
fn may_be_plain(expr: &Expr) -> bool {
    match &expr.kind {
        Kind::Number(_) | Kind::Var(_) => true,
        Kind::Apply(_, operands) if operands.is_empty() => true,
        Kind::Block(_, result) => may_be_plain(result),
        Kind::Apply("({0} + {1})" | "({0} - {1})" | "({0} * {1})", sides) => {
            sides.iter().all(may_be_plain)
        }
        _ => false,
    }
}

fn render_apply(ty: &Ty, template: &str, operands: &[Expr], depth: usize) -> String {
    // The compiler rejects `1 - 2` between numerals, because the result is not
    // a `Nat`. `1.sub(2)` stops at zero.
    let stops = *ty == Ty::Nat && template == "({0} - {1})" && operands.iter().all(may_be_plain);
    let template = if stops { "{0}.sub({1})" } else { template };
    // The right side of an operator gets its type from the left side, unless
    // the left side is a numeral.
    let infix = template.starts_with("({0} ") && template.ends_with(" {1})");
    let typed_left = operands
        .first()
        .is_some_and(|left| !matches!(left.kind, Kind::Number(_)));
    let texts: Vec<String> = operands
        .iter()
        .enumerate()
        .map(|(index, operand)| {
            if infix && typed_left && index == 1 {
                render_bare(operand, depth)
            } else {
                render(operand, depth)
            }
        })
        .collect();
    let mut out = String::new();
    let mut left = template;
    // An operand's own text may look like a place for another.
    while let Some(at) = left.find('{') {
        out.push_str(&left[..at]);
        left = &left[at..];
        let name = left.get(1..2).filter(|_| left.get(2..3) == Some("}"));
        let number = name.and_then(|name| name.parse::<usize>().ok());
        match (name, number) {
            (Some("T"), _) => out.push_str(&ty.render()),
            (_, Some(index)) => out.push_str(&texts[index]),
            _ => {
                out.push('{');
                left = &left[1..];
                continue;
            }
        }
        left = &left[3..];
    }
    out.push_str(left);
    out
}

fn render_match(value: &Expr, arms: &[Arm], depth: usize) -> String {
    let mut out = format!("({} is (\n", render(value, depth));
    for arm in arms {
        let guard = arm
            .guard
            .as_ref()
            .map(|guard| format!(" if {}", render(guard, depth + 1)))
            .unwrap_or_default();
        let _ = writeln!(
            out,
            "{}{}{guard} then {}",
            indent(depth + 1),
            render_first(&arm.pattern),
            render(&arm.body, depth + 1)
        );
    }
    let _ = write!(out, "{}))", indent(depth));
    out
}

fn render_block(lines: &[Line], result: &Expr, depth: usize) -> String {
    let mut out = String::from("(\n");
    for line in lines {
        let line = match line {
            Line::Bind(binding) => render_binding(binding, depth + 1),
            Line::Leave(Leave { test, on, value }) => {
                let (test, value) = (render(test, depth + 1), render(value, depth + 1));
                if *on {
                    format!("if {test} return {value}")
                } else {
                    format!("{test} else return {value}")
                }
            }
        };
        let _ = writeln!(out, "{}{line}", indent(depth + 1));
    }
    let _ = write!(
        out,
        "{}{}\n{})",
        indent(depth + 1),
        render(result, depth + 1),
        indent(depth)
    );
    out
}
