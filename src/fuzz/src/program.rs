//! The generated program as a tree. Every expression has a type, so the
//! generator and the shrinker can replace one by another of the same type.

use std::fmt::Write as _;

/// The error type of every generated `Result`. Each program declares it.
pub(crate) const FAULT: &str = "Fault";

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
}

impl Ty {
    pub(crate) fn list(element: Self) -> Self {
        Self::List(Box::new(element))
    }

    pub(crate) fn result(value: Self) -> Self {
        Self::Result(Box::new(value))
    }

    /// Returns whether the type contains no list, string or declared type. A
    /// loop can make values of those types larger and larger.
    pub(crate) fn is_flat(&self) -> bool {
        match self {
            Self::Nat | Self::Int | Self::Word(_) | Self::Bool | Self::Fault => true,
            Self::List(_) | Self::Named(_) | Self::Str => false,
            Self::Tuple(parts) | Self::Record(parts) => parts.iter().all(Self::is_flat),
            Self::Result(value) => value.is_flat(),
        }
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
    Var(String),
    /// A library function or an operator, as source text. `{0}` and `{1}` are
    /// its operands, and `{T}` is the type of the expression.
    Apply(&'static str, Vec<Expr>),
    /// A call of one of the program's helpers.
    Call(String, Vec<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<Arm>),
    Block(Vec<Binding>, Box<Expr>),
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
    Tuple(Vec<Self>),
    Record(Vec<Self>),
    Construct(String, Vec<Self>),
    Empty,
    /// A list's first element and the rest.
    Front(Box<Self>, Box<Self>),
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
        let first_typed = |mut parts: Vec<Self>| {
            if !parts.is_empty() {
                let first = parts.remove(0).typed(types);
                parts.insert(0, first);
            }
            parts
        };
        let all_typed = |parts: Vec<Self>| parts.into_iter().map(|part| part.typed(types));
        let kind = match self.kind {
            Kind::Construct(name, fields) if name == "Error" => {
                let ok = Self::least(&self.ty, types);
                let error = Self::new(self.ty.clone(), Kind::Construct(name, fields));
                let never = Self::new(Ty::Bool, Kind::Truth(false));
                Kind::If(Box::new(never), Box::new(ok), Box::new(error))
            }
            Kind::Construct(name, fields) => Kind::Construct(name, all_typed(fields).collect()),
            Kind::Tuple(parts) => Kind::Tuple(all_typed(parts).collect()),
            Kind::Record(fields) => Kind::Record(all_typed(fields).collect()),
            Kind::List(elements) => Kind::List(first_typed(elements)),
            Kind::If(test, yes, no) => Kind::If(test, Box::new(yes.typed(types)), no),
            Kind::Match(value, mut arms) => {
                if let Some(arm) = arms.first_mut() {
                    arm.body = arm.body.clone().typed(types);
                }
                Kind::Match(value, arms)
            }
            Kind::Block(bindings, result) => Kind::Block(bindings, Box::new(result.typed(types))),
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
        for (index, declared) in self.types.iter().enumerate() {
            out.push_str(&render_declared(index, declared));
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

fn render_declared(index: usize, declared: &Declared) -> String {
    let name = type_name(index);
    let variants = declared.variants.iter().enumerate().map(|(at, fields)| {
        let constructor = constructor_name(index, at);
        if fields.is_empty() {
            constructor
        } else {
            format!("{constructor}({})", joined(fields.iter().map(Ty::render)))
        }
    });
    format!(
        "{name} : [{}].(\n  equals : ({name}, {name}) -> Bool\n  inspect : {name} -> Str\n)\n\n",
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
    let parameters = joined(host_type.chain(parameters.iter().map(Ty::render)));
    let mut out = format!("{name} : ({parameters}) {arrow} {}\n", result.render());
    for clause in clauses {
        let patterns = clause.patterns.iter().map(render_pattern);
        let patterns = joined(host.iter().cloned().chain(patterns));
        let _ = writeln!(out, "{name}({patterns}) -> {}", render(&clause.body, 1));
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
        Pattern::Tuple(parts) => format!("({})", joined(parts.iter().map(render_pattern))),
        Pattern::Record(fields) => format!("{{{}}}", labelled(fields.iter().map(render_pattern))),
        Pattern::Construct(name, fields) if fields.is_empty() => name.clone(),
        Pattern::Construct(name, fields) => {
            format!("{name}({})", joined(fields.iter().map(render_pattern)))
        }
        Pattern::Empty => "[]".to_owned(),
        Pattern::Front(first, rest) => {
            format!("[{}, *{}]", render_pattern(first), render_pattern(rest))
        }
    }
}

fn indent(depth: usize) -> String {
    "  ".repeat(depth)
}

/// Writes `expr` as source, inside `depth` levels of blocks.
pub(crate) fn render(expr: &Expr, depth: usize) -> String {
    match &expr.kind {
        Kind::Number(value) => render_number(&expr.ty, *value),
        Kind::Truth(truth) => if *truth { "True" } else { "False" }.to_owned(),
        Kind::Text(text) => format!("\"{text}\""),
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
        Kind::Block(bindings, result) => render_block(bindings, result, depth),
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
    let mut out = template.replace("{T}", &ty.render());
    for (index, operand) in operands.iter().enumerate() {
        let text = if infix && typed_left && index == 1 {
            render_bare(operand, depth)
        } else {
            render(operand, depth)
        };
        out = out.replace(&format!("{{{index}}}"), &text);
    }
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
            render_pattern(&arm.pattern),
            render(&arm.body, depth + 1)
        );
    }
    let _ = write!(out, "{}))", indent(depth));
    out
}

fn render_block(bindings: &[Binding], result: &Expr, depth: usize) -> String {
    let mut out = String::from("(\n");
    for binding in bindings {
        let _ = writeln!(
            out,
            "{}{}",
            indent(depth + 1),
            render_binding(binding, depth + 1)
        );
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
