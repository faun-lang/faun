//! The program after names are resolved.
//!
//! An interned symbol identifies a global, and an index identifies a local
//! within its clause. The identity of a site doesn't depend on its span, which
//! is for errors.

pub use crate::literal::Bound;
use crate::literal::{Notation, Sign};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::{Deserialize, Serialize};
use std::convert::Infallible;

use num_bigint::BigUint;

use super::ast::{Arrow, BinaryOp, Span, UnaryOp};
use super::unimported::UnimportedConstructor;
use super::{ModuleId, Symbol};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub modules: Vec<Module>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    pub source: ModuleId,
    pub visible_methods: Vec<Symbol>,
    pub visible_constructors: Vec<Symbol>,
    pub unimported_constructors: Vec<UnimportedConstructor>,
    pub items: Vec<Item>,
    /// The definitions generated for `expect` lines, in source order. Source
    /// code can't write their names.
    pub expectations: Vec<Symbol>,
    /// Each expectation that is an example, with the name of the definition it
    /// documents as a caller writes it, such as `Str.trim`.
    pub examples: Vec<(Symbol, Symbol)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Data(DataDecl),
    Signature(SignatureDecl),
    Clause(Clause),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataDecl {
    pub span: Span,
    pub name: Symbol,
    pub parameters: Vec<Symbol>,
    pub constructors: Vec<ConstructorDecl>,
    pub wrapper: Option<WrapperDecl>,
    pub methods: Vec<MethodItem>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WrapperDecl {
    pub constructor: Symbol,
    pub field: Type,
    pub fields: Fields,
}

/// Who may read the fields of a wrapped record. A module that exports the
/// constructor, with `T.*`, makes the fields public. A module that exports only
/// `T` keeps them private.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Fields {
    Public,
    /// Only the declaring module reads them.
    Private,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstructorDecl {
    pub name: Symbol,
    pub fields: Vec<Type>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MethodItem {
    Signature(SignatureDecl),
    Clause(Clause),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignatureDecl {
    pub span: Span,
    pub name: Symbol,
    /// The name as the source writes it, for method lookup and errors.
    pub spelling: Symbol,
    pub parameters: Vec<Type>,
    pub arrow: Arrow,
    pub result: Type,
    pub source: SignatureSource,
    pub constraints: Vec<Constraint>,
    pub marks: Marks,
}

/// What a target says of a routine after `where`, which the checks and the task pass read.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Marks {
    /// `Consumes(T)`: a bit for each parameter of the type `T`.
    pub consumes: u32,
    pub waits: Waits,
    /// `Blocks`: it may stop the whole thread for long.
    pub blocks: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Waits {
    #[default]
    No,
    /// `Waits`: it waits for the resource that is its first argument.
    Yes,
    /// `Waits(Read)`: in a task, a call of it is also the request `Read`, by its spelling.
    As(Symbol),
}

/// A routine of the target, by the name that the target knows it by.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Routine {
    pub provider: Symbol,
    pub marks: Marks,
}

impl Routine {
    /// One that the compiler calls itself, which says nothing more.
    pub(crate) fn plain(provider: Symbol) -> Self {
        Self {
            provider,
            marks: Marks::default(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SignatureSource {
    Written {
        parameters: Vec<Span>,
        /// Absent if an alias gives the whole type.
        arrow: Option<Span>,
        result: Span,
        constraints: Vec<Span>,
    },
    /// The signature of an `expect` line, which returns a `Bool`.
    Expect,
    /// Supplied by the compiler, for a derived member or an entry.
    Implied,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Constraint {
    Member {
        variable: Symbol,
        member: Symbol,
        ty: Type,
        /// The alias that the bound was written through, such as `Hasher(h)`.
        /// If aliases are nested, it's the outermost, which is the one the
        /// caller has to require.
        through: Option<Symbol>,
    },
    Alias {
        name: Symbol,
        arguments: Vec<Type>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Type {
    Named(Symbol, Vec<Self>),
    Variable(Symbol),
    Function(Vec<Self>, Arrow, Box<Self>),
    /// The flag is true for an open row, which also allows tags from the
    /// caller.
    Variants(Vec<ConstructorDecl>, bool),
    /// The flag is true for an open record, which also allows fields from the
    /// caller.
    Record(Vec<(Symbol, Self)>, bool),
    Tuple(Vec<Self>),
    /// Infer this type from the signed function's clauses.
    Hole,
}

impl Type {
    fn append_children<'a>(&'a self, out: &mut Vec<&'a Self>) {
        match self {
            Self::Variable(_) | Self::Hole => {}
            Self::Named(_, types) | Self::Tuple(types) => out.extend(types),
            Self::Function(parameters, _, result) => {
                out.extend(parameters.iter().chain([&**result]));
            }
            Self::Variants(tags, _) => out.extend(tags.iter().flat_map(|tag| &tag.fields)),
            Self::Record(fields, _) => out.extend(fields.iter().map(|(_, field)| field)),
        }
    }

    #[must_use]
    pub fn children(&self) -> Vec<&Self> {
        let mut children = Vec::new();
        self.append_children(&mut children);
        children
    }

    /// Visits the type itself, then each subtree in source order.
    pub(crate) fn walk(&self) -> impl Iterator<Item = &Self> {
        let mut pending = Vec::new();
        let mut root = Some(self);
        std::iter::from_fn(move || {
            let ty = root.take().or_else(|| pending.pop())?;
            let start = pending.len();
            ty.append_children(&mut pending);
            pending[start..].reverse();
            Some(ty)
        })
    }

    /// Includes repeated occurrences, which matter when expanding aliases.
    pub(crate) fn variables(&self) -> impl Iterator<Item = Symbol> + '_ {
        self.walk().filter_map(|ty| match ty {
            Self::Variable(name) => Some(*name),
            _ => None,
        })
    }

    /// Rebuilds the type with each child replaced by the result of `child`, in
    /// source order.
    ///
    /// # Errors
    /// Returns the first error from `child`.
    pub fn try_map<E>(&self, child: &mut impl FnMut(&Self) -> Result<Self, E>) -> Result<Self, E> {
        let mut each = |types: &[Self]| types.iter().map(&mut *child).collect::<Result<_, E>>();
        Ok(match self {
            Self::Variable(_) | Self::Hole => self.clone(),
            Self::Named(name, arguments) => Self::Named(*name, each(arguments)?),
            Self::Tuple(members) => Self::Tuple(each(members)?),
            Self::Function(parameters, arrow, result) => {
                let parameters = each(parameters)?;
                Self::Function(parameters, *arrow, Box::new(child(result)?))
            }
            Self::Variants(tags, open) => Self::Variants(
                tags.iter()
                    .map(|tag| {
                        let fields = each(&tag.fields)?;
                        Ok(ConstructorDecl {
                            name: tag.name,
                            fields,
                        })
                    })
                    .collect::<Result<_, E>>()?,
                *open,
            ),
            Self::Record(fields, open) => Self::Record(
                fields
                    .iter()
                    .map(|(name, field)| Ok((*name, child(field)?)))
                    .collect::<Result<_, E>>()?,
                *open,
            ),
        })
    }

    #[must_use]
    pub fn map(&self, mut child: impl FnMut(&Self) -> Self) -> Self {
        let mapped = self.try_map(&mut |ty| Ok::<_, Infallible>(child(ty)));
        mapped.unwrap_or_else(|never| match never {})
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    pub site: SiteId,
    pub span: Span,
    pub name: Symbol,
    pub patterns: Vec<Pattern>,
    /// Compiler-generated clauses have no pattern spans.
    pub pattern_spans: Vec<Span>,
    pub guard: Option<Expr>,
    pub body: Body,
    pub locals: u32,
    pub effects: Vec<EffectParameter>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectParameter {
    pub local: LocalId,
    pub name: Symbol,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct LocalId(pub u32);

impl LocalId {
    #[must_use]
    pub(crate) fn index(self) -> usize {
        usize::try_from(self.0).expect("u32 fits usize")
    }
}

/// The identity of a place in the program. A clone keeps its identity, and each
/// new occurrence needs a fresh one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct SiteId(pub u32);

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub(crate) struct Sites {
    next: u32,
    /// The calls of `inspect` that string interpolations expand into. If the
    /// value is already a `Str`, it's used without the call.
    #[serde(serialize_with = "crate::sorted::set")]
    interpolated: HashSet<SiteId>,
    /// The constructors written without their type's name, such as `Ok` for
    /// `Result.Ok`.
    #[serde(serialize_with = "crate::sorted::set")]
    words: HashSet<SiteId>,
    /// The calls that a record builder, such as `f.{a: x, b: y}`, expands into.
    #[serde(serialize_with = "crate::sorted::set")]
    builds: HashSet<SiteId>,
    /// For an argument that passes a field of a record builder, the field's
    /// name.
    #[serde(serialize_with = "crate::sorted::map")]
    built_fields: HashMap<SiteId, Symbol>,
    /// The `{}` that a block without a last value returns.
    #[serde(serialize_with = "crate::sorted::set")]
    empty_endings: HashSet<SiteId>,
}

impl Sites {
    pub(crate) const fn fresh(&mut self) -> SiteId {
        let site = SiteId(self.next);
        self.next = self.next.checked_add(1).expect("fewer than 2^32 HIR sites");
        site
    }

    pub(crate) fn interpolate(&mut self, site: SiteId) {
        self.interpolated.insert(site);
    }

    pub(crate) fn is_interpolated(&self, site: SiteId) -> bool {
        self.interpolated.contains(&site)
    }

    pub(crate) fn word(&mut self, site: SiteId) {
        self.words.insert(site);
    }

    pub(crate) fn is_word(&self, site: SiteId) -> bool {
        self.words.contains(&site)
    }

    pub(crate) fn build(&mut self, site: SiteId) {
        self.builds.insert(site);
    }

    pub(crate) fn is_build(&self, site: SiteId) -> bool {
        self.builds.contains(&site)
    }

    pub(crate) fn build_field(&mut self, site: SiteId, field: Symbol) {
        self.built_fields.insert(site, field);
    }

    pub(crate) fn built_field(&self, site: SiteId) -> Option<Symbol> {
        self.built_fields.get(&site).copied()
    }

    pub(crate) fn empty_ending(&mut self, span: Span) -> Expr {
        let ending = self.expr(span, ExprKind::Record(Vec::new()));
        self.empty_endings.insert(ending.site);
        ending
    }

    /// Returns whether `expression` returns the `{}` of a block without a last
    /// value.
    pub(crate) fn ends_empty(&self, expression: &Expr) -> bool {
        match &expression.kind {
            ExprKind::Block(body) => self.ends_empty(&body.result),
            ExprKind::If(_, yes, no) => self.ends_empty(yes) || self.ends_empty(no),
            _ => self.empty_endings.contains(&expression.site),
        }
    }

    pub(crate) const fn expr(&mut self, span: Span, kind: ExprKind) -> Expr {
        Expr {
            site: self.fresh(),
            span,
            kind,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Pattern {
    Wild,
    Bind(LocalId),
    Constructor(Symbol, Vec<Self>),
    Tag(Symbol, Vec<Self>),
    Number {
        magnitude: BigUint,
        sign: Sign,
        notation: Notation,
    },
    /// A range includes both bounds. If a bound is absent, the range is open on
    /// that side.
    Range(Option<Bound>, Option<Bound>),
    List(Vec<Self>, Option<Box<Self>>),
    Ending(Box<Self>, Vec<Self>),
    Record(Vec<(Symbol, Self)>, bool),
    Tuple(Vec<Self>),
    /// Tested with string equality, so it doesn't cover a constructor.
    String(Vec<u8>),
    /// Every alternative must bind the same locals.
    Or(Vec<Self>),
    As(LocalId, Box<Self>),
}

impl Pattern {
    /// Returns every combination of the alternatives in `patterns`, in source
    /// order.
    #[must_use]
    pub fn rows(patterns: &[Self]) -> Vec<Vec<Self>> {
        product(patterns.iter().map(Self::choices).collect())
    }

    /// Returns the patterns directly inside this one, in source order.
    pub fn parts(&self) -> impl Iterator<Item = &Self> {
        let (before, list, fields, after): (_, &[Self], &[(Symbol, Self)], _) = match self {
            Self::Constructor(_, parts)
            | Self::Tag(_, parts)
            | Self::Tuple(parts)
            | Self::Or(parts) => (None, parts, &[], None),
            Self::List(elements, rest) => (None, elements, &[], rest.as_deref()),
            Self::Ending(front, last) => (Some(&**front), last, &[], None),
            Self::Record(fields, _) => (None, &[], fields, None),
            Self::As(_, inner) => (Some(&**inner), &[], &[], None),
            Self::Wild
            | Self::Bind(_)
            | Self::Number { .. }
            | Self::Range(..)
            | Self::String(_) => (None, &[], &[], None),
        };
        let fields = fields.iter().map(|(_, field)| field);
        before.into_iter().chain(list).chain(fields).chain(after)
    }

    #[must_use]
    pub fn has_alternatives(&self) -> bool {
        matches!(self, Self::Or(_)) || self.parts().any(Self::has_alternatives)
    }

    #[must_use]
    pub fn choices(&self) -> Vec<Self> {
        match self {
            Self::Or(alternatives) => alternatives.iter().flat_map(Self::choices).collect(),
            Self::Constructor(constructor, fields) => Self::rows(fields)
                .into_iter()
                .map(|fields| Self::Constructor(*constructor, fields))
                .collect(),
            Self::Tag(label, fields) => Self::rows(fields)
                .into_iter()
                .map(|fields| Self::Tag(*label, fields))
                .collect(),
            Self::Tuple(members) => Self::rows(members).into_iter().map(Self::Tuple).collect(),
            Self::As(local, pattern) => pattern
                .choices()
                .into_iter()
                .map(|pattern| Self::As(*local, Box::new(pattern)))
                .collect(),
            Self::List(elements, rest) => list_choices(elements, rest.as_deref()),
            Self::Ending(front, last) => ending_choices(front, last),
            Self::Record(fields, open) => {
                let patterns: Vec<Self> = fields.iter().map(|(_, field)| field.clone()).collect();
                Self::rows(&patterns)
                    .into_iter()
                    .map(|row| {
                        let named = fields.iter().map(|(name, _)| *name).zip(row).collect();
                        Self::Record(named, *open)
                    })
                    .collect()
            }
            Self::Wild
            | Self::Bind(_)
            | Self::Number { .. }
            | Self::Range(..)
            | Self::String(_) => vec![self.clone()],
        }
    }
}

fn list_choices(elements: &[Pattern], rest: Option<&Pattern>) -> Vec<Pattern> {
    let rests: Vec<Option<Pattern>> = rest.map_or_else(
        || vec![None],
        |rest| rest.choices().into_iter().map(Some).collect(),
    );
    Pattern::rows(elements)
        .into_iter()
        .flat_map(|row| {
            rests
                .iter()
                .map(move |rest| Pattern::List(row.clone(), rest.clone().map(Box::new)))
        })
        .collect()
}

fn ending_choices(front: &Pattern, last: &[Pattern]) -> Vec<Pattern> {
    let rows = Pattern::rows(last);
    front
        .choices()
        .into_iter()
        .flat_map(|front| {
            rows.iter()
                .map(move |row| Pattern::Ending(Box::new(front.clone()), row.clone()))
        })
        .collect()
}

/// Returns a row for each way to pick one pattern from every column. The first
/// column varies slowest.
fn product(columns: Vec<Vec<Pattern>>) -> Vec<Vec<Pattern>> {
    columns.into_iter().fold(vec![Vec::new()], |rows, column| {
        rows.iter()
            .flat_map(|row| {
                column.iter().map(move |choice| {
                    let mut row = row.clone();
                    row.push(choice.clone());
                    row
                })
            })
            .collect()
    })
}

/// The pattern's equality tests run before the arm's guard.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pattern: Pattern,
    pub pattern_span: Span,
    pub guard: Option<Expr>,
    pub body: Expr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Body {
    pub bindings: Vec<Binding>,
    pub result: Expr,
}

impl Body {
    pub(crate) fn exprs(&self) -> impl Iterator<Item = &Expr> {
        let values = self.bindings.iter().map(|binding| &binding.value);
        values.chain([&self.result])
    }

    pub(crate) fn exprs_mut(&mut self) -> impl Iterator<Item = &mut Expr> {
        let values = self.bindings.iter_mut().map(|binding| &mut binding.value);
        values.chain([&mut self.result])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    pub pattern: Pattern,
    pub pattern_span: Span,
    pub value: Expr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub site: SiteId,
    pub span: Span,
    pub kind: ExprKind,
}

// Read-only passes and rewrites must see the same children in the same order.
// The only variation is how the tree is borrowed.
macro_rules! visit_children {
    ($name:ident, $exprs:ident $(, $mutable:ident)?) => {
        /// Visits children in evaluation order and stops at the first error.
        #[expect(
            clippy::too_many_lines,
            reason = "one arm per expression form, so a new form must say what is inside it"
        )]
        pub(crate) fn $name<'a, E>(
            &'a $($mutable)? self,
            mut visit: impl FnMut(&'a $($mutable)? Self) -> Result<(), E>,
        ) -> Result<(), E> {
            match &$($mutable)? self.kind {
                ExprKind::Local(_)
                | ExprKind::Global(_)
                | ExprKind::Constructor(_)
                | ExprKind::Tag(_)
                | ExprKind::Associated(..)
                | ExprKind::Hole
                | ExprKind::Number(_)
                | ExprKind::Character(_)
                | ExprKind::Decimal(..) => {}
                ExprKind::String(parts) => {
                    for part in parts {
                        if let StringPart::Interpolation(inner) = part {
                            visit(inner)?;
                        }
                    }
                }
                ExprKind::List(elements, rest) => {
                    elements.into_iter().try_for_each(&mut visit)?;
                    if let Some(tail) = rest {
                        visit(tail)?;
                    }
                }
                ExprKind::Record(fields) => {
                    for (_, value) in fields {
                        visit(value)?;
                    }
                }
                ExprKind::Update(base, fields) => {
                    visit(base)?;
                    for (_, value) in fields {
                        visit(value)?;
                    }
                }
                ExprKind::Tuple(members) => members.into_iter().try_for_each(visit)?,
                ExprKind::Lambda(_, inner)
                | ExprKind::Member(inner, _)
                | ExprKind::Unary(_, inner)
                | ExprKind::Try(inner)
                | ExprKind::Return(inner) => visit(inner)?,
                ExprKind::Is(test) => visit(&$($mutable)? test.value)?,
                ExprKind::Call(head, arguments) | ExprKind::Method(head, _, _, arguments) => {
                    visit(head)?;
                    arguments.into_iter().try_for_each(visit)?;
                }
                ExprKind::Binary(_, left, right) => {
                    visit(left)?;
                    visit(right)?;
                }
                ExprKind::If(condition, yes, no) => {
                    visit(condition)?;
                    visit(yes)?;
                    visit(no)?;
                }
                ExprKind::Match(value, arms) => {
                    visit(value)?;
                    for arm in arms {
                        if let Some(guard) = &$($mutable)? arm.guard {
                            visit(guard)?;
                        }
                        visit(&$($mutable)? arm.body)?;
                    }
                }
                ExprKind::Block(body) => body.$exprs().try_for_each(visit)?,
            }
            Ok(())
        }
    };
}

impl Expr {
    visit_children!(try_for_each_child, exprs);
    visit_children!(try_for_each_child_mut, exprs_mut, mut);

    /// Returns the first expression that passes `test`, visiting parents first.
    pub(crate) fn find<'a>(&'a self, test: &impl Fn(&Self) -> bool) -> Option<&'a Self> {
        if test(self) {
            return Some(self);
        }
        self.try_for_each_child(|child| child.find(test).map_or(Ok(()), Err))
            .err()
    }

    /// Visits children in evaluation order.
    pub(crate) fn for_each_child<'a>(&'a self, mut visit: impl FnMut(&'a Self)) {
        let visited: Result<(), Infallible> = self.try_for_each_child(|child| {
            visit(child);
            Ok(())
        });
        let Ok(()) = visited;
    }

    /// Visits children in evaluation order.
    pub(crate) fn for_each_child_mut(&mut self, mut visit: impl FnMut(&mut Self)) {
        let visited: Result<(), Infallible> = self.try_for_each_child_mut(|child| {
            visit(child);
            Ok(())
        });
        let Ok(()) = visited;
    }
}

/// The test `value is pattern`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Test {
    pub value: Expr,
    pub pattern: Pattern,
    pub pattern_span: Span,
}

/// A `where` member reached through its type variable, such as `a.zero`.
///
/// A misspelled value before a `.` looks the same here. Only the checker can
/// tell them apart, because it knows which names the signature bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssociatedMember {
    pub variable: Symbol,
    pub variable_span: Span,
    pub member: Symbol,
    pub similar: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Local(LocalId),
    Global(Symbol),
    Constructor(Symbol),
    Tag(Symbol),
    Associated(Box<AssociatedMember>),
    /// An expression with an error, which can have any type. Only a survey
    /// keeps these.
    Hole,
    Number(BigUint),
    Character(char),
    Decimal(BigUint, u32),
    String(Vec<StringPart>),
    List(Vec<Expr>, Option<Box<Expr>>),
    Record(Vec<(Symbol, Expr)>),
    Update(Box<Expr>, Vec<(Symbol, Expr)>),
    Tuple(Vec<Expr>),
    Lambda(Vec<Pattern>, Box<Expr>),
    Call(Box<Expr>, Vec<Expr>),
    Member(Box<Expr>, Symbol),
    Method(Box<Expr>, Symbol, Span, Vec<Expr>),
    Unary(UnaryOp, Box<Expr>),
    Binary(BinaryOp, Box<Expr>, Box<Expr>),
    /// The expression `value?`, which returns an `Error` from the enclosing
    /// clause or lambda.
    Try(Box<Expr>),
    Return(Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    /// The names that the test binds are visible in the rest of an `&` chain
    /// and in the condition's `then` branch.
    Is(Box<Test>),
    /// The arm's bindings are visible in the guard and body.
    Match(Box<Expr>, Vec<Arm>),
    /// Block locals use the enclosing clause's numbering.
    Block(Box<Body>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StringPart {
    Text(Vec<u8>),
    Interpolation(Expr),
}
