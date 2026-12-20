//! Syntax tree built by the Ori-compatible frontend.
//!
//! Names and literals store byte ranges into the source, so the parser does
//! not allocate a string for every name. Resolution replaces these ranges
//! with interned symbols.
//!
//! Expressions and patterns are not allocated one by one. A module's
//! [`Tree`] stores one vector for each kind of node, and nodes refer to each
//! other by index ([`ExprId`], [`PatternId`]) or by a [`Run`] of one vector.
//! A node is then a small value that is copied freely.

use serde::{Deserialize, Serialize};
use std::marker::PhantomData;
use std::ops::Index;

/// A half-open byte range in one source file.
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize,
)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    /// Creates the span from byte `start` to byte `end`.
    ///
    /// # Panics
    ///
    /// Panics if either offset is past 4 GiB.
    #[must_use]
    pub fn new(start: usize, end: usize) -> Self {
        Self {
            start: u32::try_from(start).expect("source is smaller than 4 GiB"),
            end: u32::try_from(end).expect("source is smaller than 4 GiB"),
        }
    }

    /// Returns the source text this span covers.
    ///
    /// # Panics
    ///
    /// Panics if the span did not come from `source`.
    #[must_use]
    pub fn text(self, source: &str) -> &str {
        let start = usize::try_from(self.start).expect("u32 fits usize");
        let end = usize::try_from(self.end).expect("u32 fits usize");
        &source[start..end]
    }

    #[must_use]
    pub const fn through(self, end: Self) -> Self {
        Self {
            start: self.start,
            end: end.end,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Name(pub Span);

impl Name {
    /// An effect's name ends with `!`.
    #[must_use]
    pub fn is_effect(self, source: &str) -> bool {
        self.0.end > self.0.start && source.as_bytes()[index(self.0.end) - 1] == b'!'
    }

    /// The names of types and constructors are capitalised.
    #[must_use]
    pub fn is_capitalised(self, source: &str) -> bool {
        source
            .as_bytes()
            .get(index(self.0.start))
            .is_some_and(u8::is_ascii_uppercase)
            && self.0.end > self.0.start
    }

    /// Returns this name's spelling.
    ///
    /// # Panics
    ///
    /// Panics if the name did not come from `source`.
    #[must_use]
    pub fn text(self, source: &str) -> &str {
        self.0.text(source)
    }
}

/// A parsed source file, before name resolution or type checking.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Module {
    pub items: Vec<Item>,
    pub tree: Tree,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item {
    Header(HeaderDecl),
    Import(ImportDecl),
    Exports(ExportsDecl),
    Data(DataDecl),
    Alias(AliasDecl),
    Constraints(ConstraintAliasDecl),
    Signature(SignatureDecl),
    Clause(Clause),
    /// `faun test` runs each `expect`.
    Expect(Expect),
    /// Only a lenient parse returns this.
    Error(Span),
}

/// The clause of an `expect` has no parameters and returns a `Bool`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Expect {
    pub clause: Clause,
    /// Present only when the `expect` is directly beneath a definition's
    /// last line, or beneath another of its examples, with no blank line.
    /// It names the example and changes nothing else.
    pub example_of: Option<Example>,
}

/// For a method, `owner` names the type that contains it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Example {
    pub owner: Option<Name>,
    pub name: Name,
}

impl Example {
    #[must_use]
    pub fn text(self, source: &str) -> String {
        let name = self.name.text(source);
        self.owner.map_or_else(
            || name.to_owned(),
            |owner| format!("{}.{name}", owner.text(source)),
        )
    }
}

/// An alias such as `Name(a) = Type` gives a type another name and creates
/// no type.
///
/// Each use applies it to as many types as it has parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AliasDecl {
    pub span: Span,
    pub name: Name,
    pub params: Run<Name>,
    pub ty: TypeId,
}

/// `Name(a) = where ...` names requirements that a `where` clause may apply
/// together, and is not a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstraintAliasDecl {
    pub span: Span,
    pub name: Name,
    pub parameters: Run<Name>,
    pub constraints: Run<Constraint>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeaderKind {
    Package,
}

/// Only a package root has a header, and the loader decides its fields.
///
/// Whether a package builds a binary depends on whether its entry defines
/// `main!`, not on its header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeaderDecl {
    pub span: Span,
    pub kind: HeaderKind,
    pub fields: Run<HeaderField>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeaderField {
    pub span: Span,
    pub name: Name,
    pub value: HeaderValue,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeaderValue {
    /// The string as written, with its escapes not decoded.
    Text(Run<Span>),
    Packages(Run<Dependency>),
}

/// `path` locates the package's root module, relative to the header's file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dependency {
    pub span: Span,
    pub name: Name,
    /// The path as written, with its escapes not decoded.
    pub path: Run<Span>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImportDecl {
    pub span: Span,
    pub path: Run<Name>,
    pub imported: Imported,
}

/// What an import takes: the module itself, by its last name, or names
/// the module exports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Imported {
    Module,
    Names(Run<Exposure>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExportsDecl {
    pub span: Span,
    pub exports: Run<Export>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exposure {
    pub exported: Name,
    pub local: Name,
    pub constructors: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Export {
    pub name: Name,
    pub constructors: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DataDecl {
    pub span: Span,
    pub name: Name,
    pub params: Run<Name>,
    pub representation: DataRepresentation,
    pub methods: Run<MethodItem>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DataRepresentation {
    Sum(Run<ConstructorDecl>),
    Wrapper(TypeId),
}

impl DataDecl {
    /// A wrapper has no constructors.
    #[must_use]
    pub const fn constructors(&self) -> Run<ConstructorDecl> {
        match self.representation {
            DataRepresentation::Sum(constructors) => constructors,
            DataRepresentation::Wrapper(_) => Run::empty(),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConstructorDecl {
    pub name: Name,
    pub fields: Run<TypeId>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TypeField {
    pub name: Name,
    pub ty: TypeId,
}

/// Module directives and nested types cannot occur in a method block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MethodItem {
    Signature(SignatureDecl),
    Clause(Clause),
    Expect(Expect),
    /// Only a lenient parse returns this.
    Error(Span),
}

/// Which arrow a function's type has: `->` if it is pure, `=>` if it may
/// perform effects.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Arrow {
    Pure,
    Effect,
}

impl Arrow {
    /// The arrow a definition of this name has.
    #[must_use]
    pub fn of_name(name: &str) -> Self {
        if name.ends_with('!') {
            Self::Effect
        } else {
            Self::Pure
        }
    }

    #[must_use]
    pub const fn text(self) -> &'static str {
        match self {
            Self::Pure => "->",
            Self::Effect => "=>",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrittenArrow {
    pub span: Span,
    pub arrow: Arrow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignatureDecl {
    pub span: Span,
    pub name: Name,
    pub parameters: Run<TypeId>,
    /// None where nothing is before the result.
    pub arrow: Option<WrittenArrow>,
    pub result: TypeId,
    pub constraints: Run<Constraint>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constraint {
    /// `a.add : (a, a) -> a` requires a method of every type `a` can be, and
    /// `a.zero : a` requires a value, read as `a.zero`.
    Member {
        span: Span,
        variable: Name,
        member: Name,
        parameters: Run<TypeId>,
        arrow: Option<WrittenArrow>,
        result: TypeId,
    },
    Alias {
        span: Span,
        name: Name,
        arguments: Run<TypeId>,
    },
}

impl Constraint {
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Member { span, .. } | Self::Alias { span, .. } => *span,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Type {
    Named {
        span: Span,
        name: Name,
        arguments: Run<TypeId>,
    },
    Function {
        span: Span,
        parameters: Run<TypeId>,
        arrow: Arrow,
        result: TypeId,
    },
    /// With `*`, as in `[A, *]`, the tag row contains at least these tags,
    /// and a caller's row may contain others.
    Variants {
        span: Span,
        constructors: Run<ConstructorDecl>,
        open: bool,
    },
    /// With `*`, as in `{x: T, *}`, the record has at least these fields,
    /// and a caller's record may have others.
    Record {
        span: Span,
        fields: Run<TypeField>,
        open: bool,
    },
    /// A tuple has two or more members.
    Tuple { span: Span, members: Run<TypeId> },
    /// In a function's signature, `_` is whatever type its clauses give it.
    Hole { span: Span },
}

impl Type {
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Named { span, .. }
            | Self::Function { span, .. }
            | Self::Variants { span, .. }
            | Self::Record { span, .. }
            | Self::Tuple { span, .. }
            | Self::Hole { span } => *span,
        }
    }
}

/// Consecutive clauses are grouped later.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Clause {
    pub span: Span,
    pub name: Name,
    pub patterns: Run<PatternId>,
    pub results: Results,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pattern: PatternId,
    pub results: Results,
}

/// The results of a clause or an arm whose patterns match.
///
/// Where every guard is false and there is no `otherwise`, matching continues
/// with the next case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Results {
    pub guarded: Run<Guarded>,
    /// The result after `->`, `=`, an unguarded arm's `then`, or `else`.
    pub otherwise: Option<ExprId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Guarded {
    pub condition: ExprId,
    pub result: ExprId,
}

/// One way through a case, with its guard if it has one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Branch {
    pub guard: Option<ExprId>,
    pub result: ExprId,
}

impl Branch {
    pub fn exprs(self) -> impl Iterator<Item = ExprId> {
        self.guard.into_iter().chain([self.result])
    }
}

impl Results {
    #[must_use]
    pub const fn unguarded(result: ExprId) -> Self {
        Self {
            guarded: Run::empty(),
            otherwise: Some(result),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Statement {
    /// On the last line, the value is the block's result; on any other
    /// line, it is evaluated for its effect.
    Value(ExprId),
    Binding {
        pattern: PatternId,
        value: ExprId,
    },
    /// `condition else return value` returns `early_return` if the condition
    /// fails; otherwise the later lines run and see what it bound.
    Else {
        span: Span,
        condition: ExprId,
        early_return: ExprId,
    },
    /// `if condition return value` returns `early_return`, which sees what
    /// the condition bound, if it holds; otherwise the later lines run.
    If {
        span: Span,
        condition: ExprId,
        early_return: ExprId,
    },
}

impl Statement {
    pub fn exprs(self) -> impl Iterator<Item = ExprId> {
        let (first, second) = match self {
            Self::Value(value) | Self::Binding { value, .. } => (value, None),
            Self::Else {
                condition,
                early_return,
                ..
            }
            | Self::If {
                condition,
                early_return,
                ..
            } => (condition, Some(early_return)),
        };
        std::iter::once(first).chain(second)
    }

    #[must_use]
    pub const fn is_early_return(self) -> bool {
        matches!(self, Self::Else { .. } | Self::If { .. })
    }
}

impl Default for Statement {
    fn default() -> Self {
        Self::Value(ExprId::default())
    }
}

/// Parsing deliberately does not decide a numeral's type or magnitude.
///
/// `span` keeps every digit and radix marker for later elaboration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Numeral {
    pub span: Span,
    pub kind: NumeralKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    pub numeral: Numeral,
    pub negative: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumeralKind {
    Number,
    Character,
    /// A float has digits on both sides of a point, as in `1.5` or `1.0e-12`.
    Decimal,
}

impl Numeral {
    #[must_use]
    pub fn text(self, source: &str) -> &str {
        self.span.text(source)
    }

    #[must_use]
    pub fn radix(self, source: &str) -> u32 {
        let text = self.text(source);
        if text.starts_with("0x") {
            16
        } else if text.starts_with("0b") {
            2
        } else {
            10
        }
    }

    #[must_use]
    pub fn digits(self, source: &str) -> &str {
        let text = self.text(source);
        text.strip_prefix("0x")
            .or_else(|| text.strip_prefix("0b"))
            .unwrap_or(text)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ExprId(u32);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct TypeId(u32);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PatternId(u32);

/// A range of one of a [`Tree`]'s vectors, in the order written.
pub struct Run<T> {
    start: u32,
    end: u32,
    of: PhantomData<fn() -> T>,
}

impl<T> Run<T> {
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            start: 0,
            end: 0,
            of: PhantomData,
        }
    }

    #[must_use]
    pub fn len(self) -> usize {
        index(self.end - self.start)
    }

    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.start == self.end
    }
}

impl<T> Clone for Run<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Run<T> {}

impl<T> PartialEq for Run<T> {
    fn eq(&self, other: &Self) -> bool {
        (self.start, self.end) == (other.start, other.end)
    }
}

impl<T> Eq for Run<T> {}

impl<T> Default for Run<T> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<T> std::fmt::Debug for Run<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}..{}", self.start, self.end)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field {
    pub path: Run<Name>,
    pub value: ExprId,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PatternField {
    pub name: Name,
    pub pattern: PatternId,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tree {
    exprs: Vec<Expr>,
    patterns: Vec<Pattern>,
    expr_runs: Vec<ExprId>,
    pattern_runs: Vec<PatternId>,
    names: Vec<Name>,
    texts: Vec<Span>,
    parts: Vec<StringPart>,
    fields: Vec<Field>,
    pattern_fields: Vec<PatternField>,
    arms: Vec<Arm>,
    guarded: Vec<Guarded>,
    statements: Vec<Statement>,
    types: Vec<Type>,
    type_runs: Vec<TypeId>,
    constructors: Vec<ConstructorDecl>,
    type_fields: Vec<TypeField>,
    constraints: Vec<Constraint>,
    methods: Vec<MethodItem>,
    header_fields: Vec<HeaderField>,
    dependencies: Vec<Dependency>,
    exposures: Vec<Exposure>,
    exports: Vec<Export>,
    /// Sorted start offsets of the expressions the parser may reject, so
    /// that a clause containing none of them is not walked.
    suspects: Vec<u32>,
}

pub trait Pooled: Copy + Sized {
    #[doc(hidden)]
    fn pool(tree: &Tree) -> &Vec<Self>;
    #[doc(hidden)]
    fn pool_mut(tree: &mut Tree) -> &mut Vec<Self>;
}

macro_rules! pooled {
    ($($ty:ty => $field:ident),* $(,)?) => {$(
        impl Pooled for $ty {
            fn pool(tree: &Tree) -> &Vec<Self> {
                &tree.$field
            }
            fn pool_mut(tree: &mut Tree) -> &mut Vec<Self> {
                &mut tree.$field
            }
        }
    )*};
}

pooled! {
    ExprId => expr_runs,
    PatternId => pattern_runs,
    Name => names,
    Span => texts,
    StringPart => parts,
    Field => fields,
    PatternField => pattern_fields,
    Arm => arms,
    Guarded => guarded,
    Statement => statements,
    TypeId => type_runs,
    ConstructorDecl => constructors,
    TypeField => type_fields,
    Constraint => constraints,
    MethodItem => methods,
    HeaderField => header_fields,
    Dependency => dependencies,
    Exposure => exposures,
    Export => exports,
}

fn place(len: usize) -> u32 {
    u32::try_from(len).expect("an AST node count must fit in a u32")
}

fn index(at: u32) -> usize {
    usize::try_from(at).expect("u32 fits usize")
}

impl Tree {
    pub(crate) fn add(&mut self, expr: Expr) -> ExprId {
        let id = ExprId(place(self.exprs.len()));
        self.exprs.push(expr);
        id
    }

    /// The parser may reject a pattern form left in an expression, a
    /// `return`, arms, a test's `&` or `|`, or a block that discards a value.
    fn is_suspect(&self, kind: ExprKind) -> bool {
        match kind {
            ExprKind::Wild
            | ExprKind::Equal(_)
            | ExprKind::Range { .. }
            | ExprKind::Arms(_)
            | ExprKind::Match(..)
            | ExprKind::Return(_)
            | ExprKind::Binary {
                op: BinaryOp::And | BinaryOp::Or,
                ..
            } => true,
            // A value before the last line must be an effect.
            ExprKind::Block(lines) => {
                let lines = &self[lines];
                lines.iter().any(|line| line.is_early_return())
                    || lines.split_last().is_some_and(|(_, before)| {
                        before
                            .iter()
                            .any(|line| matches!(line, Statement::Value(_)))
                    })
            }
            _ => false,
        }
    }

    pub(crate) fn find_suspects(&mut self) {
        let suspects = self
            .exprs
            .iter()
            .filter(|expr| self.is_suspect(expr.kind))
            .map(|expr| expr.span.start)
            .collect();
        self.suspects = suspects;
        self.suspects.sort_unstable();
    }

    pub(crate) fn has_suspect_within(&self, span: Span) -> bool {
        let at = self.suspects.partition_point(|&start| start < span.start);
        self.suspects.get(at).is_some_and(|&start| start < span.end)
    }

    /// The branches in the order they are tried.
    pub fn branches(&self, results: Results) -> impl Iterator<Item = Branch> {
        let guarded = self[results.guarded].iter().map(|guarded| Branch {
            guard: Some(guarded.condition),
            result: guarded.result,
        });
        let otherwise = results.otherwise.map(|result| Branch {
            guard: None,
            result,
        });
        guarded.chain(otherwise)
    }

    #[must_use]
    pub fn bare(&self, mut id: ExprId) -> ExprId {
        while let ExprKind::Paren(inner) = self[id].kind {
            id = inner;
        }
        id
    }

    #[must_use]
    pub fn bare_pattern(&self, mut id: PatternId) -> PatternId {
        while let Pattern::Paren { pattern, .. } = self[id] {
            id = pattern;
        }
        id
    }

    /// Whether a line may discard this value: an effect call, with or without
    /// `?`, or a `dbg` call, which writes its output under `--debug`.
    #[must_use]
    pub fn is_effect_call(&self, value: ExprId, source: &str) -> bool {
        let mut called = self.bare(value);
        while let ExprKind::Try(tried) = self[called].kind {
            called = self.bare(tried);
        }
        match self[called].kind {
            ExprKind::Call(head, _) => matches!(self[self.bare(head)].kind, ExprKind::Name(name)
                if name.is_effect(source) || name.text(source) == "dbg"),
            ExprKind::Method { name, .. } => name.is_effect(source),
            _ => false,
        }
    }

    /// Whether a value on a line of its own continues with `{}` rather than
    /// being evaluated for its effect.
    #[must_use]
    pub fn is_unit_valued(&self, value: ExprId) -> bool {
        match self[self.bare(value)].kind {
            ExprKind::Match(..) => true,
            ExprKind::If { yes, no, .. } => self.is_unit_branch(yes) && self.is_unit_branch(no),
            _ => false,
        }
    }

    fn is_unit_branch(&self, branch: ExprId) -> bool {
        let branch = self.bare(branch);
        match self[branch].kind {
            ExprKind::Record(fields) => fields.is_empty(),
            ExprKind::Return(_) => true,
            ExprKind::Block(lines) => {
                let lines = &self[lines];
                if lines.iter().any(|line| line.is_early_return()) {
                    return false;
                }
                match lines.last() {
                    Some(&Statement::Value(result)) => self.is_unit_branch(result),
                    _ => true,
                }
            }
            _ => self.is_unit_valued(branch),
        }
    }

    /// Only the parser needs the suspects.
    pub(crate) fn forget_suspects(&mut self) {
        self.suspects = Vec::new();
    }

    pub(crate) fn add_type(&mut self, ty: Type) -> TypeId {
        let id = TypeId(place(self.types.len()));
        self.types.push(ty);
        id
    }

    pub(crate) fn add_pattern(&mut self, pattern: Pattern) -> PatternId {
        let id = PatternId(place(self.patterns.len()));
        self.patterns.push(pattern);
        id
    }

    pub(crate) fn run<T: Pooled>(&mut self, items: &[T]) -> Run<T> {
        let pool = T::pool_mut(self);
        let start = place(pool.len());
        pool.extend_from_slice(items);
        Run {
            start,
            end: place(pool.len()),
            of: PhantomData,
        }
    }

    /// Each element of the run must then be written with [`Self::set`].
    pub(crate) fn reserve<T: Pooled + Default>(&mut self, count: usize) -> Run<T> {
        let pool = T::pool_mut(self);
        let start = place(pool.len());
        pool.resize(pool.len() + count, T::default());
        Run {
            start,
            end: place(pool.len()),
            of: PhantomData,
        }
    }

    pub(crate) fn set<T: Pooled>(&mut self, run: Run<T>, at: usize, item: T) {
        assert!(at < run.len(), "within the run");
        T::pool_mut(self)[index(run.start) + at] = item;
    }

    #[must_use]
    pub fn get<T: Pooled>(&self, run: Run<T>, at: usize) -> T {
        self[run][at]
    }

    /// Visits each expression directly inside `id`, in the order written.
    ///
    /// A walk matches the forms it cares about and passes the rest to this.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm per expression form, so a new form must say what is inside it"
    )]
    ///
    /// # Errors
    ///
    /// Returns the first error `visit` returns.
    pub fn try_for_each_child<E>(
        &self,
        id: ExprId,
        mut visit: impl FnMut(ExprId) -> Result<(), E>,
    ) -> Result<(), E> {
        match self[id].kind {
            ExprKind::Name(_)
            | ExprKind::Number(_)
            | ExprKind::Wild
            | ExprKind::Equal(_)
            | ExprKind::Range { .. } => Ok(()),
            ExprKind::String(parts) => self[parts].iter().try_for_each(|part| match *part {
                StringPart::Text(_) => Ok(()),
                StringPart::Splice(inner, _) => visit(inner),
            }),
            ExprKind::List(elements, rest) => self[elements]
                .iter()
                .copied()
                .chain(rest)
                .try_for_each(visit),
            ExprKind::Ending(front, last) => {
                visit(front)?;
                self[last].iter().copied().try_for_each(visit)
            }
            ExprKind::Record(fields) => {
                self[fields].iter().try_for_each(|field| visit(field.value))
            }
            ExprKind::Update(fields, base) => {
                self[fields]
                    .iter()
                    .try_for_each(|field| visit(field.value))?;
                visit(base)
            }
            ExprKind::Tuple(members) => self[members].iter().copied().try_for_each(visit),
            ExprKind::Lambda(_, inner)
            | ExprKind::Paren(inner)
            | ExprKind::Section(inner)
            | ExprKind::Member(inner, _)
            | ExprKind::Unary(_, inner)
            | ExprKind::Try(inner)
            | ExprKind::Return(inner)
            | ExprKind::Is(inner, _)
            | ExprKind::Spread(inner) => visit(inner),
            ExprKind::Call(head, arguments)
            | ExprKind::Method {
                receiver: head,
                arguments,
                ..
            } => {
                visit(head)?;
                self[arguments].iter().copied().try_for_each(visit)
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Build {
                function: left,
                record: right,
            } => {
                visit(left)?;
                visit(right)
            }
            ExprKind::If { condition, yes, no } => {
                visit(condition)?;
                visit(yes)?;
                visit(no)
            }
            ExprKind::Match(value, arms) => {
                visit(value)?;
                self[arms]
                    .iter()
                    .flat_map(|arm| self.branches(arm.results))
                    .flat_map(Branch::exprs)
                    .try_for_each(visit)
            }
            ExprKind::Arms(arms) => self[arms]
                .iter()
                .flat_map(|arm| self.branches(arm.results))
                .flat_map(Branch::exprs)
                .try_for_each(visit),
            ExprKind::Block(lines) => self[lines]
                .iter()
                .flat_map(|line| line.exprs())
                .try_for_each(visit),
        }
    }
}

impl Tree {
    pub fn for_each_child(&self, id: ExprId, mut visit: impl FnMut(ExprId)) {
        let _: Result<(), std::convert::Infallible> = self.try_for_each_child(id, |child| {
            visit(child);
            Ok(())
        });
    }

    /// Visits each pattern directly inside `id`, in the order written.
    ///
    /// # Errors
    ///
    /// Returns the first error `visit` returns.
    pub fn try_for_each_subpattern<E>(
        &self,
        id: PatternId,
        mut visit: impl FnMut(PatternId) -> Result<(), E>,
    ) -> Result<(), E> {
        match self[id] {
            Pattern::Constructor { fields: parts, .. }
            | Pattern::Tuple { members: parts, .. }
            | Pattern::Or {
                alternatives: parts,
                ..
            } => self[parts].iter().copied().try_for_each(visit),
            Pattern::List { elements, rest, .. } => self[elements]
                .iter()
                .copied()
                .chain(rest)
                .try_for_each(visit),
            Pattern::Ending { front, last, .. } => {
                visit(front)?;
                self[last].iter().copied().try_for_each(visit)
            }
            Pattern::Record { fields, .. } => self[fields]
                .iter()
                .try_for_each(|field| visit(field.pattern)),
            Pattern::As { pattern, .. } | Pattern::Paren { pattern, .. } => visit(pattern),
            Pattern::Wild(_)
            | Pattern::Equal { .. }
            | Pattern::Bind(_)
            | Pattern::Number { .. }
            | Pattern::Range { .. }
            | Pattern::String { .. } => Ok(()),
        }
    }

    pub fn for_each_subpattern(&self, id: PatternId, mut visit: impl FnMut(PatternId)) {
        let _: Result<(), std::convert::Infallible> = self.try_for_each_subpattern(id, |part| {
            visit(part);
            Ok(())
        });
    }
}

impl Index<ExprId> for Tree {
    type Output = Expr;
    fn index(&self, id: ExprId) -> &Expr {
        &self.exprs[index(id.0)]
    }
}

impl Index<TypeId> for Tree {
    type Output = Type;
    fn index(&self, id: TypeId) -> &Type {
        &self.types[index(id.0)]
    }
}

impl Index<PatternId> for Tree {
    type Output = Pattern;
    fn index(&self, id: PatternId) -> &Pattern {
        &self.patterns[index(id.0)]
    }
}

impl<T: Pooled> Index<Run<T>> for Tree {
    type Output = [T];
    fn index(&self, run: Run<T>) -> &[T] {
        &T::pool(self)[index(run.start)..index(run.end)]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pattern {
    Wild(Span),
    Bind(Name),
    Constructor {
        span: Span,
        /// Present for a qualified `Type.Ctor`.
        qualifier: Option<Name>,
        name: Name,
        fields: Run<PatternId>,
    },
    Number {
        span: Span,
        numeral: Numeral,
        negative: bool,
    },
    /// Either end of `lo..hi` may be `_`, which makes that side open.
    Range {
        span: Span,
        start: Option<Bound>,
        end: Option<Bound>,
    },
    List {
        span: Span,
        elements: Run<PatternId>,
        rest: Option<PatternId>,
    },
    /// `*front, a, b` matches a list ending in `a` and `b`, and `front`
    /// matches what comes before them.
    Ending {
        span: Span,
        front: PatternId,
        last: Run<PatternId>,
    },
    /// With `*`, as in `{x, *}`, the fields not named are ignored.
    Record {
        span: Span,
        fields: Run<PatternField>,
        open: bool,
    },
    Tuple {
        span: Span,
        members: Run<PatternId>,
    },
    /// A string pattern has no splice and matches by equality.
    String {
        span: Span,
        parts: Run<Span>,
    },
    /// `==name` matches a value equal to `name` by its type's `equals`.
    Equal {
        span: Span,
        name: Name,
    },
    As {
        span: Span,
        name: Name,
        pattern: PatternId,
    },
    /// Each alternative binds the same names, and only a clause's parameters
    /// may contain an `A | B` pattern.
    Or {
        span: Span,
        alternatives: Run<PatternId>,
    },
    Paren {
        span: Span,
        pattern: PatternId,
    },
}

impl Pattern {
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Wild(span)
            | Self::Bind(Name(span))
            | Self::Constructor { span, .. }
            | Self::Number { span, .. }
            | Self::Range { span, .. }
            | Self::List { span, .. }
            | Self::Ending { span, .. }
            | Self::Record { span, .. }
            | Self::Tuple { span, .. }
            | Self::String { span, .. }
            | Self::As { span, .. }
            | Self::Equal { span, .. }
            | Self::Or { span, .. }
            | Self::Paren { span, .. } => *span,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Expr {
    pub span: Span,
    pub kind: ExprKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Name(Name),
    Number(Numeral),
    String(Run<StringPart>),
    List(Run<ExprId>, Option<ExprId>),
    /// A field is parsed as a path, as in an update, and is rejected once
    /// the path is seen to need a base.
    Record(Run<Field>),
    /// A field may be a path, as in `{a.b: e, *base}`, which replaces a
    /// field of a field.
    Update(Run<Field>, ExprId),
    /// A tuple has two or more members.
    Tuple(Run<ExprId>),
    Lambda(Run<PatternId>, ExprId),
    Call(ExprId, Run<ExprId>),
    /// `f.{a: x, b: y}` pairs the record's fields with `f`, a field at a
    /// time in the order written.
    Build {
        function: ExprId,
        record: ExprId,
    },
    Member(ExprId, Name),
    Method {
        receiver: ExprId,
        name: Name,
        arguments: Run<ExprId>,
    },
    Unary(UnaryOp, ExprId),
    Binary {
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
    },
    /// `value?` evaluates to the `Ok`'s value, or returns the `Err` at once.
    Try(ExprId),
    /// Only the branch the condition chooses is evaluated.
    If {
        condition: ExprId,
        yes: ExprId,
        no: ExprId,
    },
    /// `value is pattern` binds the pattern's names where the match is
    /// known to have succeeded.
    Is(ExprId, PatternId),
    /// The first arm whose pattern matches and whose guard holds gives the
    /// result, and its body sees what both bind.
    Match(ExprId, Run<Arm>),
    /// Arms are parsed before an `is` consumes them, and the parser rejects
    /// them wherever no `is` does.
    Arms(Run<Arm>),
    /// `return value` returns from the clause or lambda, and may appear only
    /// in an `else return` or `if … return` line.
    Return(ExprId),
    /// Its names are visible only to its later lines, and its last line is
    /// its result when that line is a value.
    Block(Run<Statement>),
    Paren(ExprId),
    /// `.trim().len()` as an argument reads members of a one-parameter
    /// lambda's argument, starting from an [`ExprKind::Name`] spelled by the
    /// dot itself, which no written name can be.
    Section(ExprId),
    /// `_`, or a rest with nothing after its `*`, is parsed as an expression
    /// until its line shows it is a pattern; the parser rejects it anywhere
    /// else, so it never appears in the parser's output.
    Wild,
    /// `==name` is a pattern form only, as `Wild` is.
    Equal(Name),
    /// `1..9` or `_..-1` is a pattern form only, as `Wild` is, and an end
    /// written `_` is open.
    Range {
        start: Option<Bound>,
        end: Option<Bound>,
    },
    /// `*front, a, b` is a list's rest followed by its last elements: a
    /// pattern matches the list's end, and a value appends them to `front`.
    Ending(ExprId, Run<ExprId>),
    /// `*list` among a built list's last elements copies another list; a
    /// pattern rejects it, as it has one rest.
    Spread(ExprId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringPart {
    /// Escapes are not decoded, so parsing a large source does not allocate
    /// a second copy of every string.
    Text(Span),
    Splice(ExprId, Option<Width>),
}

/// A splice's `:<12` or `:>7` pads its text with spaces to at least
/// `columns` characters, on the side opposite `align`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Width {
    pub align: Align,
    pub columns: Numeral,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Align {
    Left,
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Negate,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Or,
    Xor,
    And,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    ShiftLeft,
    ShiftRight,
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
}
