//! Syntax retained by the Ori-compatible frontend.
//!
//! Parsed modules own a source identity, while names and literals retain
//! compact byte ranges into that source. Resolution replaces these ranges with
//! interned symbols; the parser does not allocate a string for every name.
//!
//! A module's expressions and patterns are not each allocated: they are held
//! in its [`Tree`], one vector of each kind of node, and name one another by
//! their place in it, [`ExprId`] and [`PatternId`]. What holds several, a
//! call's arguments or a block's lines, holds a [`Run`] of them, a stretch
//! of one vector, so a node is a small value copied freely, and the whole
//! tree is built and dropped a vector at a time.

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
    /// The span from byte `start` to byte `end`.
    ///
    /// # Panics
    ///
    /// Panics where either is past 4 GiB.
    #[must_use]
    pub fn new(start: usize, end: usize) -> Self {
        Self {
            start: u32::try_from(start).expect("source is smaller than 4 GiB"),
            end: u32::try_from(end).expect("source is smaller than 4 GiB"),
        }
    }

    /// Return the source text covered by this span.
    ///
    /// # Panics
    ///
    /// Panics when the span did not come from `source`.
    #[must_use]
    pub fn text(self, source: &str) -> &str {
        let start = usize::try_from(self.start).expect("u32 fits usize");
        let end = usize::try_from(self.end).expect("u32 fits usize");
        &source[start..end]
    }

    /// From this span's start to `end`'s end.
    #[must_use]
    pub const fn through(self, end: Self) -> Self {
        Self {
            start: self.start,
            end: end.end,
        }
    }
}

/// A name written in the source.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Name(pub Span);

impl Name {
    /// Whether this name is written with a `!`, an effect's.
    #[must_use]
    pub fn is_effect(self, source: &str) -> bool {
        self.0.end > self.0.start && source.as_bytes()[index(self.0.end) - 1] == b'!'
    }

    /// Whether this name is capitalised, a type's or a constructor's.
    #[must_use]
    pub fn is_capitalised(self, source: &str) -> bool {
        source
            .as_bytes()
            .get(index(self.0.start))
            .is_some_and(u8::is_ascii_uppercase)
            && self.0.end > self.0.start
    }

    /// Return this name's spelling.
    ///
    /// # Panics
    ///
    /// Panics when the name did not come from `source`.
    #[must_use]
    pub fn text(self, source: &str) -> &str {
        self.0.text(source)
    }
}

/// A parsed source file, before name resolution or type checking.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Module {
    pub items: Vec<Item>,
    /// The expressions and patterns its items hold, each kind in one vector.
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
    /// `expect body`: a claim the module makes of its definitions, which
    /// `faun test` runs.
    Expect(Expect),
    /// A line that could not be read, or made no item: where it was
    /// written. Only a lenient parse answers one.
    Error(Span),
}

/// An `expect`: a clause of no parameters answering a `Bool`, named by its
/// `expect` keyword.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Expect {
    pub clause: Clause,
    /// The definition it is an example of, where it is written directly
    /// beneath one: below its last line, or another of its examples, with
    /// no blank line between.
    pub example_of: Option<Example>,
}

/// The definition an `expect` is an example of: a type, a value or a
/// function, or a method, which `owner` holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Example {
    pub owner: Option<Name>,
    pub name: Name,
}

impl Example {
    /// The definition as a caller names it: `trim`, or `Str.trim`.
    #[must_use]
    pub fn text(self, source: &str) -> String {
        let name = self.name.text(source);
        self.owner.map_or_else(
            || name.to_owned(),
            |owner| format!("{}.{name}", owner.text(source)),
        )
    }
}

/// `Name = Type`, or `Name(a) = Type`: a second spelling of a type, which
/// mints nothing. Where it has parameters, each use applies it to as many
/// types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AliasDecl {
    pub span: Span,
    pub name: Name,
    pub params: Run<Name>,
    pub ty: TypeId,
}

/// `Name(a) = where ...`: a name for requirements a `where` clause may
/// apply together, which is no type and mints nothing.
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

/// A package root's header, `package {}`, and its fields.
///
/// `package {faun: "0.1", uses: {md5: "../md5/src/md5"}}` names the
/// language version the package is read by and the packages it depends on.
/// Which names a field may have, and what each holds, the loader decides.
///
/// Whether a package builds a binary is whether its entry defines `main!`,
/// not its header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeaderDecl {
    pub span: Span,
    pub kind: HeaderKind,
    pub fields: Run<HeaderField>,
}

/// `name: "text"` or `name: {…}`, one field of a header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeaderField {
    pub span: Span,
    pub name: Name,
    pub value: HeaderValue,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeaderValue {
    /// A string's text, as written, escapes and all.
    Text(Run<Span>),
    /// Packages, each by the name it is imported as.
    Packages(Run<Dependency>),
}

/// `name: "path"`: the package whose root module is at `path`, a module
/// base relative to the header's file, imported as `name`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dependency {
    pub span: Span,
    pub name: Name,
    /// The path's text, as written, escapes and all.
    pub path: Run<Span>,
}

/// `import foo.bar {Name, Other.*, source: local}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImportDecl {
    pub span: Span,
    pub path: Run<Name>,
    pub exposures: Run<Exposure>,
}

/// `export {Name, Other.*}`.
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

/// `Name(a) : [First, Second(a)].(methods)` or `Name : Repr.(methods)`.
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
    /// Its constructors: a sum's, or none for a wrapper.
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

/// A record type's field: its name and its type.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TypeField {
    pub name: Name,
    pub ty: TypeId,
}

/// A method-block item. Module directives and nested types cannot occur here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MethodItem {
    Signature(SignatureDecl),
    Clause(Clause),
    /// An example of the method above it, written in the block.
    Expect(Expect),
    /// A line that could not be read, or made no method: where it was
    /// written. Only a lenient parse answers one.
    Error(Span),
}

/// A signature such as `add : (Nat, Nat) -> Nat where Hashable(a)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignatureDecl {
    pub span: Span,
    pub name: Name,
    pub parameters: Run<TypeId>,
    pub result: TypeId,
    pub constraints: Run<Constraint>,
}

/// One requirement in a `where` clause.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constraint {
    /// `a.add : (a, a) -> a`, a method every type `a` stands for must have; or
    /// `a.zero : a`, a value it must supply, read as `a.zero`.
    Member {
        span: Span,
        variable: Name,
        member: Name,
        parameters: Run<TypeId>,
        result: TypeId,
    },
    /// `Summable(a)`: a named conjunction of requirements, applied.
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
        result: TypeId,
    },
    /// `[A, B(T)]`, or with `*`, `[A, *]`: a tag row holding at least these
    /// tags, whatever else a caller's holds.
    Variants {
        span: Span,
        constructors: Run<ConstructorDecl>,
        open: bool,
    },
    /// `{x: T}`, or with `*`, `{x: T, *}`: a record with at least these
    /// fields, whatever else a caller's has.
    Record {
        span: Span,
        fields: Run<TypeField>,
        open: bool,
    },
    /// `(A, B)`: a positional product of two or more.
    Tuple { span: Span, members: Run<TypeId> },
    /// `_`: in a function's signature, whatever its clauses make it.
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

/// One `name(patterns) if guard -> body` row. Consecutive rows are grouped later.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Clause {
    pub span: Span,
    pub name: Name,
    pub patterns: Run<PatternId>,
    pub guard: Option<ExprId>,
    /// What follows `->`, or `=` for a value: a block of lines, or one
    /// expression.
    pub body: ExprId,
}

/// `pattern if guard -> body`: one way an `is` with arms goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pattern: PatternId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
}

impl Arm {
    /// Its guard, then its body.
    fn exprs(self) -> impl Iterator<Item = ExprId> {
        self.guard.into_iter().chain([self.body])
    }
}

/// One line of a block, as written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Statement {
    /// A value on a line of its own: the block's answer where it is the
    /// last line, and otherwise asked for what it does.
    Value(ExprId),
    /// `pattern = value`.
    Binding { pattern: PatternId, value: ExprId },
    /// `condition else return value`, written at `span`: where the
    /// condition fails, `early_return` leaves; where it holds, the lines after it
    /// go on, seeing what it bound.
    Else {
        span: Span,
        condition: ExprId,
        early_return: ExprId,
    },
    /// `if condition return value`, written at `span`: where the condition
    /// holds, `early_return` leaves, seeing what it bound; where it fails, the
    /// lines after it go on.
    If {
        span: Span,
        condition: ExprId,
        early_return: ExprId,
    },
}

impl Statement {
    /// The expressions it is written with, in order.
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

    /// Whether it leaves where its condition says: `else return` or
    /// `if … return`.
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

/// A written integer. Its type and magnitude are deliberately not decided by
/// parsing; `span` retains every digit and radix marker for later elaboration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Numeral {
    pub span: Span,
    pub kind: NumeralKind,
}

/// One end of a range: a numeral, negated or not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    pub numeral: Numeral,
    pub negative: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumeralKind {
    Number,
    Character,
    /// `1.5` or `1.0e-12`: digits either side of a point, a float's.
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

/// An expression's place in its module's [`Tree`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ExprId(u32);

/// A type's place in its module's [`Tree`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct TypeId(u32);

/// A pattern's place in its module's [`Tree`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PatternId(u32);

/// A stretch of one of a [`Tree`]'s vectors: the `T`s some node holds, in
/// the order they are written.
pub struct Run<T> {
    start: u32,
    end: u32,
    of: PhantomData<fn() -> T>,
}

impl<T> Run<T> {
    /// A run of nothing.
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

/// A record expression's field: a name, or a path of them, and its value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field {
    pub path: Run<Name>,
    pub value: ExprId,
}

/// A record pattern's field: its name, and the pattern its value matches.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PatternField {
    pub name: Name,
    pub pattern: PatternId,
}

/// Every expression and pattern of a module, and what they hold several
/// of, each kind in a vector of its own.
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
    /// Where each expression the parser may refuse in a clause begins, in
    /// order: a clause holding none of them is not walked to look for them.
    suspects: Vec<u32>,
}

/// What a [`Tree`] holds runs of, each in a vector of its own.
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

/// Where the next node of a vector `len` long goes.
fn place(len: usize) -> u32 {
    u32::try_from(len).expect("a tree holds fewer than 4 billion of each node")
}

/// A place in one of a tree's vectors, as an index.
fn index(at: u32) -> usize {
    usize::try_from(at).expect("u32 fits usize")
}

impl Tree {
    /// Hold `expr`, and say where.
    pub(crate) fn add(&mut self, expr: Expr) -> ExprId {
        let id = ExprId(place(self.exprs.len()));
        self.exprs.push(expr);
        id
    }

    /// Whether the parser may refuse an expression of `kind` where it
    /// stands in a clause: a pattern's form left in an expression, a leave,
    /// arms, a test's `&` or `|`, or a block throwing a value away.
    fn is_suspect(&self, kind: ExprKind) -> bool {
        match kind {
            ExprKind::Wild
            | ExprKind::Equal(_)
            | ExprKind::Range { .. }
            | ExprKind::Ending(..)
            | ExprKind::Arms(_)
            | ExprKind::Match(..)
            | ExprKind::Return(_)
            | ExprKind::Binary {
                op: BinaryOp::And | BinaryOp::Or,
                ..
            } => true,
            // A leaving line, or a value before the last line, which must
            // be an effect.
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

    /// Note where each expression the parser may refuse begins, in order,
    /// for [`Self::has_suspect_within`].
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

    /// Whether an expression the parser may refuse begins within `span`.
    pub(crate) fn has_suspect_within(&self, span: Span) -> bool {
        let at = self.suspects.partition_point(|&start| start < span.start);
        self.suspects.get(at).is_some_and(|&start| start < span.end)
    }

    /// The expression `id` holds in parentheses, however many: `id` itself
    /// where it is not parenthesized.
    #[must_use]
    pub fn bare(&self, mut id: ExprId) -> ExprId {
        while let ExprKind::Paren(inner) = self[id].kind {
            id = inner;
        }
        id
    }

    /// The pattern `id` holds in parentheses, however many.
    #[must_use]
    pub fn bare_pattern(&self, mut id: PatternId) -> PatternId {
        while let Pattern::Paren { pattern, .. } = self[id] {
            id = pattern;
        }
        id
    }

    /// Whether a value on a line of its own goes on with nothing, rather
    /// than being asked for what it does: arms, or an `if` whose branches
    /// each answer `{}`, as a block of bindings does.
    #[must_use]
    pub fn is_unit_valued(&self, value: ExprId) -> bool {
        match self[self.bare(value)].kind {
            ExprKind::Match(..) => true,
            ExprKind::If { yes, no, .. } => self.is_unit_branch(yes) && self.is_unit_branch(no),
            _ => false,
        }
    }

    /// Whether a branch answers `{}`: written so, or a block whose answer
    /// is, or that ends in no value at all.
    fn is_unit_branch(&self, branch: ExprId) -> bool {
        let branch = self.bare(branch);
        match self[branch].kind {
            ExprKind::Record(fields) => fields.is_empty(),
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

    /// Let go of what only the parser asks.
    pub(crate) fn forget_suspects(&mut self) {
        self.suspects = Vec::new();
    }

    /// Hold `ty`, and say where.
    pub(crate) fn add_type(&mut self, ty: Type) -> TypeId {
        let id = TypeId(place(self.types.len()));
        self.types.push(ty);
        id
    }

    /// Hold `pattern`, and say where.
    pub(crate) fn add_pattern(&mut self, pattern: Pattern) -> PatternId {
        let id = PatternId(place(self.patterns.len()));
        self.patterns.push(pattern);
        id
    }

    /// Hold `items` as one run.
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

    /// Hold a run of `count`, each to be written in place with
    /// [`Self::set`].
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

    /// Write the `at`th of `run`.
    pub(crate) fn set<T: Pooled>(&mut self, run: Run<T>, at: usize, item: T) {
        assert!(at < run.len(), "within the run");
        T::pool_mut(self)[index(run.start) + at] = item;
    }

    /// The `at`th of `run`.
    #[must_use]
    pub fn get<T: Pooled>(&self, run: Run<T>, at: usize) -> T {
        self[run][at]
    }

    /// Visit each expression directly inside `id`, in the order written,
    /// stopping at the first `visit` refuses. A walk matches the forms it
    /// has something to say of and leaves the rest to this.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm per expression form, so a new form must say what is inside it"
    )]
    ///
    /// # Errors
    ///
    /// The first refusal `visit` answers.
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
            | ExprKind::Is(inner, _) => visit(inner),
            ExprKind::Call(head, arguments)
            | ExprKind::Method {
                receiver: head,
                arguments,
                ..
            } => {
                visit(head)?;
                self[arguments].iter().copied().try_for_each(visit)
            }
            ExprKind::Binary { left, right, .. } => {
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
                    .flat_map(|arm| arm.exprs())
                    .try_for_each(visit)
            }
            ExprKind::Arms(arms) => self[arms]
                .iter()
                .flat_map(|arm| arm.exprs())
                .try_for_each(visit),
            ExprKind::Block(lines) => self[lines]
                .iter()
                .flat_map(|line| line.exprs())
                .try_for_each(visit),
        }
    }
}

impl Tree {
    /// Visit each expression directly inside `id`, in the order written.
    pub fn for_each_child(&self, id: ExprId, mut visit: impl FnMut(ExprId)) {
        let _: Result<(), std::convert::Infallible> = self.try_for_each_child(id, |child| {
            visit(child);
            Ok(())
        });
    }

    /// Visit each pattern directly inside `id`, in the order written,
    /// stopping at the first `visit` refuses.
    ///
    /// # Errors
    ///
    /// The first refusal `visit` answers.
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

    /// Visit each pattern directly inside `id`, in the order written.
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
        /// The type a qualified `Type.Ctor` names its constructor through.
        qualifier: Option<Name>,
        name: Name,
        fields: Run<PatternId>,
    },
    Number {
        span: Span,
        numeral: Numeral,
        negative: bool,
    },
    /// `lo..hi`, either end `_` to leave that side open.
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
    /// A list's rest with elements after it, `*front, a, b`: a list ending
    /// in `a` and `b`, what comes before them matched by `front`.
    Ending {
        span: Span,
        front: PatternId,
        last: Run<PatternId>,
    },
    /// `{x}`, or with `*`, `{x, *}`: naming some fields and ignoring the rest.
    Record {
        span: Span,
        fields: Run<PatternField>,
        open: bool,
    },
    Tuple {
        span: Span,
        members: Run<PatternId>,
    },
    /// `"get"`: a string with no splice, matched by equality.
    String {
        span: Span,
        parts: Run<Span>,
    },
    /// `==name`: a value equal, by its type's `equals`, to `name`.
    Equal {
        span: Span,
        name: Name,
    },
    /// `name is pattern`: the whole value named, and taken apart.
    As {
        span: Span,
        name: Name,
        pattern: PatternId,
    },
    /// `A | B`: either alternative, each binding the same names. Only a
    /// clause's parameters take one.
    Or {
        span: Span,
        alternatives: Run<PatternId>,
    },
    /// `(pattern)`: one pattern grouped.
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
    /// `{x: e}`. A field is read as a path, as an update's is, and
    /// refused once a path is seen to need a base.
    Record(Run<Field>),
    /// `{x: e, *base}`: `base` with the fields named replaced. A field
    /// may be a path, `{a.b: e, *base}`, replacing a field of a field.
    Update(Run<Field>, ExprId),
    /// `(a, b)`: a positional product of two or more.
    Tuple(Run<ExprId>),
    Lambda(Run<PatternId>, ExprId),
    Call(ExprId, Run<ExprId>),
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
    /// `value?`: an `Ok`'s value, or the `Err` answered at once.
    Try(ExprId),
    /// `if condition then yes else no`: only the branch the condition
    /// chooses is worked out.
    If {
        condition: ExprId,
        yes: ExprId,
        no: ExprId,
    },
    /// `value is pattern`: whether it matches, binding the pattern's names
    /// where it is known to have.
    Is(ExprId, PatternId),
    /// `value is ( arms )`: the first arm whose pattern matches and whose
    /// guard holds answers, what both bind seen by its body.
    Match(ExprId, Run<Arm>),
    /// `( pattern -> value` … `)`: arms, read before an `is` takes them,
    /// and refused by the parser wherever no `is` does.
    Arms(Run<Arm>),
    /// `return value`: the answer of the clause or lambda, which stands
    /// only where a line's `else` leaves.
    Return(ExprId),
    /// `(x = f(y)` … `x + 1)`: lines in parentheses, the last its answer
    /// where it is a value. Its names are seen by its later lines alone.
    Block(Run<Statement>),
    /// `(value)`: one value grouped.
    Paren(ExprId),
    /// `.name…`, a call's argument reading members from the argument a
    /// lambda of one parameter is handed: `.trim().len()`. The chain's
    /// first receiver is a [`ExprKind::Name`] spelled by the dot itself,
    /// which no name written can be.
    Section(ExprId),
    /// `_`, or a rest with nothing after its `*`: read as an expression
    /// before its line says it is a pattern, and refused by the parser
    /// wherever it is not one, so it never leaves the parser.
    Wild,
    /// `==name`: as `Wild`, a pattern's alone, matching a value equal to
    /// `name`.
    Equal(Name),
    /// `1..9`, or `_..-1`: as `Wild`, a pattern's alone, which never leaves
    /// the parser. An end written `_` is open.
    Range {
        start: Option<Bound>,
        end: Option<Bound>,
    },
    /// `*front, a, b` as a list's rest: a list ending in `a` and `b`, what
    /// comes before them `front`. As `Wild`, a pattern's alone.
    Ending(ExprId, Run<ExprId>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringPart {
    /// Raw source text, including any written escapes. Decoding is explicit so
    /// parsing a large source does not allocate a second copy of every string.
    Text(Span),
    /// `${value}`, or `${value:>7}` with its text padded to a width.
    Splice(ExprId, Option<Width>),
}

/// A splice's `:<12` or `:>7`: its text padded with spaces to at
/// least `columns` characters, on the side `align` leaves free.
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
