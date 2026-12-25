//! The items of a file, such as imports, types and functions.

use super::{Constraint, Name, PatternId, Results, Run, SignatureType, Span, TypeId};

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
    /// `expect f(1) == 2`, as a clause without parameters that returns the
    /// `Bool`.
    Expect(Clause),
    /// A line that couldn't be parsed.
    Error(Span),
}

/// `Pair(a) = (a, a)`, another name for a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AliasDecl {
    pub span: Span,
    pub name: Name,
    pub params: Run<Name>,
    pub ty: TypeId,
}

/// `Number(a) = where a.add : (a, a) -> a & a.zero : a`, a name for constraints
/// that a signature can then require with `where Number(a)`.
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

/// `package {…}`, which only the root file of a package has. The frontend
/// checks its fields when it loads the package.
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
    /// The text of a string, in which an escape such as `\n` is still two
    /// characters.
    Text(Run<Span>),
    Packages(Run<Dependency>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dependency {
    pub span: Span,
    pub name: Name,
    /// `"../json"`, a path from this file's folder without the `.fn`, or
    /// `"https://…"`. Its escapes aren't decoded.
    pub path: Run<Span>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImportDecl {
    pub span: Span,
    pub path: Run<Name>,
    pub imported: Imported,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Imported {
    /// `import a.b`, which is then used as `b.f(x)`.
    Module,
    /// `import a.b {f, g}`.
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
    /// `Shape : [Circle(Nat), Square(Nat)]`.
    Sum(Run<ConstructorDecl>),
    /// `Age : Nat`.
    Wrapper(TypeId),
}

impl DataDecl {
    /// Returns an empty run for a wrapper.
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

/// A line of the methods of a type, `T : A.(…)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MethodItem {
    Signature(SignatureDecl),
    Clause(Clause),
    Expect(Clause),
    /// A line that couldn't be parsed.
    Error(Span),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignatureDecl {
    pub span: Span,
    pub name: Name,
    pub ty: SignatureType,
    pub constraints: Run<Constraint>,
}

/// `f(0) -> 1`. Clauses of one name that follow each other define one function.
/// `limit = 5` is a clause without patterns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Clause {
    pub span: Span,
    pub name: Name,
    pub patterns: Run<PatternId>,
    pub results: Results,
}
