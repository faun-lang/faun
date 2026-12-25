//! The items of a file, such as imports, types and functions.

use super::{Constraint, Name, PatternId, Results, Run, Span, TypeId, WrittenArrow};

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
    /// `faun test` runs each `expect`, a clause with no parameters that
    /// returns a `Bool`.
    Expect(Clause),
    /// Only a lenient parse returns this.
    Error(Span),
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

/// Module directives and nested types cannot occur in a method block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MethodItem {
    Signature(SignatureDecl),
    Clause(Clause),
    Expect(Clause),
    /// Only a lenient parse returns this.
    Error(Span),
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

/// Consecutive clauses are grouped later.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Clause {
    pub span: Span,
    pub name: Name,
    pub patterns: Run<PatternId>,
    pub results: Results,
}
