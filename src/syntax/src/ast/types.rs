//! Types and the constraints of a `where`.

use super::{ConstructorDecl, Name, Run, Span, TypeId};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TypeField {
    pub name: Name,
    pub ty: TypeId,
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

/// `(Nat, Nat) -> Nat`, or only `Nat`, which has no parameters and no arrow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignatureType {
    pub parameters: Run<TypeId>,
    pub arrow: Option<WrittenArrow>,
    pub result: TypeId,
}

impl SignatureType {
    /// Returns [`Arrow::Pure`] if no arrow is written.
    #[must_use]
    pub fn arrow(&self) -> Arrow {
        self.arrow.map_or(Arrow::Pure, |written| written.arrow)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrittenArrow {
    pub span: Span,
    pub arrow: Arrow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constraint {
    /// `a.add : (a, a) -> a` requires a method of every type `a` can be, and
    /// `a.zero : a` requires a value, read as `a.zero`.
    Member {
        span: Span,
        variable: Name,
        member: Name,
        ty: SignatureType,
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
