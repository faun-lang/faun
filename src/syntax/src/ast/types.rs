//! Types and the constraints of a `where`.

use super::{ConstructorDecl, Name, Run, Span, TypeId};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TypeField {
    pub name: Name,
    pub ty: TypeId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Arrow {
    /// `->`.
    Pure,
    /// `=>`, of a function that can have effects.
    Effect,
}

impl Arrow {
    /// Returns the arrow in the type of a function with this name.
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
    /// `a.add : (a, a) -> a`: the type that replaces `a` must have a method
    /// `add`. `a.zero : a` requires a value.
    Member {
        span: Span,
        variable: Name,
        member: Name,
        ty: SignatureType,
    },
    /// `Number(a)`, a [`ConstraintAliasDecl`](super::ConstraintAliasDecl).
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
    /// `[A, B(Nat)]`. It is open with a `*`, as in `[A, *]`, which also
    /// contains other tags.
    Variants {
        span: Span,
        constructors: Run<ConstructorDecl>,
        open: bool,
    },
    /// `{x: Nat}`. It is open with a `*`, as in `{x: Nat, *}`, which also has
    /// other fields.
    Record {
        span: Span,
        fields: Run<TypeField>,
        open: bool,
    },
    /// `(Nat, Str)`, with at least two members.
    Tuple { span: Span, members: Run<TypeId> },
    /// The `_` of `f : Nat -> _`, whose type is inferred.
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
