//! Patterns, such as the `Ok(x)` of `r is Ok(x)`.

use super::{Name, Numeral, PatternId, Run, Span, Tree};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    pub numeral: Numeral,
    pub negative: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PatternField {
    pub name: Name,
    pub pattern: PatternId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pattern {
    Wild(Span),
    Bind(Name),
    Constructor {
        span: Span,
        /// The `Shape` of `Shape.Circle(r)`.
        qualifier: Option<Name>,
        name: Name,
        fields: Run<PatternId>,
    },
    Number {
        span: Span,
        numeral: Numeral,
        negative: bool,
    },
    /// `1..9`. An end is `None` for the `_` of `1.._`.
    Range {
        span: Span,
        start: Option<Bound>,
        end: Option<Bound>,
    },
    /// `[a, b, *rest]`.
    List {
        span: Span,
        elements: Run<PatternId>,
        rest: Option<PatternId>,
    },
    /// The `*front, a, b` of `[x, *front, a, b]`. It is the rest of a
    /// [`Self::List`].
    Ending {
        span: Span,
        front: PatternId,
        last: Run<PatternId>,
    },
    /// `{x, y: 0}`. It is open with a `*`, as in `{x, *}`, which ignores the
    /// other fields.
    Record {
        span: Span,
        fields: Run<PatternField>,
        open: bool,
    },
    Tuple {
        span: Span,
        members: Run<PatternId>,
    },
    /// `"text"`, without interpolations.
    String {
        span: Span,
        parts: Run<Span>,
    },
    /// `==name`, which matches a value that is equal to `name`.
    Equal {
        span: Span,
        name: Name,
    },
    /// `all is Some(n)`, which also binds the whole value to `all`.
    As {
        span: Span,
        name: Name,
        pattern: PatternId,
    },
    /// `A | B`, as in `x is (A | B)`. Its alternatives must bind the same
    /// names, which the frontend checks.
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

impl Tree {
    #[must_use]
    pub fn bare_pattern(&self, mut id: PatternId) -> PatternId {
        while let Pattern::Paren { pattern, .. } = self[id] {
            id = pattern;
        }
        id
    }
}
