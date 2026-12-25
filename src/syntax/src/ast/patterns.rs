//! Patterns.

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
    /// A string pattern has no interpolation and matches by equality.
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

impl Tree {
    #[must_use]
    pub fn bare_pattern(&self, mut id: PatternId) -> PatternId {
        while let Pattern::Paren { pattern, .. } = self[id] {
            id = pattern;
        }
        id
    }
}
