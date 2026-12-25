//! Expressions, and the clauses, arms and lines that contain them.

use super::{Bound, ExprId, Name, PatternId, Run, Span, Tree};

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field {
    pub path: Run<Name>,
    pub value: ExprId,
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
    /// `value?` evaluates to the `Ok`'s value, or returns the `Error` at once.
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
    Interpolation(ExprId),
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

impl Tree {
    #[must_use]
    pub fn bare(&self, mut id: ExprId) -> ExprId {
        while let ExprKind::Paren(inner) = self[id].kind {
            id = inner;
        }
        id
    }

    /// Returns `a`, `b` and `c` for `a | b | c`.
    pub(crate) fn alternatives(&self, mut expr: ExprId) -> Vec<ExprId> {
        let mut operands = Vec::new();
        while let ExprKind::Binary {
            op: BinaryOp::Or,
            left,
            right,
        } = self[expr].kind
        {
            operands.push(right);
            expr = left;
        }
        operands.push(expr);
        operands.reverse();
        operands
    }

    /// Returns the constructor's name if `expr` is one: `Circle` for `Circle`,
    /// `Circle(r)` and `Shape.Circle(r)`.
    pub(crate) fn constructor(&self, expr: ExprId, source: &str) -> Option<Name> {
        match self[self.bare(expr)].kind {
            ExprKind::Name(name) => name.is_capitalised(source).then_some(name),
            ExprKind::Call(head, _) => self.constructor(head, source),
            ExprKind::Member(ty, name)
            | ExprKind::Method {
                receiver: ty, name, ..
            } => {
                let is_type =
                    matches!(self[ty].kind, ExprKind::Name(ty) if ty.is_capitalised(source));
                (is_type && name.is_capitalised(source)).then_some(name)
            }
            _ => None,
        }
    }

    /// Whether `expr` is the `*` in `[a, *]`. The tree stores it as an
    /// [`ExprKind::Wild`], as it does the `_` in `[a, *_]`.
    pub(crate) fn is_lone_star(&self, expr: ExprId, source: &str) -> bool {
        let Expr { span, kind } = self[expr];
        matches!(kind, ExprKind::Wild) && span.text(source) == "*"
    }
}
