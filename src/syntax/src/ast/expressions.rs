//! Expressions, and the clauses, arms and lines that contain them.

use super::{Bound, ExprId, Name, PatternId, Run, Span, Tree};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pattern: PatternId,
    pub results: Results,
}

/// The results of a clause or an arm, such as `if x > 1 then 2 else 3`. If no
/// condition holds and there is no `else`, the next clause or arm is tried.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Results {
    pub guarded: Run<Guarded>,
    /// The `3` of the `else`, or the only result if there is no condition.
    pub otherwise: Option<ExprId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Guarded {
    pub condition: ExprId,
    pub result: ExprId,
}

/// One of the [`Results`]. The one of the `else` has no guard.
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
    /// The block's result on its last line, and on another line a value with an
    /// effect, such as `print!(x)`.
    Value(ExprId),
    /// `(a, b) = value`.
    Binding { pattern: PatternId, value: ExprId },
    /// `r is Ok(x) else return 0`. The lines below it can use the `x`.
    Else {
        span: Span,
        condition: ExprId,
        /// An [`ExprKind::Return`].
        early_return: ExprId,
    },
    /// `if r is Error(e) return e`. Only the returned value can use the `e`.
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

/// `12`, `0xff`, `1.5` or `'a'`. Its value and type are found later.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Numeral {
    pub span: Span,
    pub kind: NumeralKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumeralKind {
    Number,
    Character,
    /// `1.5` or `1e-4`.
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
    /// `a.b` for the field of `{a.b: 1, *r}`.
    pub path: Run<Name>,
    pub value: ExprId,
    /// Whether `value` is a section such as `.add(1)`, which reads the field's
    /// old value. In place of that value is a [`ExprKind::Name`] whose text is
    /// the first `.`.
    pub reads_old: bool,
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
    /// `[a, b, *rest]`.
    List(Run<ExprId>, Option<ExprId>),
    /// `{x: 1}`. Each path is one name.
    Record(Run<Field>),
    /// `{a.b: 1, *r}`, a copy of `r` with another value for `r.a.b`.
    Update(Run<Field>, ExprId),
    /// `(a, b)`, with at least two members.
    Tuple(Run<ExprId>),
    Lambda(Run<PatternId>, ExprId),
    Call(ExprId, Run<ExprId>),
    /// `f.{a: x, b: y}`, which combines the fields with calls of `f`, in the
    /// order written.
    Build {
        function: ExprId,
        record: ExprId,
    },
    /// `r.x`.
    Member(ExprId, Name),
    /// `xs.map(f)`.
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
    /// `r?`, the `x` of an `Ok(x)`. It returns an `Error` early.
    Try(ExprId),
    If {
        condition: ExprId,
        yes: ExprId,
        no: ExprId,
    },
    /// `r is Ok(x)`, a `Bool`.
    Is(ExprId, PatternId),
    /// `r is (Ok(x) then x, _ then 0)`.
    Match(ExprId, Run<Arm>),
    /// The `(A then 1)` of `x is (A then 1)`, before the parser combines it
    /// with the `x` into a [`Self::Match`]. Without an `is` before it, it is an
    /// error.
    Arms(Run<Arm>),
    /// The `return 0` of a [`Statement::Else`], a [`Statement::If`] or an arm
    /// such as `None return 0`. The parser rejects it elsewhere.
    Return(ExprId),
    /// Lines in parentheses.
    Block(Run<Statement>),
    Paren(ExprId),
    /// The argument `.trim().size()`, short for `|x| x.trim().size()`. In place
    /// of the `x` is a [`Self::Name`] whose text is the first `.`.
    Section(ExprId),
    /// `_`, or a `*` without a name. `(a, _) = p` is read as an expression
    /// first, and becomes a pattern when its block ends. As a value, this and
    /// the next two are errors.
    Wild,
    /// The pattern `==name`.
    Equal(Name),
    /// The pattern `1..9`. An end is `None` for the `_` of `1.._`.
    Range {
        start: Option<Bound>,
        end: Option<Bound>,
    },
    /// The `*front, a, b` of `[x, *front, a, b]`. It is the rest of a
    /// [`Self::List`].
    Ending(ExprId, Run<ExprId>),
    /// The `*ys` of `[*xs, a, *ys]`, in [`Self::Ending`].
    Spread(ExprId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringPart {
    /// Text whose escapes, such as `\n`, are still two characters.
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
    /// Returns `a` for `((a))`.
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
