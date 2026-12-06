//! Why a type was expected, and how each reason is worded.
//!
//! The code that expects a type passes its [`Cause`], and [`Checker::explain`]
//! adds it to the error. A type that is still unknown can only fail later, so
//! its cause is kept by the expression's place until then.

use super::render::{differ, is_small, show};
use super::unify::INCOMPATIBLE;
use super::{Advised, Checker, Mismatch, ModuleId, ModuleSite, PassError, Symbol, Ty, View, h};
use crate::ast::Span;

#[derive(Clone, Copy, Debug)]
pub(super) enum Cause {
    IfCondition,
    Guard,
    QuestionMark,
    /// A value that `*` copies into a list or a record.
    Copied(Collection),
    /// A match that is a whole line and gives no value.
    StandaloneMatch,
    Argument(Argument),
    /// A value that has the same type, as the other operand has.
    Equal(TypedSpan),
    /// A value that contains the type, as a matched value does.
    Containing(TypedSpan),
    ParameterType(Span),
    Join(usize),
    Field(Field),
    /// Whatever expects the list, tuple or record at this span.
    Within(Span),
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Collection {
    List,
    Record,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct TypedSpan {
    pub(super) span: Span,
    pub(super) ty: Ty,
}

/// A field that has the same type in every value of the constructor.
#[derive(Clone, Copy, Debug)]
pub(super) struct Field {
    pub(super) constructor: Symbol,
    pub(super) at: usize,
    pub(super) ty: Ty,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Argument {
    callee: Callee,
    at: usize,
    count: usize,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Callee {
    pub(super) kind: CalleeKind,
    pub(super) span: Span,
    pub(super) definition: Option<Symbol>,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum CalleeKind {
    Function,
    Method,
    Constructor,
}

impl Callee {
    pub(super) const fn method(span: Span, definition: Option<Symbol>) -> Self {
        Self {
            kind: CalleeKind::Method,
            span,
            definition,
        }
    }

    pub(super) const fn argument(self, at: usize, count: usize) -> Cause {
        Cause::Argument(Argument {
            callee: self,
            at,
            count,
        })
    }

    pub(super) const fn of(head: &h::Expr) -> Self {
        let (kind, definition) = match head.kind {
            h::ExprKind::Global(global) => (CalleeKind::Function, Some(global)),
            h::ExprKind::Constructor(_) => (CalleeKind::Constructor, None),
            _ => (CalleeKind::Function, None),
        };
        Self {
            kind,
            span: head.span,
            definition,
        }
    }
}

impl CalleeKind {
    pub(super) const fn noun(self) -> &'static str {
        match self {
            Self::Function => "function",
            Self::Method => "method",
            Self::Constructor => "constructor",
        }
    }
}

impl Checker<'_> {
    pub(super) fn expect_type(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        actual: &Ty,
        expected: &Ty,
        cause: Cause,
    ) -> Result<(), PassError> {
        self.record_cause(module, expression, actual, cause);
        self.infer.unify(actual, expected).map_err(|reason| {
            let error = self.mismatch_in(module, expression, actual, expected, &reason);
            self.explain(error, module, cause, None)
        })
    }

    /// Keep why `expression` is expected to have a type, if its own is not
    /// known yet.
    pub(super) fn record_cause(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        actual: &Ty,
        cause: Cause,
    ) {
        if self.infer.resolve(actual).flexible() {
            self.set_cause(module, expression, cause);
        }
    }

    pub(super) fn set_cause(&mut self, module: ModuleId, mut expression: &h::Expr, cause: Cause) {
        while let h::ExprKind::Block(body) = &expression.kind {
            expression = &body.result;
        }
        let span = expression.span;
        let outer = match cause {
            Cause::Within(outer) => Some(outer),
            Cause::Join(join) => self.outer_span(join),
            _ => None,
        };
        // Derived code has one span throughout, and would explain itself.
        if outer != Some(span) {
            self.causes.insert(ModuleSite { module, span }, cause);
        }
    }

    pub(super) fn explain_recorded(
        &self,
        error: PassError,
        ModuleSite { module, span }: ModuleSite,
        expected: Option<Ty>,
    ) -> PassError {
        match self.causes.get(&ModuleSite { module, span }) {
            Some(&cause) => self.explain(error, module, cause, expected),
            None => error,
        }
    }

    /// `expected` is the type at fault, if the cause applies to it directly and
    /// not to a value around it.
    pub(super) fn explain(
        &self,
        error: PassError,
        module: ModuleId,
        cause: Cause,
        expected: Option<Ty>,
    ) -> PassError {
        // A help already says what to write, as for a misspelled constructor.
        if !error.advice.help.is_empty() {
            return error;
        }
        match cause {
            Cause::IfCondition => error.note("an `if` condition is a `Bool`"),
            Cause::Guard => error.note("a guard is a `Bool`"),
            Cause::QuestionMark => error.note("`?` takes a `Result`"),
            Cause::Copied(Collection::List) => {
                error.note("`*` in a list copies the elements of another list")
            }
            Cause::Copied(Collection::Record) => {
                error.note("`*` in a record copies the fields of another record")
            }
            Cause::StandaloneMatch => {
                error.note("each arm in a standalone match either returns early or produces `{}`")
            }
            Cause::Argument(Argument { callee, at, count }) => {
                let noun = callee.kind.noun();
                let label = if count == 1 {
                    format!("this {noun} needs another type")
                } else {
                    format!("this {noun} needs another type for argument {}", at + 1)
                };
                self.point_at_callee(error, module, callee, label)
            }
            Cause::Equal(value) => {
                let is_equal = expected.is_none_or(|expected| {
                    self.infer.resolve(value.ty) == self.infer.resolve(expected)
                });
                if is_equal {
                    self.point_at_value(error, module, value)
                } else {
                    error
                }
            }
            Cause::Containing(value) => self.point_at_value(error, module, value),
            Cause::ParameterType(span) => {
                error.also(module, span, "expected because of this parameter type")
            }
            Cause::Field(Field {
                constructor,
                at,
                ty,
            }) => error.note(format!(
                "field {} of `{}` is a `{}`",
                at + 1,
                self.symbols.spelling(constructor),
                show(ty, self.symbols)
            )),
            Cause::Join(join) => self.explain_join(error, join),
            Cause::Within(span) => self.explain_recorded(error, ModuleSite { module, span }, None),
        }
    }

    fn point_at_value(
        &self,
        error: PassError,
        module: ModuleId,
        TypedSpan { span, ty }: TypedSpan,
    ) -> PassError {
        let shown = show(self.infer.resolve(ty), self.symbols);
        let label = if is_small(&shown) {
            format!("expected because this is `{shown}`")
        } else {
            "expected because of this".to_owned()
        };
        error.also(module, span, label)
    }

    pub(super) fn point_at_callee(
        &self,
        error: PassError,
        module: ModuleId,
        callee: Callee,
        label: String,
    ) -> PassError {
        let error = error.also(module, callee.span, label);
        match callee.definition.and_then(|name| self.defined.get(&name)) {
            Some(&ModuleSite { module, span }) => {
                error.also(module, span, format!("{} defined here", callee.kind.noun()))
            }
            None => error,
        }
    }

    /// Report the smallest part of `expression` that has the wrong type.
    pub(super) fn mismatch_in(
        &self,
        module: ModuleId,
        expression: &h::Expr,
        actual: &Ty,
        expected: &Ty,
        reason: &Mismatch,
    ) -> PassError {
        let mut wrong = Part {
            expression,
            actual: self.infer.resolve(actual),
            expected: self.infer.resolve(expected),
        };
        if matches!(reason, Mismatch::Reason(INCOMPATIBLE)) {
            while let Some(part) = wrong.only_differing() {
                wrong = part;
            }
        }
        let span = wrong.expression.span;
        self.mismatch(module, span, &wrong.actual, &wrong.expected, reason)
    }
}

struct Part<'e> {
    expression: &'e h::Expr,
    actual: Ty,
    expected: Ty,
}

impl Part<'_> {
    fn only_differing(&self) -> Option<Self> {
        let mut differing = self
            .parts()
            .into_iter()
            .filter(|part| differ(part.actual, part.expected));
        let first = differing.next()?;
        differing.next().is_none().then_some(first)
    }

    fn parts(&self) -> Vec<Self> {
        match (
            &self.expression.kind,
            self.actual.view(),
            self.expected.view(),
        ) {
            (
                h::ExprKind::Record(written) | h::ExprKind::Update(_, written),
                View::Record(actual, _),
                View::Record(expected, _),
            ) => written
                .iter()
                .filter_map(|(name, expression)| {
                    Some(Part {
                        expression,
                        actual: *entry(actual, *name)?,
                        expected: *entry(expected, *name)?,
                    })
                })
                .collect(),
            (h::ExprKind::Tuple(written), View::Tuple(actual), View::Tuple(expected)) => {
                Self::positional(written, actual, expected)
            }
            (
                h::ExprKind::Call(head, written),
                View::Variants(actual, _),
                View::Variants(expected, _),
            ) => {
                let h::ExprKind::Tag(label) = head.kind else {
                    return Vec::new();
                };
                match (entry(actual, label), entry(expected, label)) {
                    (Some(actual), Some(expected)) => Self::positional(written, actual, expected),
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        }
    }

    fn positional<'e>(written: &'e [h::Expr], actual: &[Ty], expected: &[Ty]) -> Vec<Part<'e>> {
        written
            .iter()
            .zip(actual)
            .zip(expected)
            .map(|((expression, actual), expected)| Part {
                expression,
                actual: *actual,
                expected: *expected,
            })
            .collect()
    }
}

pub(super) fn entry<T>(entries: &[(Symbol, T)], name: Symbol) -> Option<&T> {
    let entry = entries.iter().find(|(found, _)| *found == name);
    entry.map(|(_, contents)| contents)
}
