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
        self.env.infer.unify(actual, expected).map_err(|reason| {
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
        if self.env.infer.resolve(actual).flexible() {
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
            self.work.causes.insert(ModuleSite { module, span }, cause);
        }
    }

    pub(super) fn explain_recorded(
        &self,
        error: PassError,
        ModuleSite { module, span }: ModuleSite,
        expected: Option<Ty>,
    ) -> PassError {
        match self.work.causes.get(&ModuleSite { module, span }) {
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
                    self.env.infer.resolve(value.ty) == self.env.infer.resolve(expected)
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
                show(ty, &self.names)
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
        let shown = show(self.env.infer.resolve(ty), &self.names);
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
        match callee
            .definition
            .and_then(|name| self.env.defined.get(&name))
        {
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
            expected: self.env.infer.resolve(expected),
        };
        let mut actual = *actual;
        if matches!(reason, Mismatch::Reason(INCOMPATIBLE)) {
            while let Some(part) = self.only_wrong_part(module, wrong) {
                wrong = part;
                actual = self.type_of(part.expression);
            }
        }
        let error = self.mismatch(
            module,
            wrong.expression.span,
            &actual,
            &wrong.expected,
            reason,
        );
        match self.decided_elsewhere(wrong) {
            Some(name) => {
                let name = self.symbols.spelling(name);
                error
                    .note(format!(
                        "`{name}` is a top-level value, so every use of it has one type"
                    ))
                    .help(format!(
                        "give `{name}` a signature, or define a value for each type"
                    ))
            }
            _ => error,
        }
    }

    /// The top-level value `wrong` names, where its own body would fit
    /// what is expected and another use decided its type.
    fn decided_elsewhere(&self, wrong: Part<'_>) -> Option<Symbol> {
        let h::ExprKind::Call(callee, arguments) = &wrong.expression.kind else {
            return None;
        };
        let h::ExprKind::Global(name) = callee.kind else {
            return None;
        };
        let own = *self.work.values.get(&name)?;
        (arguments.is_empty() && self.could_be(own, wrong.expected)).then_some(name)
    }

    /// Whether `own`, as its definition left it, with each unknown type
    /// standing for any, could be `expected`. Rows count as fitting, so
    /// this errs toward yes.
    fn could_be(&self, own: Ty, expected: Ty) -> bool {
        let expected = self.env.infer.resolve(expected);
        let all = |left: &[Ty], right: &[Ty]| {
            left.len() == right.len()
                && left
                    .iter()
                    .zip(right)
                    .all(|(left, right)| self.could_be(*left, *right))
        };
        match (own.view(), expected.view()) {
            (View::Var(_), _)
            | (_, View::Var(_))
            | (View::Record(..), View::Record(..))
            | (View::Variants(..), View::Variants(..)) => true,
            (View::Named(left, left_arguments), View::Named(right, right_arguments)) => {
                left == right && all(left_arguments, right_arguments)
            }
            (View::Function(left, left_result), View::Function(right, right_result)) => {
                all(left, right) && self.could_be(left_result, right_result)
            }
            (View::Tuple(left), View::Tuple(right)) => all(left, right),
            _ => own == expected,
        }
    }

    fn only_wrong_part<'e>(&self, module: ModuleId, whole: Part<'e>) -> Option<Part<'e>> {
        let parts = self.parts(whole)?;
        let wrong = |evidence| -> Vec<Part<'e>> {
            let wrong = |part: &&Part<'e>| self.is_wrong(module, **part, evidence);
            parts.iter().filter(wrong).copied().collect()
        };
        let mut known = wrong(Evidence::Known);
        if known.is_empty() {
            known = wrong(Evidence::Any);
        }
        match known[..] {
            [part] => Some(part),
            _ => None,
        }
    }

    /// Elements share one inferred type, so each is judged by what is written:
    /// in `[1, "a"]`, `1` was inferred to be a `Str` but can be a `Nat`.
    fn is_wrong(&self, module: ModuleId, part: Part<'_>, evidence: Evidence) -> bool {
        let Part {
            expression,
            expected,
        } = part;
        let span = expression.span;
        if self.is_numeral(ModuleSite { module, span }) {
            return evidence == Evidence::Any && !self.is_numeric(expected);
        }
        // The fields an update copies can be wrong too.
        if !matches!(expression.kind, h::ExprKind::Update(..))
            && let Some(parts) = self.parts(part)
        {
            return parts
                .into_iter()
                .any(|part| self.is_wrong(module, part, evidence));
        }
        let was_unknown = self.work.causes.contains_key(&ModuleSite { module, span });
        (evidence == Evidence::Any || !was_unknown) && differ(self.type_of(expression), expected)
    }

    fn type_of(&self, expression: &h::Expr) -> Ty {
        let typed = self
            .work
            .expression_types
            .iter()
            .rev()
            .find(|typed| typed.site == expression.site)
            .expect("a checked expression has a type");
        self.env.infer.resolve(typed.ty)
    }

    /// The parts of a written value, if it has the form that is expected.
    fn parts<'e>(
        &self,
        Part {
            expression,
            expected,
        }: Part<'e>,
    ) -> Option<Vec<Part<'e>>> {
        match (&expression.kind, expected.view()) {
            (h::ExprKind::Block(body), _) => Some(vec![Part {
                expression: &body.result,
                expected,
            }]),
            (h::ExprKind::List(elements, rest), View::Named(name, &[element]))
                if name == self.prelude.list =>
            {
                let elements = elements.iter().map(|expression| Part {
                    expression,
                    expected: element,
                });
                let rest = rest.as_deref().map(|expression| Part {
                    expression,
                    expected,
                });
                Some(elements.chain(rest).collect())
            }
            (h::ExprKind::Record(written), View::Record(fields, tail)) => {
                let is_complete = tail.is_some() || written.len() == fields.len();
                let has_all = fields
                    .iter()
                    .all(|(name, _)| entry(written, *name).is_some());
                (is_complete && has_all).then(|| named_parts(written, fields))
            }
            (h::ExprKind::Update(_, written), View::Record(fields, _)) => {
                Some(named_parts(written, fields))
            }
            (h::ExprKind::Tuple(written), View::Tuple(members)) => positional(written, members),
            (h::ExprKind::Call(head, written), View::Variants(tags, _)) => match head.kind {
                h::ExprKind::Tag(label) => positional(written, entry(tags, label)?),
                _ => None,
            },
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
struct Part<'e> {
    expression: &'e h::Expr,
    expected: Ty,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Evidence {
    /// Types that were known before anything was expected of them.
    Known,
    Any,
}

fn named_parts<'e>(written: &'e [(Symbol, h::Expr)], fields: &[(Symbol, Ty)]) -> Vec<Part<'e>> {
    written
        .iter()
        .filter_map(|(name, expression)| {
            Some(Part {
                expression,
                expected: *entry(fields, *name)?,
            })
        })
        .collect()
}

fn positional<'e>(written: &'e [h::Expr], types: &[Ty]) -> Option<Vec<Part<'e>>> {
    let parts = written.iter().zip(types).map(|(expression, ty)| Part {
        expression,
        expected: *ty,
    });
    (written.len() == types.len()).then(|| parts.collect())
}

pub(super) fn entry<T>(entries: &[(Symbol, T)], name: Symbol) -> Option<&T> {
    let entry = entries.iter().find(|(found, _)| *found == name);
    entry.map(|(_, contents)| contents)
}
