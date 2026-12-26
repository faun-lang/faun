//! Explains in an error why a type was expected.
//!
//! The code that expects a type passes its [`Cause`], and [`Checker::explain`]
//! adds it to the error. If the type is still unknown, the error can only come
//! later. The cause is then stored under the location of the expression.

use super::render::{differ, is_small, show};
use super::{Checker, Mismatch, ModuleId, ModuleSite, PassError, Symbol, Ty, View, h};
use crate::ast::Span;
use faun_diagnostics::calls::{self, CalleeKind};
use faun_diagnostics::types::{self, Alike, Conflict, Expectation, Signed};

#[derive(Clone, Copy, Debug)]
pub(super) enum Cause {
    /// Code whose type the language fixes.
    Language(Expectation),
    Argument(Argument),
    /// Another value that must have the same type, such as the other operand.
    Equal(Alike, TypedSpan),
    /// A value whose type contains the expected type, such as a matched value.
    Containing(TypedSpan),
    ParameterType(Span),
    Join(usize),
    /// The cause that is stored for the list, tuple or record at this span.
    Within(Span),
}

#[derive(Clone, Copy, Debug)]
pub(super) struct TypedSpan {
    pub(super) span: Span,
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
    pub(super) name: Option<Symbol>,
    pub(super) definition: Option<Symbol>,
}

impl Callee {
    pub(super) const fn method(name: Symbol, definition: Option<Symbol>) -> Self {
        Self {
            kind: CalleeKind::Method,
            name: Some(name),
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
        let (kind, name, definition) = match head.kind {
            h::ExprKind::Global(global) => (CalleeKind::Function, Some(global), Some(global)),
            h::ExprKind::Constructor(name) => (CalleeKind::Constructor, Some(name), None),
            _ => (CalleeKind::Function, None, None),
        };
        Self {
            kind,
            name,
            definition,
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

    /// Stores the reason that `expression` is expected to have a type, if its
    /// own type isn't known yet.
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
        // All the code of a derived member has the same span, so the stored
        // cause would refer to itself.
        if outer != Some(span) {
            self.work
                .causes
                .insert(ModuleSite::new(module, span), cause);
        }
    }

    pub(super) fn explain_recorded(
        &self,
        error: PassError,
        ModuleSite { module, span }: ModuleSite,
        expected: Option<Ty>,
    ) -> PassError {
        match self.work.causes.get(&ModuleSite::new(module, span)) {
            Some(&cause) => self.explain(error, module, cause, expected),
            None => error,
        }
    }

    /// Adds the cause to the error. `expected` is the type at fault, or `None`
    /// if the cause applies to a value that contains it.
    pub(super) fn explain(
        &self,
        error: PassError,
        module: ModuleId,
        cause: Cause,
        expected: Option<Ty>,
    ) -> PassError {
        // A help already says what to write, for example when a constructor is
        // misspelled.
        if !error.advice.help().is_empty() {
            return error;
        }
        match cause {
            Cause::Language(expectation) => types::because(error, expectation),
            Cause::Argument(Argument { callee, at, count }) => {
                let position = (count > 1).then_some(at + 1);
                calls::because_of_callee(error, self.written_callee(callee), position)
            }
            Cause::Equal(alike, value) => {
                let is_equal = expected.is_none_or(|expected| {
                    self.env.infer.resolve(value.ty) == self.env.infer.resolve(expected)
                });
                if is_equal {
                    self.point_at_value(types::between(error, alike), module, value)
                } else {
                    error
                }
            }
            Cause::Containing(value) => self.point_at_value(error, module, value),
            Cause::ParameterType(span) => {
                types::because_of_type(error, ModuleSite::new(module, span), Signed::Parameter)
            }
            Cause::Join(join) => self.explain_join(error, join),
            Cause::Within(span) => {
                self.explain_recorded(error, ModuleSite::new(module, span), None)
            }
        }
    }

    fn point_at_value(
        &self,
        error: PassError,
        module: ModuleId,
        TypedSpan { span, ty }: TypedSpan,
    ) -> PassError {
        let shown = show(self.env.infer.resolve(ty), &self.names);
        let short = Some(shown.as_str()).filter(|shown| is_small(shown));
        types::because_of_value(error, ModuleSite::new(module, span), short)
    }

    pub(super) fn written_callee(&self, callee: Callee) -> calls::Callee<'_> {
        let defined = callee
            .definition
            .and_then(|name| self.env.defined.get(&name));
        calls::Callee {
            kind: callee.kind,
            name: callee.name.map(|name| self.symbols.spelling(name)),
            defined: defined.copied(),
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
        if matches!(reason, Mismatch::Conflict(Conflict::Incompatible)) {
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
            Some(name) => types::decided_elsewhere(error, self.symbols.spelling(name)),
            _ => error,
        }
    }

    /// The top-level value that `wrong` names, if its own definition allows the
    /// expected type and another use decided its type.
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

    /// Returns whether a definition of type `own` could also have the type
    /// `expected`, if each unknown type can be any type.
    ///
    /// Any two records match, and so do any two tag rows, so the answer can be
    /// yes when it should be no.
    pub(super) fn could_be(&self, own: Ty, expected: Ty) -> bool {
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

    /// Returns whether a part has the wrong type, judging by how it is written.
    /// Elements of a list share one inferred type. In `[1, "a"]`, `1` was
    /// inferred to be a `Str` but can be a `Nat`.
    fn is_wrong(&self, module: ModuleId, part: Part<'_>, evidence: Evidence) -> bool {
        let Part {
            expression,
            expected,
        } = part;
        let span = expression.span;
        if self.is_numeral(ModuleSite::new(module, span)) {
            return evidence == Evidence::Any && !self.is_numeric(expected);
        }
        // The fields that an update copies can be wrong too, so an update isn't
        // judged by its written fields alone.
        if !matches!(expression.kind, h::ExprKind::Update(..))
            && let Some(parts) = self.parts(part)
        {
            return parts
                .into_iter()
                .any(|part| self.is_wrong(module, part, evidence));
        }
        let was_unknown = self
            .work
            .causes
            .contains_key(&ModuleSite::new(module, span));
        (evidence == Evidence::Any || !was_unknown) && differ(self.type_of(expression), expected)
    }

    fn type_of(&self, expression: &h::Expr) -> Ty {
        let ty = self.recorded_type(expression);
        self.env
            .infer
            .resolve(ty.expect("a checked expression has a type"))
    }

    /// The type inferred for an expression, if it is in the definition being
    /// checked.
    pub(super) fn recorded_type(&self, expression: &h::Expr) -> Option<Ty> {
        let mut recorded = self.work.expression_types.iter().rev();
        let typed = recorded.find(|typed| typed.site == expression.site)?;
        Some(typed.ty)
    }

    /// The parts of a value, each with the type expected of it. Returns `None`
    /// if the value isn't written in the form that the type requires.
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
    /// Only types that were known before anything was expected of them.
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
