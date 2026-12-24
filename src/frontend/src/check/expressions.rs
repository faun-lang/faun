use super::cause::entry;
use super::render::differ;
use super::{
    Cause, Checker, ClauseJoin, Coverage, CoverageRow, ExpressionSite, FieldUse, FunctionInputs,
    JoinConstraint, JoinKind, LEAVING_GUARD, MethodCall, MethodName, Mismatch, ModuleId,
    ModuleSite, Notation, PassError, PendingBare, PendingClosing, PendingNumeral, PendingUpdate,
    Reach, Scheme, Sign, Symbol, Ty, TypedSite, TypedSpan, UNDECLARED_CONSTRUCTOR, View,
    binary_member, blessed, collect_pattern_locals, h, names_a_function, show, unary_member,
};
use crate::ast::Arrow;
use crate::ast::Span;
use crate::diagnostic::defect;
use faun_diagnostics::operators::Prefix;
use faun_diagnostics::records::{self, WrapperCopy};
use faun_diagnostics::types::{Alike, Expectation};

struct Update<'e> {
    copied: TypedSpan,
    fields: &'e [(Symbol, h::Expr)],
    /// An open record of the fields as they are written.
    shape: Ty,
}

struct WrittenElement<'e> {
    expression: &'e h::Expr,
    /// Its type before it is equated with the others'.
    ty: Ty,
}

impl Checker<'_> {
    fn list(
        &mut self,
        module: ModuleId,
        span: Span,
        elements: &[h::Expr],
        rest: Option<&h::Expr>,
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<Ty, PassError> {
        let element = self.env.infer.fresh();
        let mut written = Vec::with_capacity(elements.len());
        let mut unknown = Vec::new();
        let mut decided_by = None;
        for expression in elements {
            let ty = self.expr(module, expression, locals)?;
            let cause = decided_by.map_or(Cause::Within(span), |decided_by| {
                Cause::Equal(Alike::Elements, decided_by)
            });
            if matches!(self.env.infer.resolve(ty).view(), View::Var(_)) {
                unknown.push(expression);
            } else if decided_by.is_none() {
                decided_by = Some(TypedSpan {
                    span: expression.span,
                    ty,
                });
            }
            written.push(WrittenElement {
                expression,
                ty: self.env.infer.resolve(ty),
            });
            self.expect_type(module, expression, &ty, &element, cause)?;
        }
        if let Some(decided_by) = decided_by {
            for expression in unknown {
                self.set_cause(
                    module,
                    expression,
                    Cause::Equal(Alike::Elements, decided_by),
                );
            }
        }
        let list = self.list_type(element);
        if let Some(rest) = rest {
            let actual = self.expr(module, rest, locals)?;
            let is_list = matches!(self.env.infer.resolve(actual).view(), View::Named(name, _) if name == self.prelude.list);
            let cause = decided_by
                .filter(|_| is_list)
                .map_or(Cause::Language(Expectation::CopiedList), Cause::Containing);
            let copied = TypedSpan {
                span: rest.span,
                ty: actual,
            };
            if let Some(error) = self.odd_element(module, &written, copied) {
                return Err(error);
            }
            self.expect_type(module, rest, &actual, &list, cause)?;
        }
        Ok(list)
    }

    /// Report the written element that differs from the copied list, if another
    /// element agrees with the list.
    fn odd_element(
        &mut self,
        module: ModuleId,
        written: &[WrittenElement<'_>],
        copied: TypedSpan,
    ) -> Option<PassError> {
        let View::Named(_, &[expected]) = self.env.infer.resolve(copied.ty).view() else {
            return None;
        };
        let expected = self.env.infer.resolve(expected);
        let mut odd = None;
        let mut agrees = false;
        for element in written {
            if matches!(element.ty.view(), View::Var(_)) {
                agrees |= self.can_be(element.expression, expected);
                continue;
            }
            match self
                .env
                .infer
                .probe(|trial| trial.unify(element.ty, expected))
            {
                Ok(()) => agrees = true,
                Err(reason) => odd = odd.or(Some((element, reason))),
            }
        }
        let (element, reason) = odd.filter(|_| agrees)?;
        let error = self.mismatch_in(module, element.expression, &element.ty, &expected, &reason);
        Some(self.explain(error, module, Cause::Containing(copied), None))
    }

    /// Whether a written numeral can have the type.
    fn can_be(&self, expression: &h::Expr, ty: Ty) -> bool {
        let View::Named(name, _) = ty.view() else {
            return false;
        };
        let prelude = self.prelude;
        match expression.kind {
            h::ExprKind::Number(_) => {
                name == prelude.nat
                    || name == prelude.int
                    || prelude.words.iter().any(|word| word.ty == name)
            }
            h::ExprKind::Decimal(..) => prelude.floats.iter().any(|float| float.ty == name),
            _ => false,
        }
    }

    /// The constructor of the record wrapper `ty` is, if it is one.
    fn record_wrapper(&self, ty: Ty) -> Option<(Symbol, Symbol)> {
        let View::Named(owner, _) = self.env.infer.resolve(ty).view() else {
            return None;
        };
        let constructor = self.env.record_wrappers.get(&owner)?;
        Some((owner, *constructor))
    }

    /// Mark `arguments`' update, where it is the sole one, as the argument
    /// of a call of `constructor`.
    pub(super) fn construct_update(&mut self, arguments: &[h::Expr], constructor: Symbol) {
        let [argument] = arguments else {
            return;
        };
        // A path update is its bindings around the update, spanning it.
        let update = match &argument.kind {
            h::ExprKind::Block(body) if body.result.span == argument.span => &body.result,
            _ => argument,
        };
        if matches!(update.kind, h::ExprKind::Update(..)) {
            self.work
                .constructed_updates
                .insert(update.site, constructor);
        }
    }

    /// The record that `wrapper`, built by `constructor`, holds.
    fn record_in_wrapper(&mut self, constructor: Symbol, wrapper: Ty) -> Ty {
        let scheme = self.env.constructors[&constructor].clone();
        let View::Function(parameters, result) = self.env.infer.instantiate(&scheme).view() else {
            unreachable!("a wrapper's constructor takes its record")
        };
        let [record] = parameters else {
            unreachable!("a wrapper's constructor takes one record")
        };
        let record = *record;
        self.env
            .infer
            .unify(result, wrapper)
            .expect("a wrapper's constructor builds the wrapper");
        record
    }

    /// An update copies a record, and a wrapper only inside its own
    /// constructor, which names the type it builds.
    fn wrapped_update(
        &self,
        pending: &PendingUpdate,
        owner: Symbol,
        constructor: Symbol,
    ) -> PassError {
        let copy = WrapperCopy {
            owner: self.symbols.spelling(owner),
            constructor: self.symbols.spelling(constructor),
            copied: ModuleSite {
                module: pending.at.module,
                span: pending.base.span,
            },
        };
        let built = self
            .env
            .record_wrappers
            .iter()
            .find(|(_, wraps)| Some(**wraps) == pending.constructor);
        match built {
            Some((built, _)) => records::other_wrapper(copy, self.symbols.spelling(*built)),
            None => records::unnamed_wrapper(copy, pending.at.span),
        }
    }

    /// Point at the field whose value has another type, or at a copied value
    /// that is not a record.
    fn update_mismatch(
        &self,
        ModuleSite { module, span }: ModuleSite,
        Update {
            copied,
            fields,
            shape,
        }: Update<'_>,
        reason: &Mismatch,
    ) -> PassError {
        let View::Record(had, _) = self.env.infer.resolve(copied.ty).view() else {
            let error = self.mismatch(module, copied.span, &copied.ty, &shape, reason);
            let cause = Cause::Language(Expectation::CopiedRecord);
            return self.explain(error, module, cause, None);
        };
        let View::Record(written, _) = self.env.infer.resolve(shape).view() else {
            unreachable!("an update writes a record")
        };
        let replaced = fields
            .iter()
            .filter_map(|(name, value)| {
                let (actual, expected) = (entry(written, *name)?, entry(had, *name)?);
                differ(*actual, *expected)
                    .then(|| self.mismatch_in(module, value, actual, expected, reason))
            })
            // The update inside a path has the span of the whole one.
            .find(|error| error.at != ModuleSite { module, span });
        if let Some(error) = replaced {
            return self.explain(error, module, Cause::Containing(copied), None);
        }
        if let Some((field, ty)) = self.field_without_fields(shape, copied.ty) {
            let field = self.symbols.text(field);
            let shown = show(ty, &self.names);
            let error = match self.record_wrapper(ty) {
                Some((_, wrapper)) => {
                    records::path_through_wrapper(field, &shown, self.symbols.spelling(wrapper))
                }
                None => records::path_through(field, &shown),
            };
            return self.mark_word(error.at(module, span), field);
        }
        let error = self.mismatch(module, span, &copied.ty, &shape, reason);
        self.mark_missing(error, reason)
    }

    /// The field that a path in an update goes through and that is no record
    /// in the copied value, with its type.
    fn field_without_fields(&self, written: Ty, had: Ty) -> Option<(Symbol, Ty)> {
        let (View::Record(written, _), View::Record(had, _)) = (
            self.env.infer.resolve(written).view(),
            self.env.infer.resolve(had).view(),
        ) else {
            return None;
        };
        written.iter().find_map(|(name, inner)| {
            let inner = self.env.infer.resolve(*inner);
            let ty = self.env.infer.resolve(*entry(had, *name)?);
            match (inner.view(), ty.view()) {
                (View::Record(..), View::Record(..)) => self.field_without_fields(inner, ty),
                (View::Record(_, Some(_)), View::Named(..)) => Some((*name, ty)),
                _ => None,
            }
        })
    }

    /// Check an update against the record it copies, which is the record a
    /// wrapper holds where the update is the sole argument of the wrapper's
    /// constructor.
    fn settle_update(&mut self, pending: &PendingUpdate) -> Result<(), PassError> {
        if let Some(data) = self.sealed_record(pending.base.ty, pending.at.module) {
            let error = self.sealed_fields(data, pending.at, FieldUse::Copy);
            return Err(self.unseal(error, data));
        }
        let mut copied = pending.base;
        if let Some((owner, constructor)) = self.record_wrapper(pending.base.ty) {
            if pending.constructor != Some(constructor) {
                return Err(self.wrapped_update(pending, owner, constructor));
            }
            copied.ty = self.record_in_wrapper(constructor, pending.base.ty);
        }
        let update = Update {
            copied,
            fields: &pending.fields,
            shape: pending.shape,
        };
        self.env
            .infer
            .unify(copied.ty, pending.shape)
            .map_err(|reason| self.update_mismatch(pending.at, update, &reason))?;
        self.unify_at(
            pending.at.module,
            pending.at.span,
            &copied.ty,
            &pending.result,
        )
    }

    /// Settle the updates since `start` whose copied value has a known
    /// type, or every one when `all`, taking a still unknown one for a
    /// record. Whether any was settled.
    pub(super) fn settle_updates(&mut self, start: usize, all: bool) -> Result<bool, PassError> {
        let mut progress = false;
        for index in start..self.work.pending_updates.len() {
            let pending = &self.work.pending_updates[index];
            let unknown = matches!(self.env.infer.resolve(pending.base.ty).view(), View::Var(_));
            if pending.resolved || (unknown && !all) {
                continue;
            }
            let pending = pending.clone();
            self.settle_update(&pending)?;
            self.work.pending_updates[index].resolved = true;
            progress = true;
        }
        Ok(progress)
    }

    pub(super) fn expr(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<Ty, PassError> {
        let children = self.work.expression_types.len();
        let inferred = self.infer_expr(module, expression, locals);
        let ty = self.or_fresh(inferred)?;
        self.record_function_inputs(module, expression, &ty, children);
        self.work.expression_types.push(TypedSite {
            site: expression.site,
            ty,
        });
        Ok(ty)
    }

    /// Record types of function values passed to an expression, including its
    /// children.
    pub(super) fn record_function_inputs(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        ty: &Ty,
        child_count: usize,
    ) {
        let children: Vec<&h::Expr> = match &expression.kind {
            h::ExprKind::List(elements, rest) => elements.iter().chain(rest.as_deref()).collect(),
            h::ExprKind::Record(fields) | h::ExprKind::Update(_, fields) => {
                fields.iter().map(|(_, value)| value).collect()
            }
            h::ExprKind::Tuple(members) => members.iter().collect(),
            h::ExprKind::Call(_, arguments) => arguments.iter().collect(),
            h::ExprKind::Method(receiver, _, _, arguments) => std::iter::once(receiver.as_ref())
                .chain(arguments)
                .collect(),
            _ => return,
        };
        let noted = &self.work.expression_types[child_count..];
        let mut function_types = Vec::new();
        for child in children {
            if !names_a_function(&child.kind) {
                continue;
            }
            let found = noted.iter().rev().find(|typed| typed.site == child.site);
            if let Some(typed) = found {
                function_types.push(typed.ty);
            }
        }
        if function_types.is_empty() {
            return;
        }
        self.work.function_inputs.push(FunctionInputs {
            module,
            span: expression.span,
            ty: *ty,
            types: function_types,
        });
    }

    /// The value a definition gives. Where a signature says its type, each
    /// branch of an `if` and each arm of an `is` that gives the value is
    /// checked against the signature, as each clause's value is, so one may
    /// have fewer tags than another.
    pub(super) fn result(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
        given: ClauseJoin,
    ) -> Result<(), PassError> {
        match self.given_result(module, expression, locals, given) {
            Err(_) if self.survey.is_some() => Ok(()),
            checked => checked,
        }
    }

    fn given_result(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
        ClauseJoin { join, marks }: ClauseJoin,
    ) -> Result<(), PassError> {
        let is_signed = self.has_written_result(join);
        match &expression.kind {
            h::ExprKind::Block(body) if is_signed => {
                self.bindings(module, &body.bindings, locals)?;
                self.result(module, &body.result, locals, ClauseJoin { join, marks })?;
            }
            h::ExprKind::Match(value, arms) if is_signed => {
                self.arms(module, value, arms, locals, |checker, body, locals| {
                    let marks = checker.marks();
                    checker.result(module, body, locals, ClauseJoin { join, marks })
                })?;
            }
            h::ExprKind::If(condition, yes, no) if is_signed => {
                self.condition(module, condition, locals)?;
                for branch in [yes, no] {
                    let marks = self.marks();
                    self.result(module, branch, locals, ClauseJoin { join, marks })?;
                }
            }
            _ => {
                let actual = self.expr(module, expression, locals)?;
                // Settle pending operations first so subsumption can see a
                // closed result row.
                self.settle(marks)?;
                let constraint = JoinConstraint::Subsumed;
                return self.add_join_input(join, module, expression, &actual, constraint);
            }
        }
        self.work.expression_types.push(TypedSite {
            site: expression.site,
            ty: self.join_type(join),
        });
        Ok(())
    }

    /// One of the values that meet at `join`.
    fn branch(
        &mut self,
        module: ModuleId,
        value: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
        join: usize,
    ) -> Result<(), PassError> {
        let ty = self.expr(module, value, locals)?;
        self.add_join_input(join, module, value, &ty, JoinConstraint::Unified)
    }

    fn condition(
        &mut self,
        module: ModuleId,
        condition: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<(), PassError> {
        let ty = self.expr(module, condition, locals)?;
        let bool_ = self.bool_type();
        let cause = Cause::Language(Expectation::IfCondition);
        self.expect_type(module, condition, &ty, &bool_, cause)
    }

    /// Check the patterns and guards of `arms` against `value`, and each body
    /// with `check_body`.
    fn arms(
        &mut self,
        module: ModuleId,
        value: &h::Expr,
        arms: &[h::Arm],
        locals: &mut Vec<Option<Scheme>>,
        mut check_body: impl FnMut(
            &mut Self,
            &h::Expr,
            &mut Vec<Option<Scheme>>,
        ) -> Result<(), PassError>,
    ) -> Result<(), PassError> {
        let tested = self.tested_value(module, value, locals)?;
        for arm in arms {
            self.tested_pattern(module, &arm.pattern, tested, locals, arm.pattern_span)?;
            if let Some(guard) = &arm.guard {
                let condition_ty = self.expr(module, guard, locals)?;
                let bool_ = self.bool_type();
                let cause = Cause::Language(Expectation::Guard);
                self.expect_type(module, guard, &condition_ty, &bool_, cause)?;
            }
            check_body(self, &arm.body, locals)?;
        }
        // Exhaustive arms can close the scrutinee's row. A standalone test
        // leaves unmatched values in scope.
        let rows = arms
            .iter()
            .map(|arm| CoverageRow::for_guard(arm.pattern.clone(), arm.guard.as_ref()))
            .collect();
        self.work.pending_closings.push(PendingClosing {
            module,
            span: value.span,
            ty: tested.ty,
            rows,
        });
        Ok(())
    }

    #[expect(
        clippy::cognitive_complexity,
        reason = "predates the complexity limit and is still to split"
    )]
    pub(super) fn infer_expr(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<Ty, PassError> {
        match &expression.kind {
            h::ExprKind::Block(body) => {
                self.bindings(module, &body.bindings, locals)?;
                self.expr(module, &body.result, locals)
            }
            h::ExprKind::Hole => Ok(self.env.infer.fresh()),
            h::ExprKind::Local(local) => {
                let Some(scheme) = locals[local.index()].as_ref() else {
                    return Err(defect("a local has no inferred type").at(ModuleSite {
                        module,
                        span: expression.span,
                    }));
                };
                Ok(self.env.infer.instantiate(scheme))
            }
            h::ExprKind::Global(global) => {
                let Some(scheme) = self.env.values.get(global).cloned() else {
                    return Err(defect("a global has no declared type").at(ModuleSite {
                        module,
                        span: expression.span,
                    }));
                };
                // Instantiating a definition brings its bounds into scope.
                let super::unify::Instantiation { ty, replacements } =
                    self.env.infer.instantiated(&scheme);
                self.oblige(module, expression.span, *global, &replacements)?;
                self.record_held_use(*global, module, expression.span, ty);
                Ok(ty)
            }
            h::ExprKind::Associated(..) => self.associated_call(
                module,
                ExpressionSite {
                    site: expression.site,
                    span: expression.span,
                },
                expression,
                None,
                locals,
            ),
            h::ExprKind::Call(head, arguments)
                if matches!(head.kind, h::ExprKind::Associated(..)) =>
            {
                self.associated_call(
                    module,
                    ExpressionSite {
                        site: expression.site,
                        span: expression.span,
                    },
                    head,
                    Some(arguments),
                    locals,
                )
            }
            h::ExprKind::Constructor(constructor) => {
                let Some(scheme) = self.env.constructors.get(constructor).cloned() else {
                    return Err(defect(UNDECLARED_CONSTRUCTOR).at(ModuleSite {
                        module,
                        span: expression.span,
                    }));
                };
                if self.sites.is_word(expression.site) {
                    let at = ModuleSite {
                        module,
                        span: expression.span,
                    };
                    self.record_word(at, *constructor);
                }
                Ok(self.env.infer.instantiate(&scheme))
            }
            h::ExprKind::Try(value) => self.try_(module, expression.span, value, locals),
            // Check an early return at the enclosing result join. Its
            // expression type is free because execution never continues there.
            h::ExprKind::Return(value) => {
                let Some(Some(join)) = self.work.return_joins.last().copied() else {
                    return Err(defect(LEAVING_GUARD).at(ModuleSite {
                        module,
                        span: expression.span,
                    }));
                };
                let marks = self.marks();
                self.result(module, value, locals, ClauseJoin { join, marks })?;
                Ok(self.env.infer.fresh())
            }
            h::ExprKind::Is(test) => {
                let h::Test {
                    value,
                    pattern,
                    pattern_span,
                } = &**test;
                if let h::ExprKind::Unary(crate::ast::UnaryOp::Not, _) = value.kind {
                    self.work.prefixes.insert(value.site, Prefix::Tested);
                }
                let tested = self.tested_value(module, value, locals)?;
                self.tested_pattern(module, pattern, tested, locals, *pattern_span)?;
                Ok(self.bool_type())
            }
            h::ExprKind::Match(value, arms) => {
                let join_ty = self.env.infer.fresh();
                let join = self.join(module, expression.span, JoinKind::Arms, join_ty);
                self.arms(module, value, arms, locals, |checker, body, locals| {
                    checker.branch(module, body, locals, join)
                })?;
                self.close_join(join)?;
                Ok(join_ty)
            }
            h::ExprKind::If(condition, yes, no) => {
                self.condition(module, condition, locals)?;
                let join_ty = self.env.infer.fresh();
                let join = self.join(module, expression.span, JoinKind::Branches, join_ty);
                for branch in [yes, no] {
                    self.branch(module, branch, locals, join)?;
                }
                self.close_join(join)?;
                Ok(join_ty)
            }
            // A bare tag can be a nullary value or a constructor function, as
            // in `map_error(Wrap)`.
            h::ExprKind::Tag(label) => {
                let span = expression.span;
                let ty = self.env.infer.fresh();
                self.record_tag(ModuleSite { module, span }, *label, ty);
                self.work.pending_bare.push(PendingBare {
                    module,
                    span,
                    label: *label,
                    identity: self.env.infer.identity_at(expression.site),
                    ty,
                });
                Ok(ty)
            }
            h::ExprKind::Number(_) | h::ExprKind::Character(_) => {
                let (magnitude, notation) = match &expression.kind {
                    h::ExprKind::Number(magnitude) => (magnitude.clone(), Notation::Numeric),
                    h::ExprKind::Character(scalar) => {
                        (u32::from(*scalar).into(), Notation::Character)
                    }
                    _ => unreachable!("guarded"),
                };
                let ty = self.env.infer.fresh();
                self.work.pending_numerals.push(PendingNumeral {
                    site: Some(expression.site),
                    module,
                    span: expression.span,
                    magnitude,
                    sign: Sign::Nonnegative,
                    scale: None,
                    notation,
                    ty,
                    resolved: false,
                });
                Ok(ty)
            }
            h::ExprKind::Decimal(digits, scale) => {
                let ty = self.env.infer.fresh();
                self.work.pending_numerals.push(PendingNumeral {
                    site: Some(expression.site),
                    module,
                    span: expression.span,
                    magnitude: digits.clone(),
                    sign: Sign::Nonnegative,
                    scale: Some(*scale),
                    notation: Notation::Numeric,
                    ty,
                    resolved: false,
                });
                Ok(ty)
            }
            h::ExprKind::String(parts) => {
                for part in parts {
                    if let h::StringPart::Interpolation(interpolation) = part {
                        let value = self.expr(module, interpolation, locals)?;
                        let str_ = Ty::named(self.prelude.str_, Vec::new());
                        self.unify_at(module, interpolation.span, &value, &str_)?;
                    }
                }
                if parts
                    .iter()
                    .all(|part| matches!(part, h::StringPart::Text(_)))
                {
                    let bytes = parts
                        .iter()
                        .flat_map(|part| match part {
                            h::StringPart::Text(text) => text.as_slice(),
                            h::StringPart::Interpolation(_) => unreachable!(),
                        })
                        .copied()
                        .collect::<Vec<_>>();
                    self.work
                        .checked
                        .literals
                        .insert(expression.site, blessed::string(&bytes, self.prelude));
                }
                Ok(Ty::named(self.prelude.str_, Vec::new()))
            }
            h::ExprKind::List(elements, rest) => {
                self.list(module, expression.span, elements, rest.as_deref(), locals)
            }
            h::ExprKind::Record(fields) => {
                let mut inferred = Vec::with_capacity(fields.len());
                for (name, value) in fields {
                    let ty = self.expr(module, value, locals)?;
                    self.record_cause(module, value, &ty, Cause::Within(expression.span));
                    inferred.push((*name, ty));
                }
                inferred.sort_by_key(|(name, _)| *name);
                Ok(Ty::record(inferred, None))
            }
            h::ExprKind::Tuple(members) => {
                let mut inferred = Vec::with_capacity(members.len());
                for member in members {
                    let ty = self.expr(module, member, locals)?;
                    self.record_cause(module, member, &ty, Cause::Within(expression.span));
                    inferred.push(ty);
                }
                Ok(Ty::tuple(inferred))
            }
            // An update must preserve the record's field names and field types.
            h::ExprKind::Update(base, fields) => {
                let constructor = self.work.constructed_updates.remove(&expression.site);
                let base_ty = self.expr(module, base, locals)?;
                // A copied value not known yet, such as a lambda's parameter
                // or a method's result, is checked once its type is, so a
                // wrapper there is named as one. A path's inner update copies
                // a field and is checked at once.
                let copies_path =
                    matches!(base.kind, h::ExprKind::Member(..)) && base.span == expression.span;
                let waits =
                    !copies_path && matches!(self.env.infer.resolve(base_ty).view(), View::Var(_));
                let result = if waits || constructor.is_some() {
                    self.env.infer.fresh()
                } else {
                    base_ty
                };
                let copied = TypedSpan {
                    span: base.span,
                    ty: result,
                };
                let mut named = Vec::with_capacity(fields.len());
                for (name, value) in fields {
                    let ty = self.expr(module, value, locals)?;
                    self.record_cause(module, value, &ty, Cause::Containing(copied));
                    named.push((*name, ty));
                }
                named.sort_by_key(|(name, _)| *name);
                let pending = PendingUpdate {
                    at: ModuleSite {
                        module,
                        span: expression.span,
                    },
                    base: TypedSpan {
                        span: base.span,
                        ty: base_ty,
                    },
                    constructor,
                    fields: fields.clone(),
                    shape: Ty::record(named, Some(self.env.infer.fresh())),
                    result,
                    resolved: false,
                };
                if waits {
                    self.work.pending_updates.push(pending);
                } else {
                    self.settle_update(&pending)?;
                }
                Ok(result)
            }
            h::ExprKind::Lambda(patterns, body) => {
                let parameters: Vec<_> = patterns.iter().map(|_| self.env.infer.fresh()).collect();
                let mut bound = Vec::new();
                for (pattern, parameter) in patterns.iter().zip(&parameters) {
                    collect_pattern_locals(pattern, &mut bound);
                    self.pattern(module, pattern, parameter, locals, expression.span)?;
                }
                let join_ty = self.env.infer.fresh();
                let join = self.join(
                    module,
                    body.span,
                    JoinKind::Lambda(expression.span),
                    join_ty,
                );
                self.work.return_joins.push(Some(join));
                let result = self.expr(module, body, locals);
                self.work.return_joins.pop();
                let result = result?;
                self.add_join_input(join, module, body, &result, JoinConstraint::Unified)?;
                self.close_join(join)?;
                for (pattern, parameter) in patterns.iter().zip(&parameters) {
                    self.work.pending_closings.push(PendingClosing {
                        module,
                        span: expression.span,
                        ty: *parameter,
                        rows: vec![CoverageRow {
                            pattern: pattern.clone(),
                            coverage: Coverage::Unconditional,
                        }],
                    });
                }
                for local in bound {
                    locals[local.index()] = None;
                }
                Ok(Ty::function(parameters, Arrow::Pure, join_ty))
            }
            h::ExprKind::Call(head, arguments) if matches!(head.kind, h::ExprKind::Tag(_)) => {
                let h::ExprKind::Tag(label) = head.kind else {
                    unreachable!("guarded")
                };
                let mut fields = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    let ty = self.expr(module, argument, locals)?;
                    self.set_cause(module, argument, Cause::Within(expression.span));
                    fields.push(ty);
                }
                let ty = self.tag(label, fields);
                let span = expression.span;
                self.record_tag(ModuleSite { module, span }, label, ty);
                Ok(ty)
            }
            h::ExprKind::Call(head, arguments) => self.call(
                module,
                ExpressionSite {
                    site: expression.site,
                    span: expression.span,
                },
                head,
                arguments,
                locals,
            ),
            h::ExprKind::Member(receiver, member) => {
                let receiver = self.expr(module, receiver, locals)?;
                Ok(self.defer_method(
                    module,
                    ExpressionSite {
                        site: expression.site,
                        span: expression.span,
                    },
                    MethodCall {
                        receiver,
                        name: *member,
                        arguments: Vec::new(),
                        reach: Reach::Bare,
                        places: None,
                    },
                ))
            }
            h::ExprKind::Method(receiver, method, member, arguments) => self.method(
                module,
                expression,
                MethodName {
                    receiver,
                    name: *method,
                    member: Some(*member),
                },
                arguments,
                locals,
            ),
            h::ExprKind::Unary(crate::ast::UnaryOp::Negate, value)
                if matches!(
                    value.kind,
                    h::ExprKind::Number(_) | h::ExprKind::Character(_) | h::ExprKind::Decimal(..)
                ) =>
            {
                let (magnitude, scale, notation) = match &value.kind {
                    h::ExprKind::Number(magnitude) => (magnitude.clone(), None, Notation::Numeric),
                    h::ExprKind::Character(scalar) => {
                        (u32::from(*scalar).into(), None, Notation::Character)
                    }
                    h::ExprKind::Decimal(digits, scale) => {
                        (digits.clone(), Some(*scale), Notation::Numeric)
                    }
                    _ => unreachable!("guarded"),
                };
                let ty = self.env.infer.fresh();
                self.work.pending_numerals.push(PendingNumeral {
                    site: Some(expression.site),
                    module,
                    span: expression.span,
                    magnitude,
                    sign: Sign::Negative,
                    scale,
                    notation,
                    ty,
                    resolved: false,
                });
                Ok(ty)
            }
            // Postfixes bind first: `-x.abs()` means `-(x.abs())`. A
            // function's call, `-f(x)` or a value's `-n`, has no other
            // reading.
            h::ExprKind::Unary(operator, value) => {
                let name = unary_member(*operator);
                let method = self.method_symbol(module, expression.span, name)?;
                if matches!(
                    value.kind,
                    h::ExprKind::Method(..) | h::ExprKind::Member(..) | h::ExprKind::Try(..)
                ) {
                    let written = match operator {
                        crate::ast::UnaryOp::Negate => "-",
                        crate::ast::UnaryOp::Not => "!",
                    };
                    self.work
                        .prefixes
                        .entry(expression.site)
                        .or_insert(Prefix::BeforePostfix(written));
                }
                self.method(
                    module,
                    expression,
                    MethodName {
                        receiver: value,
                        name: method,
                        member: None,
                    },
                    &[],
                    locals,
                )
            }
            h::ExprKind::Binary(operator, left, right) => {
                let name = binary_member(*operator);
                let method = self.method_symbol(module, expression.span, name)?;
                let result = self.method(
                    module,
                    expression,
                    MethodName {
                        receiver: left,
                        name: method,
                        member: None,
                    },
                    std::slice::from_ref(right),
                    locals,
                )?;
                if matches!(
                    operator,
                    crate::ast::BinaryOp::Equal | crate::ast::BinaryOp::NotEqual
                ) {
                    let bool_ = self.bool_type();
                    self.unify_at(module, expression.span, &result, &bool_)?;
                    Ok(bool_)
                } else if matches!(
                    operator,
                    crate::ast::BinaryOp::Less
                        | crate::ast::BinaryOp::LessEqual
                        | crate::ast::BinaryOp::Greater
                        | crate::ast::BinaryOp::GreaterEqual
                ) {
                    // Every ordering operator lowers to a single `compare`.
                    let order = Ty::named(self.prelude.order, Vec::new());
                    self.unify_at(module, expression.span, &result, &order)?;
                    Ok(self.bool_type())
                } else {
                    Ok(result)
                }
            }
        }
    }
}
