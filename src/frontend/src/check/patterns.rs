use super::{
    Cause, Checker, ClauseExpectation, ClauseJoin, ClauseType, Coverage, CoverageRow, Finish,
    JoinConstraint, Marks, ModuleId, ModuleSite, PassError, PendingClosing, PendingNumeral, Scheme,
    Ty, TypedSpan, UNDECLARED_CONSTRUCTOR, View, collect_pattern_locals, h, show,
};
use crate::diagnostic::{HasAdvice, defect};
use faun_diagnostics::syntax::foreign;
use faun_diagnostics::types::Expectation;
use faun_diagnostics::{function_values, patterns, returns, types};

impl Checker<'_> {
    pub(super) fn check_clause(
        &mut self,
        module: ModuleId,
        clause: &h::Clause,
        function: &Ty,
        join: Option<usize>,
    ) -> Result<(), PassError> {
        let marks = self.marks();
        let outer = self.work.clause_marks.replace(marks);
        let checked =
            self.check_clause_within(module, clause, ClauseExpectation { function, join }, marks);
        self.work.clause_marks = outer;
        checked
    }

    pub(super) fn check_clause_within(
        &mut self,
        module: ModuleId,
        clause: &h::Clause,
        ClauseExpectation { function, join }: ClauseExpectation<'_>,
        marks: Marks,
    ) -> Result<(), PassError> {
        let opened = self.work.opened.take();
        self.work.clause_types.push(ClauseType {
            site: clause.site,
            ty: opened.unwrap_or(*function),
            bounds: self.work.current.clone(),
        });
        let View::Function(parameters, result) = self.env.infer.resolve(function).view() else {
            return Err(
                defect("a definition's type is not a function").at(ModuleSite {
                    module,
                    span: clause.span,
                }),
            );
        };
        let mut locals = vec![None; usize::try_from(clause.locals).expect("u32 fits usize")];
        for (at, (pattern, parameter)) in clause.patterns.iter().zip(parameters.iter()).enumerate()
        {
            // A derived clause has no written patterns.
            let span = clause.pattern_spans.get(at).copied().unwrap_or(clause.span);
            let written = self.work.signature.map(|signature| &signature.source);
            if let Some(h::SignatureSource::Written { parameters, .. }) = written
                && let Some(&parameter) = parameters.get(at)
            {
                self.work
                    .causes
                    .insert(ModuleSite { module, span }, Cause::ParameterType(parameter));
            }
            self.pattern(module, pattern, parameter, &mut locals, span)?;
        }
        if let Some(guard) = &clause.guard {
            self.work.return_joins.push(None);
            let actual = self.expr(module, guard, &mut locals);
            self.work.return_joins.pop();
            let actual = actual?;
            let reason = Cause::Language(Expectation::Guard);
            self.expect_type(module, guard, &actual, &self.bool_type(), reason)?;
        }
        let own = join.is_none();
        let join_kind = self.return_kind();
        let join = join.unwrap_or_else(|| self.join(module, clause.span, join_kind, result));
        self.work.return_joins.push(Some(join));
        let checked = self.clause_body(module, clause, &mut locals, ClauseJoin { join, marks });
        self.work.return_joins.pop();
        checked?;
        if own {
            self.close_join(join)?;
        }
        Ok(())
    }

    pub(super) fn bindings(
        &mut self,
        module: ModuleId,
        bindings: &[h::Binding],
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<(), PassError> {
        for binding in bindings {
            let marks = self.marks();
            // The parser binds a standalone match to an empty record pattern; its
            // arms can still exit the clause.
            let binds_nothing =
                matches!(&binding.pattern, h::Pattern::Record(fields, false) if fields.is_empty());
            let is_standalone = binding.pattern_span == binding.value.span
                && matches!(
                    binding.value.kind,
                    h::ExprKind::Match(..) | h::ExprKind::If(..)
                );
            let is_try = binds_nothing && matches!(binding.value.kind, h::ExprKind::Try(_));
            if is_standalone {
                let cause = Cause::Language(Expectation::NoValue);
                self.set_cause(module, &binding.value, cause);
            }
            let value = self.expr(module, &binding.value, locals)?;
            let mut bound = Vec::new();
            collect_pattern_locals(&binding.pattern, &mut bound);
            self.pattern(module, &binding.pattern, &value, locals, binding.value.span)
                .map_err(|error| {
                    // The value is marked here, not the pattern.
                    let error = error.swapped();
                    if is_try {
                        returns::bind_value(types::line_without_value(error))
                    } else if is_standalone {
                        types::line_without_value(error)
                    } else {
                        error
                    }
                })?;
            self.work.pending_closings.push(PendingClosing {
                module,
                span: binding.value.span,
                ty: value,
                rows: vec![CoverageRow {
                    pattern: binding.pattern.clone(),
                    coverage: Coverage::Unconditional,
                }],
            });
            self.finish_pending(marks, Finish::Binding)?;
            if matches!(self.env.infer.resolve(value).view(), View::Function(..)) {
                let error = self
                    .call_without_parentheses(module, binding.value.span)
                    .map_or_else(function_values::named, |call| {
                        foreign::call_without_parentheses(&call)
                    });
                return Err(error.at(module, binding.value.span));
            }
            for local in bound {
                let ty = locals[local.index()]
                    .as_ref()
                    .expect("pattern binding installs its local")
                    .ty;
                // A local value is built once at one type, so its uses cannot
                // specialize or widen its binding.
                locals[local.index()] = Some(Scheme {
                    variables: Vec::new(),
                    ty,
                });
            }
        }
        Ok(())
    }

    pub(super) fn clause_body(
        &mut self,
        module: ModuleId,
        clause: &h::Clause,
        locals: &mut Vec<Option<Scheme>>,
        ClauseJoin { join, marks }: ClauseJoin,
    ) -> Result<(), PassError> {
        self.bindings(module, &clause.body.bindings, locals)?;
        let actual = self.expr(module, &clause.body.result, locals)?;
        // Settle pending operations first so subsumption can see a closed
        // result row.
        self.settle(marks)?;
        let body_result = &clause.body.result;
        self.add_join_input(join, module, body_result, &actual, JoinConstraint::Subsumed)
    }

    /// Settle the value first, so that its patterns meet the tags it can have.
    pub(super) fn tested_value(
        &mut self,
        module: ModuleId,
        value: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<TypedSpan, PassError> {
        let marks = self.marks();
        let ty = self.expr(module, value, locals)?;
        self.settle(marks)?;
        Ok(TypedSpan {
            span: value.span,
            ty,
        })
    }

    pub(super) fn tested_pattern(
        &mut self,
        module: ModuleId,
        pattern: &h::Pattern,
        tested: TypedSpan,
        locals: &mut [Option<Scheme>],
        span: crate::ast::Span,
    ) -> Result<(), PassError> {
        self.work
            .causes
            .insert(ModuleSite { module, span }, Cause::Containing(tested));
        self.pattern(module, pattern, &tested.ty, locals, span)?;
        let mut bound = Vec::new();
        collect_pattern_locals(pattern, &mut bound);
        for local in bound {
            let ty = locals[local.index()]
                .as_ref()
                .expect("pattern binding installs its local")
                .ty;
            locals[local.index()] = Some(Scheme {
                variables: Vec::new(),
                ty,
            });
        }
        Ok(())
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "predates the limit on parameters"
    )]
    pub(super) fn pattern(
        &mut self,
        module: ModuleId,
        pattern: &h::Pattern,
        expected: &Ty,
        locals: &mut [Option<Scheme>],
        span: crate::ast::Span,
    ) -> Result<(), PassError> {
        let matched = self.match_pattern(module, pattern, expected, locals, span);
        if matched.is_err() && self.survey.is_some() {
            self.note_error();
            self.bind_the_rest(pattern, locals);
            return Ok(());
        }
        matched
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "predates the limit on parameters"
    )]
    fn match_pattern(
        &mut self,
        module: ModuleId,
        pattern: &h::Pattern,
        expected: &Ty,
        locals: &mut [Option<Scheme>],
        span: crate::ast::Span,
    ) -> Result<(), PassError> {
        match pattern {
            h::Pattern::Wild => Ok(()),
            h::Pattern::String(_) => {
                let str_ = Ty::named(self.prelude.str_, Vec::new());
                self.unify_pattern_at(module, span, expected, &str_)
            }
            // Every alternative binds the same local at the same type.
            h::Pattern::Bind(local) => {
                if let Some(bound) = &locals[local.index()] {
                    let bound = bound.ty;
                    return self.env.infer.unify(expected, bound).map_err(|_| {
                        let first = show(self.env.infer.resolve(bound), &self.names);
                        let other = show(self.env.infer.resolve(expected), &self.names);
                        patterns::one_name_two_types(&first, &other).at(module, span)
                    });
                }
                locals[local.index()] = Some(Scheme {
                    variables: Vec::new(),
                    ty: *expected,
                });
                self.observe_local(*local, *expected);
                Ok(())
            }
            h::Pattern::Or(alternatives) => {
                for alternative in alternatives {
                    self.pattern(module, alternative, expected, locals, span)?;
                }
                Ok(())
            }
            h::Pattern::As(local, pattern) => {
                self.pattern(module, &h::Pattern::Bind(*local), expected, locals, span)?;
                self.pattern(module, pattern, expected, locals, span)
            }
            h::Pattern::Constructor(constructor, fields) => {
                let Some(scheme) = self.env.constructors.get(constructor).cloned() else {
                    return Err(defect(UNDECLARED_CONSTRUCTOR).at(ModuleSite { module, span }));
                };
                let ty = self.env.infer.instantiate(&scheme);
                let (parameters, result) = match ty.view() {
                    View::Function(parameters, result) => (parameters, result),
                    _ => (&[][..], ty),
                };
                if fields.len() != parameters.len() {
                    let name = self.symbols.spelling(*constructor);
                    let error = patterns::miscounted_fields(name, parameters.len(), fields.len());
                    return Err(error.at(module, span));
                }
                self.unify_pattern_at(module, span, expected, &result)?;
                for (field, parameter) in fields.iter().zip(parameters.iter()) {
                    self.pattern(module, field, parameter, locals, span)?;
                }
                Ok(())
            }
            h::Pattern::Tag(label, fields) => {
                if let Some(reason) = self.impossible_tag(*label, *expected) {
                    let error = self.mismatch(module, span, expected, expected, &reason);
                    return Err(self.mark_missing(error, &reason));
                }
                let field_types: Vec<_> = fields.iter().map(|_| self.env.infer.fresh()).collect();
                let row = Ty::variants(
                    vec![(*label, field_types.clone())],
                    Some(self.env.infer.fresh()),
                );
                self.record_tag(ModuleSite { module, span }, *label, row);
                self.unify_pattern_at(module, span, expected, &row)?;
                for (field, ty) in fields.iter().zip(&field_types) {
                    self.pattern(module, field, ty, locals, span)?;
                }
                Ok(())
            }
            h::Pattern::Number {
                magnitude,
                sign,
                notation,
            } => {
                self.work.pending_numerals.push(PendingNumeral {
                    site: None,
                    module,
                    span,
                    magnitude: magnitude.clone(),
                    sign: *sign,
                    scale: None,
                    notation: *notation,
                    ty: *expected,
                    resolved: false,
                });
                Ok(())
            }
            h::Pattern::Range(start, end) => {
                let whole = ModuleSite { module, span };
                let [before, after] = self.range_ends(whole);
                let starts = start.iter().map(|bound| (bound, before));
                let ends = end.iter().map(|bound| (bound, after));
                for (bound, span) in starts.chain(ends) {
                    if let Some(&cause) = self.work.causes.get(&whole) {
                        self.work.causes.insert(ModuleSite { module, span }, cause);
                    }
                    self.work.pending_numerals.push(PendingNumeral {
                        site: None,
                        module,
                        span,
                        magnitude: bound.magnitude.clone(),
                        sign: bound.sign,
                        scale: None,
                        notation: bound.notation,
                        ty: *expected,
                        resolved: false,
                    });
                }
                Ok(())
            }
            h::Pattern::List(elements, rest) => {
                let element = self.env.infer.fresh();
                self.unify_pattern_at(module, span, expected, &self.list_type(element))?;
                for pattern in elements {
                    self.pattern(module, pattern, &element, locals, span)?;
                }
                if let Some(rest) = rest {
                    self.pattern(module, rest, expected, locals, span)?;
                }
                Ok(())
            }
            h::Pattern::Ending(front, last) => {
                let element = self.env.infer.fresh();
                self.unify_pattern_at(module, span, expected, &self.list_type(element))?;
                self.pattern(module, front, expected, locals, span)?;
                for pattern in last {
                    self.pattern(module, pattern, &element, locals, span)?;
                }
                Ok(())
            }
            // An open pattern such as `{x, *}` accepts additional fields.
            h::Pattern::Record(fields, open) => {
                let field_types: Vec<_> = fields
                    .iter()
                    .map(|(name, _)| (*name, self.env.infer.fresh()))
                    .collect();
                let rest = open.then(|| self.env.infer.fresh());
                self.unify_pattern_at(
                    module,
                    span,
                    expected,
                    &Ty::record(field_types.clone(), rest),
                )?;
                for ((_, pattern), (_, ty)) in fields.iter().zip(field_types) {
                    self.pattern(module, pattern, &ty, locals, span)?;
                }
                Ok(())
            }
            h::Pattern::Tuple(members) => {
                let member_types: Vec<_> = members.iter().map(|_| self.env.infer.fresh()).collect();
                self.unify_pattern_at(module, span, expected, &Ty::tuple(member_types.clone()))?;
                for (member, ty) in members.iter().zip(&member_types) {
                    self.pattern(module, member, ty, locals, span)?;
                }
                Ok(())
            }
        }
    }
}
