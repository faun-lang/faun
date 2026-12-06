use super::{
    Advised, Checker, ClauseExpectation, ClauseJoin, ClauseType, Coverage, CoverageRow, Finish,
    JoinConstraint, JoinKind, Marks, ModuleId, PassError, PendingClosing, PendingNumeral,
    PendingTag, Scheme, Ty, UNIT_BLOCK_NOTE, View, collect_pattern_locals, counted, failure, h,
    show,
};

impl Checker<'_> {
    /// A clause of a definition of type `function`, answering `join`, or
    /// where none is given, a join of its own.
    pub(super) fn check_clause(
        &mut self,
        module: ModuleId,
        clause: &h::Clause,
        function: &Ty,
        join: Option<usize>,
    ) -> Result<(), PassError> {
        let marks = self.marks();
        let outer = self.clause_marks.replace(marks);
        let checked =
            self.check_clause_within(module, clause, ClauseExpectation { function, join }, marks);
        self.clause_marks = outer;
        checked
    }

    pub(super) fn check_clause_within(
        &mut self,
        module: ModuleId,
        clause: &h::Clause,
        ClauseExpectation { function, join }: ClauseExpectation<'_>,
        marks: Marks,
    ) -> Result<(), PassError> {
        self.clause_types.push(ClauseType {
            site: clause.site,
            ty: *function,
            bounds: self.current.clone(),
        });
        let View::Function(parameters, result) = self.infer.resolve(function).view() else {
            return Err(failure(module, clause.span, "definition is not a function"));
        };
        if parameters.len() != clause.patterns.len() {
            return Err(failure(
                module,
                clause.span,
                format!(
                    "clause takes {} but its signature takes {}",
                    counted(clause.patterns.len(), "pattern"),
                    counted(parameters.len(), "parameter")
                ),
            ));
        }
        let mut locals = vec![None; usize::try_from(clause.locals).expect("u32 fits usize")];
        for (pattern, parameter) in clause.patterns.iter().zip(parameters.iter()) {
            self.pattern(module, pattern, parameter, &mut locals, clause.span)?;
        }
        if let Some(guard) = &clause.guard {
            self.return_joins.push(None);
            let actual = self.expr(module, guard, &mut locals);
            self.return_joins.pop();
            let actual = actual?;
            self.unify_at(module, guard.span, &actual, &self.bool_type())?;
        }
        let own = join.is_none();
        let join_kind = JoinKind::Returns(self.written_result);
        let join = join.unwrap_or_else(|| self.join(module, clause.span, join_kind, result));
        self.return_joins.push(Some(join));
        let checked = self.clause_body(module, clause, &mut locals, ClauseJoin { join, marks });
        self.return_joins.pop();
        checked?;
        if own {
            self.close_join(join)?;
        }
        Ok(())
    }

    /// A body's bindings, each value checked and its pattern bound before
    /// the next, and what each waits on settled at its line.
    pub(super) fn bindings(
        &mut self,
        module: ModuleId,
        bindings: &[h::Binding],
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<(), PassError> {
        for binding in bindings {
            let marks = self.marks();
            let value = self.expr(module, &binding.value, locals)?;
            let mut bound = Vec::new();
            collect_pattern_locals(&binding.pattern, &mut bound);
            self.pattern(module, &binding.pattern, &value, locals, binding.value.span)
                .map_err(|mut error| {
                    // Arms on a line of their own, which the parser binds to
                    // `{}`: the arms answer otherwise, not a block.
                    let alone = matches!(&binding.pattern, h::Pattern::Record(fields, false) if fields.is_empty())
                        && matches!(binding.value.kind, h::ExprKind::Match(..));
                    if !alone {
                        return error;
                    }
                    error.advice().notes.retain(|note| note != UNIT_BLOCK_NOTE);
                    error.note("each arm in a standalone match either returns early or produces `{}`")
                })?;
            self.pending_closings.push(PendingClosing {
                module,
                span: binding.value.span,
                ty: value,
                rows: vec![CoverageRow {
                    pattern: binding.pattern.clone(),
                    coverage: Coverage::Unconditional,
                }],
            });
            self.finish_pending(marks, Finish::Binding)?;
            if matches!(self.infer.resolve(value).view(), View::Function(..)) {
                let message = "a function may only be passed straight into a call";
                return Err(failure(module, binding.value.span, message)
                    .label("bound here")
                    .note("a function cannot be bound, returned, or stored"));
            }
            for local in bound {
                let ty = locals[local.index()]
                    .as_ref()
                    .expect("pattern binding installs its local")
                    .ty;
                // A local holds one value, built once at one type, so it
                // is not generalized: a use at another type, a wider row
                // most of all, would read that value as something it is not.
                locals[local.index()] = Some(Scheme {
                    variables: Vec::new(),
                    ty,
                });
            }
        }
        Ok(())
    }

    /// A clause's bindings and answer, a way into `join`, which is on top
    /// of [`Self::return_joins`], and the marks of what the clause left pending.
    pub(super) fn clause_body(
        &mut self,
        module: ModuleId,
        clause: &h::Clause,
        locals: &mut Vec<Option<Scheme>>,
        ClauseJoin { join, marks }: ClauseJoin,
    ) -> Result<(), PassError> {
        self.bindings(module, &clause.body.bindings, locals)?;
        let actual = self.expr(module, &clause.body.result, locals)?;
        // What the answer's type waits on -- a method's receiver, a
        // constructor's pattern, a field read -- is settled first, so a
        // closed row it holds meets the signature's as that row, and is
        // widened, rather than the signature's row being taken for it.
        self.settle(marks)?;
        let body_result = &clause.body.result;
        self.add_join_input(
            join,
            module,
            body_result,
            &actual,
            JoinConstraint::Subsumed(body_result.site),
        )
    }

    /// A test's pattern at the type of what it tests, each name it binds
    /// at one type, as a binding's names are.
    pub(super) fn tested_pattern(
        &mut self,
        module: ModuleId,
        pattern: &h::Pattern,
        tested: &Ty,
        locals: &mut [Option<Scheme>],
        span: crate::ast::Span,
    ) -> Result<(), PassError> {
        self.pattern(module, pattern, tested, locals, span)?;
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

    #[allow(clippy::too_many_arguments)]
    pub(super) fn pattern(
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
            // Every alternative of an `|` binds the same local, at one type.
            h::Pattern::Bind(local) => {
                if let Some(bound) = &locals[local.index()] {
                    let bound = bound.ty;
                    return self.infer.unify(expected, bound).map_err(|_| {
                        let first = show(self.infer.resolve(bound), self.symbols);
                        let other = show(self.infer.resolve(expected), self.symbols);
                        let message = "the alternatives of this `|` bind a name at different types";
                        failure(module, span, message).label(format!(
                            "bound as `{first}` by one alternative and as `{other}` by another"
                        ))
                    });
                }
                locals[local.index()] = Some(Scheme {
                    variables: Vec::new(),
                    ty: *expected,
                });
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
                let Some(scheme) = self.constructors.get(constructor).cloned() else {
                    return Err(failure(module, span, "constructor has no declared type"));
                };
                let ty = self.infer.instantiate(&scheme);
                let (parameters, result) = match ty.view() {
                    View::Function(parameters, result) => (parameters, result),
                    _ => (&[][..], ty),
                };
                if fields.len() != parameters.len() {
                    return Err(failure(
                        module,
                        span,
                        "constructor pattern has the wrong number of fields",
                    ));
                }
                self.unify_pattern_at(module, span, expected, &result)?;
                for (field, parameter) in fields.iter().zip(parameters.iter()) {
                    self.pattern(module, field, parameter, locals, span)?;
                }
                Ok(())
            }
            // A claimed word's reading is the scrutinee's type to decide.
            h::Pattern::Dual(dual, fields) => {
                let field_types: Vec<_> = fields.iter().map(|_| self.infer.fresh()).collect();
                self.pending_tags.push(PendingTag {
                    module,
                    span,
                    dual: dual.clone(),
                    fields: Some(field_types.clone()),
                    field_sites: Vec::new(),
                    result: *expected,
                    resolved: false,
                });
                for (field, ty) in fields.iter().zip(&field_types) {
                    self.pattern(module, field, ty, locals, span)?;
                }
                Ok(())
            }
            // A tag pattern says the scrutinee is a row holding this tag.
            h::Pattern::Tag(label, fields) => {
                let field_types: Vec<_> = fields.iter().map(|_| self.infer.fresh()).collect();
                let row = Ty::variants(
                    vec![(*label, field_types.clone())],
                    Some(self.infer.fresh()),
                );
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
                self.pending_numerals.push(PendingNumeral {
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
                for bound in start.iter().chain(end) {
                    self.pending_numerals.push(PendingNumeral {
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
                let element = self.infer.fresh();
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
                let element = self.infer.fresh();
                self.unify_pattern_at(module, span, expected, &self.list_type(element))?;
                self.pattern(module, front, expected, locals, span)?;
                for pattern in last {
                    self.pattern(module, pattern, &element, locals, span)?;
                }
                Ok(())
            }
            // `{x, *}` names some fields and takes a record with any others.
            h::Pattern::Record(fields, open) => {
                let field_types: Vec<_> = fields
                    .iter()
                    .map(|(name, _)| (*name, self.infer.fresh()))
                    .collect();
                let rest = open.then(|| self.infer.fresh());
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
                let member_types: Vec<_> = members.iter().map(|_| self.infer.fresh()).collect();
                self.unify_pattern_at(module, span, expected, &Ty::tuple(member_types.clone()))?;
                for (member, ty) in members.iter().zip(&member_types) {
                    self.pattern(module, member, ty, locals, span)?;
                }
                Ok(())
            }
        }
    }
}
