use super::{
    Advised, BoundMember, BoundSite, Checker, ExpressionSite, HashSet, Mismatch, ModuleId,
    ModuleSite, PassError, Reach, Scheme, SuppliedArguments, Symbol, Ty, UNIT_BLOCK_NOTE, View,
    WrittenCall, callback_counts, counted, extra_arguments, failure, format_type_pair, free_scheme,
    free_variables, given, h, miscounted_callback, missing_arguments, show,
};

impl Checker<'_> {
    /// Use the signature's variable name to select a `where` member. A nullary
    /// member is a value and takes no argument list.
    pub(super) fn associated_call(
        &mut self,
        module: ModuleId,
        ExpressionSite { site, span }: ExpressionSite,
        head: &h::Expr,
        arguments: Option<&[h::Expr]>,
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<Ty, PassError> {
        let h::ExprKind::Associated(variable, member) = head.kind else {
            unreachable!("guarded")
        };
        let spelled = |checker: &Self| {
            format!(
                "{}.{}",
                checker.symbols.text(variable),
                checker.symbols.text(member)
            )
        };
        let Some(owner) = self.current_names.get(&variable).copied() else {
            return Err(failure(
                module,
                span,
                format!(
                    "`{}` names a type only in a signature's `where` bounds",
                    self.symbols.text(variable)
                ),
            ));
        };
        let Some(bound) = self
            .current
            .iter()
            .find(|bound| {
                bound.reach == Reach::Type && bound.member == member && bound.owner == owner
            })
            .copied()
        else {
            return Err(failure(
                module,
                span,
                format!("no `where` bound gives `{}`", spelled(self)),
            ));
        };
        let View::Function(parameters, result) = bound.ty.view() else {
            unreachable!("a bound's member is a function")
        };
        let arguments = match arguments {
            None if parameters.is_empty() => &[][..],
            Some([]) if parameters.is_empty() => {
                return Err(failure(
                    module,
                    span,
                    format!(
                        "`{}` is a value, not a function: write `{}`",
                        spelled(self),
                        spelled(self)
                    ),
                ));
            }
            None => {
                return Err(failure(
                    module,
                    span,
                    format!(
                        "a member a bound gives is called: write `{}(…)`",
                        spelled(self)
                    ),
                ));
            }
            Some(arguments) => arguments,
        };
        if parameters.len() != arguments.len() {
            return Err(failure(
                module,
                span,
                format!(
                    "`{}` takes {}, but {} given",
                    spelled(self),
                    counted(parameters.len(), "argument"),
                    given(arguments.len())
                ),
            ));
        }
        for (argument, parameter) in arguments.iter().zip(parameters.iter()) {
            let given = self.expr(module, argument, locals)?;
            self.unify_at(module, argument.span, &given, parameter)?;
        }
        self.bound_sites.push(BoundSite {
            site,
            binding: BoundMember { owner, member },
        });
        Ok(result)
    }

    /// Point at the mismatched argument and the definition declaring its type.
    pub(super) fn annotate_argument_error(
        &self,
        error: PassError,
        module: ModuleId,
        head: &h::Expr,
    ) -> PassError {
        let error = error.also(
            module,
            head.span,
            "arguments to this function are incorrect",
        );
        let defined = match head.kind {
            h::ExprKind::Global(global) => self.defined.get(&global),
            _ => None,
        };
        match defined {
            Some(&ModuleSite { module, span }) => error.also(module, span, "function defined here"),
            None => error,
        }
    }

    pub(super) fn miscounted_call(
        &mut self,
        module: ModuleId,
        WrittenCall {
            span,
            head,
            arguments,
            argument_types,
        }: WrittenCall<'_>,
        parameters: &[Ty],
    ) -> PassError {
        let (parameter_count, argument_count) = (parameters.len(), arguments.len());
        let name = match head.kind {
            h::ExprKind::Global(global) => Some(self.symbols.spelling(global)),
            _ => None,
        };
        let called = name.map_or_else(
            || "the function called".to_owned(),
            |name| format!("`{name}`"),
        );
        let message = format!(
            "{called} takes {}, but {} given",
            counted(parameter_count, "argument"),
            given(argument_count)
        );
        let error = failure(module, head.span, message);
        let name = name.unwrap_or("f");
        if argument_count > parameter_count {
            let extra: Vec<_> = arguments[parameter_count..]
                .iter()
                .zip(&argument_types[parameter_count..])
                .map(|(argument, ty)| (argument.span, show(self.infer.resolve(ty), self.symbols)))
                .collect();
            return extra_arguments(error, module, &extra);
        }
        let symbols = self.symbols;
        let missing: Vec<String> = self.infer.probe(|trial| {
            for (argument, parameter) in argument_types.iter().zip(parameters) {
                let _ = trial.unify(*argument, parameter);
            }
            parameters[argument_count..]
                .iter()
                .map(|parameter| show(trial.resolve(parameter), symbols))
                .collect()
        });
        let parenthesized = crate::ast::Span {
            start: head.span.end,
            end: span.end,
        };
        let error = missing_arguments(
            error,
            module,
            Some(parenthesized),
            SuppliedArguments {
                name,
                argument_count,
            },
            &missing,
        );
        if argument_count == 0 {
            return error;
        }
        // Suggest a lambda supplying the remaining arguments because calls are
        // fully applied.
        let rest: Vec<String> = if missing.len() == 1 {
            vec!["x".to_owned()]
        } else {
            (1..=missing.len()).map(|at| format!("x{at}")).collect()
        };
        let rest = rest.join(", ");
        let lambda = format!("|{rest}| {name}(…, {rest})");
        error.help(format!(
            "there is no partial application: to take the rest later, write a lambda, as `{lambda}`"
        ))
    }

    /// Unwrap the success of a `Result` and add its failure to the enclosing
    /// result join. A signed result accepts only its declared tags.
    pub(super) fn try_(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        value: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<Ty, PassError> {
        let marks = self.clause_marks.unwrap_or_else(|| self.marks());
        let operand_ty = self.expr(module, value, locals)?;
        let (ok, error) = (self.infer.fresh(), self.infer.fresh());
        let result = Ty::named(self.prelude.result, vec![ok, error]);
        self.unify_at(module, value.span, &operand_ty, &result)?;
        // Settle the operand first so the join sees the producer's own row.
        self.settle(marks)?;
        let Some(Some(join)) = self.return_joins.last().copied() else {
            return Err(failure(
                module,
                span,
                "a guard cannot use `?` to return early from a clause or lambda",
            ));
        };
        // An early `Err` counts as a result input.
        self.record_return_input(join);
        let join_ty = self.join_type(join);
        let answered_error = self.infer.fresh();
        let early_return_ty = Ty::named(
            self.prelude.result,
            vec![self.infer.fresh(), answered_error],
        );
        self.infer.unify(join_ty, early_return_ty).map_err(|_| {
            failure(
                module,
                span,
                format!(
                    "`?` can return an `Err` early, but this body returns `{}`",
                    show(self.infer.resolve(join_ty), self.symbols)
                ),
            )
            .help("return a `Result` from this body or match the value with `is`")
        })?;
        self.infer
            .subsume(error, answered_error)
            .map_err(|reason| failure(module, span, reason.describe(self.symbols)))?;
        Ok(ok)
    }

    pub(super) fn method_symbol(
        &self,
        module: ModuleId,
        span: crate::ast::Span,
        name: &str,
    ) -> Result<Symbol, PassError> {
        self.symbols
            .find(name)
            .ok_or_else(|| failure(module, span, format!("no method `{name}` is in scope")))
    }

    pub(super) fn unify_at(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        actual: &Ty,
        expected: &Ty,
    ) -> Result<(), PassError> {
        self.infer
            .unify(actual, expected)
            .map_err(|reason| self.mismatch(module, span, actual, expected, &reason))
    }

    /// Report the scrutinee's type as expected and the pattern's type as found.
    pub(super) fn unify_pattern_at(
        &mut self,
        module: ModuleId,
        span: crate::ast::Span,
        matched: &Ty,
        pattern: &Ty,
    ) -> Result<(), PassError> {
        self.unify_at(module, span, pattern, matched)
    }

    pub(super) fn mismatch(
        &self,
        module: ModuleId,
        span: crate::ast::Span,
        actual: &Ty,
        expected: &Ty,
        reason: &Mismatch,
    ) -> PassError {
        // A missing tag or field explains the mismatch directly.
        if let Mismatch::NotAmong { tags, .. } = reason {
            let error = failure(module, span, reason.describe(self.symbols));
            if reason.written_rest() {
                let them = if tags.len() == 1 { "it" } else { "them" };
                return error.help(format!(
                    "a body names only the tags its row writes: write {them} there, before the `*`"
                ));
            }
            return error;
        }
        let actual = self.infer.resolve(actual);
        if let Some(counts) = callback_counts(&self.infer.resolve(expected), &actual) {
            return miscounted_callback(module, span, counts);
        }
        let nothing = matches!(actual.view(), View::Record(fields, None) if fields.is_empty());
        let (expected, actual) =
            format_type_pair(self.infer.resolve(expected), actual, self.symbols);
        let error = failure(module, span, "mismatched types");
        let error = error.expected_found(expected, actual);
        let error = if nothing {
            error.note(UNIT_BLOCK_NOTE)
        } else {
            error
        };
        match reason {
            Mismatch::Reason("incompatible types") => error,
            _ => error.note(reason.describe(self.symbols)),
        }
    }

    pub(super) fn bool_type(&self) -> Ty {
        Ty::named(self.prelude.bool_, Vec::new())
    }

    pub(super) fn list_type(&self, element: Ty) -> Ty {
        Ty::named(self.prelude.list, vec![element])
    }

    pub(super) fn generalize(&self, ty: &Ty, fixed: &HashSet<u32>) -> Scheme {
        let ty = self.infer.resolve(ty);
        let mut variables = free_variables(ty);
        variables.retain(|variable| !fixed.contains(variable));
        Scheme { variables, ty }
    }

    /// Track names with free variables so generalization can find them cheaply.
    pub(super) fn set_value(&mut self, name: Symbol, scheme: Scheme) {
        if free_scheme(&scheme).is_empty() {
            self.open.remove(&name);
        } else {
            self.open.insert(name);
        }
        self.values.insert(name, scheme);
    }

    /// Leave variables free when definitions outside the current component
    /// refer to them.
    pub(super) fn fixed(&self, excluded: &HashSet<Symbol>) -> HashSet<u32> {
        self.open
            .iter()
            .filter(|name| !excluded.contains(name))
            .flat_map(|name| free_scheme(&self.values[name]))
            .collect()
    }
}
