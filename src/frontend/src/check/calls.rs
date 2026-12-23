use super::{
    Advised, BoundMember, BoundSite, Callee, Cause, Checker, ExpressionSite, HashSet, Mismatch,
    ModuleId, ModuleSite, PassError, Reach, Scheme, SuppliedArguments, Symbol, Ty, TypePair,
    UNIT_BLOCK_NOTE, View, WrittenCall, callback_counts, counted, extra_arguments, free_scheme,
    free_variables, given, h, miscounted_callback, missing_arguments, n, show, show_pair,
};
use crate::ast::Arrow;
use crate::ast::Span;
use crate::diagnostic::{Piece, Rewrite, with_article};
use crate::spelling::closest;
use crate::unimported::UnimportedConstructor;

#[derive(Clone, Copy)]
pub(super) struct PassedArguments<'a> {
    pub(super) callee: Callee,
    pub(super) spans: &'a [Span],
    pub(super) types: &'a [Ty],
    pub(super) parameters: &'a [Ty],
}

struct WrongArgument {
    at: usize,
    label: String,
}

/// Why a tag is not a constructor of the declared type expected of it.
pub(super) enum MissingConstructor<'a> {
    Undeclared { owner: Symbol, tag: Symbol },
    Unimported(&'a UnimportedConstructor),
}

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
        let h::ExprKind::Associated(associated) = &head.kind else {
            unreachable!("guarded")
        };
        let h::AssociatedMember {
            variable,
            variable_span,
            member,
            ref similar,
        } = **associated;
        let spelled = |checker: &Self| {
            format!(
                "{}.{}",
                checker.symbols.text(variable),
                checker.symbols.text(member)
            )
        };
        let Some(owner) = self.names.variables.get(&variable).copied() else {
            let message = format!("unknown name `{}`", self.symbols.text(variable));
            let error = PassError::at(module, variable_span, message);
            return Err(match similar {
                Some(similar) => error.did_you_mean(Some(similar)),
                None => error.note(
                    "a type variable is in scope only where the signature's `where` bounds it",
                ),
            });
        };
        let Some(bound) = self
            .work
            .current
            .iter()
            .find(|bound| {
                bound.reach == Reach::Type && bound.member == member && bound.owner == owner
            })
            .copied()
        else {
            let name = self.symbols.text(variable);
            let member = self.symbols.text(member);
            let message = format!("type variable `{name}` has no member `{member}`");
            return Err(PassError::at(module, span, message).help(format!(
                "add a bound to the signature's `where`: `{name}.{member} : …`"
            )));
        };
        let View::Function(parameters, result) = bound.ty.view() else {
            unreachable!("a bound's member is a function")
        };
        let arguments = match arguments {
            None if parameters.is_empty() => &[][..],
            Some([]) if parameters.is_empty() => {
                let spelled = spelled(self);
                let message = format!("`{spelled}` is a value, not a function");
                return Err(PassError::at(module, span, message)
                    .help(format!("remove the parentheses: `{spelled}`")));
            }
            None => {
                let spelled = spelled(self);
                let message = format!("`{spelled}` is a function, not a value");
                return Err(
                    PassError::at(module, span, message).help(format!("call it: `{spelled}(…)`"))
                );
            }
            Some(arguments) => arguments,
        };
        if parameters.len() != arguments.len() {
            return Err(PassError::at(
                module,
                head.span,
                format!(
                    "`{}` takes {}, but {} given",
                    spelled(self),
                    counted(parameters.len(), "argument"),
                    given(arguments.len())
                ),
            ));
        }
        for (at, (argument, parameter)) in arguments.iter().zip(parameters).enumerate() {
            let given = self.expr(module, argument, locals)?;
            let cause = Callee::of(head).argument(at, arguments.len());
            self.expect_type(module, argument, &given, parameter, cause)?;
        }
        self.work.bound_sites.push(BoundSite {
            site,
            binding: BoundMember { owner, member },
        });
        Ok(result)
    }

    pub(super) fn call(
        &mut self,
        module: ModuleId,
        ExpressionSite { site, span }: ExpressionSite,
        head: &h::Expr,
        arguments: &[h::Expr],
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<Ty, PassError> {
        let head_type = self.expr(module, head, locals)?;
        let callee = Callee::of(head);
        if let h::ExprKind::Constructor(constructor) = head.kind {
            self.construct_update(arguments, constructor);
        }
        let mut argument_types = Vec::with_capacity(arguments.len());
        for (at, argument) in arguments.iter().enumerate() {
            let ty = self.expr(module, argument, locals)?;
            self.record_cause(module, argument, &ty, callee.argument(at, arguments.len()));
            argument_types.push(ty);
        }
        let resolved = self.env.infer.resolve(head_type);
        let call = WrittenCall {
            span,
            head,
            arguments,
            argument_types: &argument_types,
        };
        match resolved.view() {
            View::Function(parameters, _) if parameters.len() != arguments.len() => {
                if self.sites.is_build(site) {
                    return Err(self.miscounted_builder(module, head, parameters.len()));
                }
                Err(self.miscounted_call(module, call, parameters))
            }
            // Report a mismatched argument at its own span when the callee's
            // type is known.
            View::Function(parameters, result) => {
                for (at, argument) in arguments.iter().enumerate() {
                    let (ty, parameter) = (argument_types[at], parameters[at]);
                    self.env.infer.unify(ty, parameter).map_err(|reason| {
                        if let Some(field) = self.sites.built_field(argument.site) {
                            return self.built_field_mismatch(
                                module,
                                head,
                                argument,
                                field,
                                (ty, parameter),
                            );
                        }
                        let error = self.mismatch_in(module, argument, &ty, &parameter, &reason);
                        let spans: Vec<_> =
                            arguments.iter().map(|argument| argument.span).collect();
                        let passed = PassedArguments {
                            callee,
                            spans: &spans,
                            types: &argument_types,
                            parameters,
                        };
                        let error = self.argument_mismatch(module, error, passed, at);
                        self.passed_to_reader(error, callee, passed, at, result)
                    })?;
                }
                Ok(result)
            }
            View::Var(_) => {
                let result = self.env.infer.fresh();
                let function = Ty::function(argument_types, Arrow::Pure, result);
                self.unify_at(module, span, &function, &head_type)?;
                Ok(result)
            }
            _ => {
                let shown = show(resolved, &self.names);
                let message = format!("this value is {}, not a function", with_article(&shown));
                Err(PassError::at(module, head.span, message))
            }
        }
    }

    /// Explain `error`, which is about the argument at `at`. If others are
    /// wrong too, report them all at once.
    pub(super) fn argument_mismatch(
        &mut self,
        module: ModuleId,
        error: PassError,
        passed: PassedArguments<'_>,
        at: usize,
    ) -> PassError {
        let PassedArguments { callee, spans, .. } = passed;
        let wrong: Vec<WrongArgument> = (0..spans.len())
            .filter_map(|at| {
                let label = self.wrong_argument(module, passed, at)?;
                Some(WrongArgument { at, label })
            })
            .collect();
        let [before @ .., last] = &wrong[..] else {
            return error;
        };
        let Some(first) = before.first() else {
            return self.explain(error, module, callee.argument(at, spans.len()), None);
        };
        let error = PassError::at(module, spans[first.at], "mismatched types").label(&first.label);
        let error = wrong[1..].iter().fold(error, |error, other| {
            error.also(module, spans[other.at], &other.label)
        });
        let positions: Vec<_> = before
            .iter()
            .map(|argument| (argument.at + 1).to_string())
            .collect();
        let label = format!(
            "this {} needs other types for arguments {} and {}",
            callee.kind.noun(),
            positions.join(", "),
            last.at + 1
        );
        self.point_at_callee(error, module, callee, label)
    }

    /// A declared type passed where an unsigned definition's field reads
    /// made the parameter a record. A definition that returns a record
    /// built from the one passed, as an update does, would not take the
    /// type with a signature either.
    fn passed_to_reader(
        &self,
        error: PassError,
        callee: Callee,
        PassedArguments {
            types, parameters, ..
        }: PassedArguments<'_>,
        at: usize,
        result: Ty,
    ) -> PassError {
        let Some(definition) = callee.definition.filter(|name| self.is_unsigned(*name)) else {
            return error;
        };
        let View::Named(owner, _) = self.env.infer.resolve(types[at]).view() else {
            return error;
        };
        let View::Record(read, Some(rest)) = self.env.infer.resolve(parameters[at]).view() else {
            return error;
        };
        let returned = free_variables(self.env.infer.resolve(result));
        if free_variables(self.env.infer.resolve(rest))
            .iter()
            .any(|variable| returned.contains(variable))
        {
            return error;
        }
        let Some(fields) = self.wrapper_fields(owner) else {
            return error;
        };
        if !read.iter().all(|(name, _)| fields.contains(name)) {
            return error;
        }
        let name = self.symbols.spelling(definition);
        let owner = self.symbols.spelling(owner);
        let written: Vec<&str> = (0..parameters.len())
            .map(|other| if other == at { owner } else { "_" })
            .collect();
        let parameters = match written.as_slice() {
            [one] => (*one).to_owned(),
            all => format!("({})", all.join(", ")),
        };
        let arrow = match Arrow::of_name(name) {
            Arrow::Pure => "->",
            Arrow::Effect => "=>",
        };
        error
            .note(format!(
                "`{name}` reads fields of a record, and {} is not a record",
                with_article(owner)
            ))
            .help(format!(
                "give `{name}` a signature naming the type, `{name} : {parameters} {arrow} _`, or read the field where the type is known and pass it"
            ))
    }

    pub(super) fn is_unsigned(&self, definition: Symbol) -> bool {
        self.program
            .functions
            .iter()
            .any(|function| function.name == definition && function.signature.is_none())
    }

    /// The fields of the record a wrapper type holds.
    fn wrapper_fields(&self, owner: Symbol) -> Option<Vec<Symbol>> {
        let constructor = self.declaration(owner)?.wrapper.as_ref()?.constructor;
        let View::Function(fields, _) = self.env.constructors.get(&constructor)?.ty.view() else {
            return None;
        };
        fields.iter().find_map(|field| match field.view() {
            View::Record(fields, None) => Some(fields.iter().map(|(name, _)| *name).collect()),
            _ => None,
        })
    }

    /// Say what is wrong with the argument at `at`, if anything is.
    fn wrong_argument(
        &mut self,
        module: ModuleId,
        PassedArguments {
            spans,
            types,
            parameters,
            ..
        }: PassedArguments<'_>,
        at: usize,
    ) -> Option<String> {
        let (span, actual, parameter) = (spans[at], types[at], parameters[at]);
        let fitted = self.env.infer.probe(|trial| {
            let fits = trial.unify(actual, parameter).is_ok();
            fits.then(|| trial.resolve(parameter))
        });
        let Some(expected) = fitted else {
            let expected = self.env.infer.resolve(parameter);
            let TypePair { expected, found } =
                show_pair(expected, self.env.infer.resolve(actual), &self.names);
            return Some(format!("expected `{expected}`, found `{found}`"));
        };
        (self.is_numeral(ModuleSite { module, span }) && !self.is_numeric(expected)).then(|| {
            let expected = show(expected, &self.names);
            format!("expected `{expected}`, found a numeral")
        })
    }

    pub(super) fn is_numeral(&self, ModuleSite { module, span }: ModuleSite) -> bool {
        self.work
            .pending_numerals
            .iter()
            .any(|numeral| numeral.module == module && numeral.span == span)
    }

    /// Whether a numeral of some form can have this type.
    pub(super) fn is_numeric(&self, ty: Ty) -> bool {
        match ty.view() {
            View::Var(_) | View::Rigid(_) => true,
            View::Named(name, []) => {
                self.takes_integer_numeral(ty)
                    || self.prelude.floats.iter().any(|float| float.ty == name)
            }
            _ => false,
        }
    }

    pub(super) fn takes_integer_numeral(&self, ty: Ty) -> bool {
        match ty.view() {
            View::Named(name, []) => {
                name == self.prelude.nat
                    || name == self.prelude.int
                    || self.prelude.words.iter().any(|word| word.ty == name)
            }
            View::Var(_) | View::Rigid(_) => true,
            _ => false,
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
            h::ExprKind::Global(name) | h::ExprKind::Constructor(name) => {
                Some(self.symbols.spelling(name))
            }
            _ => None,
        };
        let (called, noun) = match (&head.kind, name) {
            (h::ExprKind::Constructor(_), Some(name)) => (format!("constructor `{name}`"), "field"),
            (_, Some(name)) => (format!("`{name}`"), "argument"),
            (_, None) => ("this function".to_owned(), "argument"),
        };
        let message = format!(
            "{called} takes {}, but {} given",
            counted(parameter_count, noun),
            given(argument_count)
        );
        let error = PassError::at(module, head.span, message);
        if let Some(regrouped) = self.regrouped(head, arguments, argument_types, parameters) {
            return error.rewritten(regrouped);
        }
        if argument_count > parameter_count {
            let extra: Vec<_> = arguments[parameter_count..]
                .iter()
                .zip(&argument_types[parameter_count..])
                .map(|(argument, ty)| {
                    (argument.span, show(self.env.infer.resolve(ty), &self.names))
                })
                .collect();
            return extra_arguments(error, module, &extra);
        }
        let names = &self.names;
        let missing: Vec<String> = self.env.infer.probe(|trial| {
            for (argument, parameter) in argument_types.iter().zip(parameters) {
                let _ = trial.unify(*argument, parameter);
            }
            parameters[argument_count..]
                .iter()
                .map(|parameter| show(trial.resolve(parameter), names))
                .collect()
        });
        let parenthesized = Span {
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
        let Some(name) = name.filter(|_| argument_count > 0) else {
            return error;
        };
        if let ([argument], 3) = (arguments, parameter_count)
            && matches!(&argument.kind, h::ExprKind::Record(fields) if fields.len() > 1)
        {
            return error.help(format!(
                "to build the record a field at a time, write `{name}.{{…}}`"
            ));
        }
        let rest: Vec<String> = if missing.len() == 1 {
            vec!["x".to_owned()]
        } else {
            (1..=missing.len()).map(|at| format!("x{at}")).collect()
        };
        let rest = rest.join(", ");
        let lambda = format!("|{rest}| {name}(…, {rest})");
        error.help(format!("write a lambda to pass the rest later: `{lambda}`"))
    }

    /// The call with its arguments as one tuple, or with a tuple's parts as
    /// its arguments, where the function takes them so.
    fn regrouped(
        &self,
        head: &h::Expr,
        arguments: &[h::Expr],
        argument_types: &[Ty],
        parameters: &[Ty],
    ) -> Option<Rewrite> {
        let fits = |given: &[Ty], taken: &[Ty]| {
            given.len() == taken.len()
                && given
                    .iter()
                    .zip(taken)
                    .all(|(given, taken)| self.could_be(*given, *taken))
        };
        if let [parameter] = parameters
            && let View::Tuple(members) = self.env.infer.resolve(parameter).view()
            && fits(argument_types, members)
        {
            let (first, last) = (arguments.first()?, arguments.last()?);
            return Some(Rewrite {
                help: "pass one tuple".to_owned(),
                code: vec![
                    Piece::Source(head.span),
                    Piece::text("(("),
                    Piece::Source(first.span.through(last.span)),
                    Piece::text("))"),
                ],
            });
        }
        let ([argument], [given]) = (arguments, argument_types) else {
            return None;
        };
        let View::Tuple(members) = self.env.infer.resolve(given).view() else {
            return None;
        };
        if !fits(members, parameters) {
            return None;
        }
        if matches!(argument.kind, h::ExprKind::Tuple(_)) {
            return Some(Rewrite {
                help: "pass the tuple's parts".to_owned(),
                code: vec![Piece::Source(head.span), Piece::Source(argument.span)],
            });
        }
        let names: Vec<String> = (1..=members.len()).map(|at| format!("x{at}")).collect();
        Some(Rewrite {
            help: "destructure the tuple, then pass its parts".to_owned(),
            code: vec![
                Piece::Text(format!("({}) = ", names.join(", "))),
                Piece::Source(argument.span),
            ],
        })
    }

    /// Unwrap the success of a `Result` and add its failure to the enclosing
    /// result join. A signed result accepts only its declared tags.
    pub(super) fn try_(
        &mut self,
        module: ModuleId,
        span: Span,
        value: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<Ty, PassError> {
        let marks = self.work.clause_marks.unwrap_or_else(|| self.marks());
        let operand_ty = self.expr(module, value, locals)?;
        let (ok, error) = (self.env.infer.fresh(), self.env.infer.fresh());
        let result = Ty::named(self.prelude.result, vec![ok, error]);
        self.expect_type(module, value, &operand_ty, &result, Cause::QuestionMark)?;
        // Settle the operand first so the join sees the producer's own row.
        self.settle(marks)?;
        let Some(Some(join)) = self.work.return_joins.last().copied() else {
            return Err(
                PassError::at(module, span, "this guard cannot return early with `?`")
                    .help("match the `Result` in the clause's body"),
            );
        };
        // An early `Error` counts as a result input.
        self.record_try(join, span);
        let join_ty = self.join_type(join);
        let returned_error = self.env.infer.fresh();
        let unknown = self.env.infer.fresh();
        let early_return_ty = Ty::named(self.prelude.result, vec![unknown, returned_error]);
        self.env
            .infer
            .unify(join_ty, early_return_ty)
            .map_err(|_| {
                if self.is_expectation(join) {
                    return PassError::at(module, span, "`?` cannot return early from an `expect`")
                        .help("compare the whole `Result`: `result.map(f) == Ok(value)`");
                }
                PassError::at(
                    module,
                    span,
                    format!(
                        "`?` can return an `Error` early, but this body returns `{}`",
                        show(self.env.infer.resolve(join_ty), &self.names)
                    ),
                )
                .help("return a `Result` from this body or match the value with `is`")
            })?;
        self.env
            .infer
            .subsume(error, returned_error)
            .map_err(|reason| {
                let returned = Ty::named(self.prelude.result, vec![unknown, error]);
                let error = self
                    .mismatch(module, span, &returned, &join_ty, &reason)
                    .note("`?` returns an `Error` early from this body");
                self.explain(error, module, Cause::Join(join), None)
            })?;
        Ok(ok)
    }

    pub(super) fn method_symbol(
        &self,
        module: ModuleId,
        span: Span,
        name: &str,
    ) -> Result<Symbol, PassError> {
        self.symbols
            .find(name)
            .ok_or_else(|| PassError::at(module, span, format!("unknown method `{name}`")))
    }

    pub(super) fn unify_at(
        &mut self,
        module: ModuleId,
        span: Span,
        actual: &Ty,
        expected: &Ty,
    ) -> Result<(), PassError> {
        self.env
            .infer
            .unify(actual, expected)
            .map_err(|reason| self.mismatch(module, span, actual, expected, &reason))
    }

    /// Report the scrutinee's type as expected and the pattern's type as found.
    pub(super) fn unify_pattern_at(
        &mut self,
        module: ModuleId,
        span: Span,
        matched: &Ty,
        pattern: &Ty,
    ) -> Result<(), PassError> {
        self.unify_at(module, span, pattern, matched)
            .map_err(|error| self.explain_recorded(error, ModuleSite { module, span }, None))
    }

    pub(super) fn mismatch(
        &self,
        module: ModuleId,
        span: Span,
        actual: &Ty,
        expected: &Ty,
        reason: &Mismatch,
    ) -> PassError {
        // A missing tag or field explains the mismatch directly.
        if let Mismatch::NotAmong { tags, row } = reason {
            let error = PassError::at(module, span, reason.describe(&self.names));
            if let [tag] = tags[..]
                && let Some(similar) = self.similar_entry(tag, *row)
            {
                return error.did_you_mean(Some(similar));
            }
            if reason.written_rest() {
                let tags: Vec<_> = tags
                    .iter()
                    .map(|tag| format!("`{}`", self.symbols.spelling(*tag)))
                    .collect();
                return error
                    .note("the caller chooses the tags that `*` stands for")
                    .help(format!(
                        "add {} to the row, before the `*`",
                        tags.join(" and ")
                    ));
            }
            return error;
        }
        match self.missing_constructor(module, actual, expected) {
            Some(MissingConstructor::Unimported(unimported)) => {
                return self.not_imported(ModuleSite { module, span }, unimported);
            }
            Some(MissingConstructor::Undeclared { owner, tag }) => {
                let message = format!(
                    "type `{}` has no constructor `{}`",
                    self.symbols.spelling(owner),
                    self.symbols.text(tag)
                );
                return PassError::at(module, span, message)
                    .did_you_mean(self.similar_constructor(module, owner, tag));
            }
            None => {}
        }
        let actual = self.env.infer.resolve(actual);
        let types = [actual, self.env.infer.resolve(expected)];
        if let Some(counts) = callback_counts(&self.env.infer.resolve(expected), &actual) {
            return miscounted_callback(module, span, counts);
        }
        let nothing = matches!(actual.view(), View::Record(fields, None) if fields.is_empty());
        let TypePair { expected, found } =
            show_pair(self.env.infer.resolve(expected), actual, &self.names);
        if let Some(error) = self.point_left_out(ModuleSite { module, span }, Some(types[1])) {
            return error;
        }
        let error = PassError::at(module, span, "mismatched types").expected_found(expected, found);
        if let Some(error) = self.unimported_in_mismatch(&error, module, types, reason) {
            return error;
        }
        if let Some(error) = self.unimported_word(module, span, types) {
            return error;
        }
        let error = self.owned_in_mismatch(error, module, types);
        let error = if nothing && self.ends_empty(ModuleSite { module, span }) {
            error.note(UNIT_BLOCK_NOTE)
        } else {
            error
        };
        let [actual, expected] = types;
        let variable = types.into_iter().find_map(|ty| self.names.variable(ty));
        if let Some(error) =
            variable.and_then(|variable| self.meant_as_type(error.clone(), variable))
        {
            return error;
        }
        let error = self.convert(error, actual, expected);
        match reason {
            Mismatch::Reason("incompatible types") => error,
            _ => error.note(reason.describe(&self.names)),
        }
    }

    /// Whether the marked code is a block that returns `{}` for want of a last
    /// value.
    fn ends_empty(&self, at: ModuleSite) -> bool {
        self.program
            .find_expression(at.module, |expression| {
                expression.span == at.span && self.sites.ends_empty(expression)
            })
            .is_some()
    }

    fn similar_entry(&self, name: Symbol, row: Ty) -> Option<&str> {
        let entries: Vec<Symbol> = match self.env.infer.resolve(row).view() {
            View::Record(fields, _) => fields.iter().map(|(field, _)| *field).collect(),
            View::Variants(tags, _) => tags.iter().map(|(tag, _)| *tag).collect(),
            _ => return None,
        };
        let entries = entries
            .into_iter()
            .map(|entry| self.symbols.spelling(entry));
        closest(self.symbols.spelling(name), entries)
    }

    /// A capitalized name that is not a constructor in scope is a structural
    /// tag, so a misspelled or unimported constructor only fails to match the
    /// declared type expected of it.
    pub(super) fn missing_constructor(
        &self,
        module: ModuleId,
        actual: &Ty,
        expected: &Ty,
    ) -> Option<MissingConstructor<'_>> {
        let View::Variants([(tag, _)], _) = self.env.infer.resolve(actual).view() else {
            return None;
        };
        let View::Named(owner, _) = self.env.infer.resolve(expected).view() else {
            return None;
        };
        let tag = *tag;
        if let Some(unimported) = self.unimported_constructor(module, owner, tag) {
            return Some(MissingConstructor::Unimported(unimported));
        }
        let declared = &self.declaration(owner)?.constructors;
        let spelled = self.symbols.text(tag);
        let missing = !declared.is_empty()
            && declared
                .iter()
                .all(|constructor| self.symbols.spelling(constructor.name) != spelled);
        missing.then_some(MissingConstructor::Undeclared { owner, tag })
    }

    /// Suggest only what the module can name: a type may keep its constructors
    /// to itself.
    fn similar_constructor(&self, module: ModuleId, owner: Symbol, tag: Symbol) -> Option<&str> {
        let visible = &self.program.visible_constructors[&module];
        let constructors = self
            .declaration(owner)?
            .constructors
            .iter()
            .filter(|constructor| visible.contains(&constructor.name))
            .map(|constructor| self.symbols.spelling(constructor.name));
        closest(self.symbols.text(tag), constructors)
    }

    pub(super) fn declaration(&self, owner: Symbol) -> Option<&n::Data> {
        self.program
            .data
            .get(&owner)
            .or_else(|| self.earlier.get(&owner))
    }

    pub(super) fn bool_type(&self) -> Ty {
        Ty::named(self.prelude.bool_, Vec::new())
    }

    pub(super) fn list_type(&self, element: Ty) -> Ty {
        Ty::named(self.prelude.list, vec![element])
    }

    pub(super) fn generalize(&self, ty: &Ty, fixed: &HashSet<u32>) -> Scheme {
        let ty = self.env.infer.resolve(ty);
        let mut variables = free_variables(ty);
        variables.retain(|variable| !fixed.contains(variable));
        Scheme { variables, ty }
    }

    /// Track names with free variables so generalization can find them cheaply.
    pub(super) fn set_value(&mut self, name: Symbol, scheme: Scheme) {
        if free_scheme(&scheme).is_empty() {
            self.env.open.remove(&name);
        } else {
            self.env.open.insert(name);
        }
        self.env.values.insert(name, scheme);
    }

    /// Leave variables free when definitions outside the current component
    /// refer to them, and in a top-level value, which is never generic.
    pub(super) fn fixed(&self, excluded: &HashSet<Symbol>) -> HashSet<u32> {
        self.env
            .open
            .iter()
            .filter(|name| !excluded.contains(name) || self.work.held.contains(name))
            .flat_map(|name| {
                let scheme = &self.env.values[name];
                // A held value's type is still its provisional one, which
                // inference has since linked to what its body built.
                free_variables(self.env.infer.resolve(scheme.ty))
                    .into_iter()
                    .filter(|variable| !scheme.variables.contains(variable))
            })
            .collect()
    }
}
