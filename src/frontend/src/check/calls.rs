use super::{
    BoundMember, BoundSite, Callee, Cause, Checker, ExpressionSite, HashSet, LEAVING_GUARD,
    Mismatch, ModuleId, ModuleSite, PassError, Reach, Scheme, Symbol, Ty, TypePair, View,
    WrittenCall, callback_counts, free_scheme, free_variables, h, n, show, show_mismatch,
    show_pair,
};
use crate::ast::Arrow;
use crate::ast::Span;
use crate::check::components::binary_member;
use crate::check::unimported::constructor_names;
use crate::diagnostic::{HasAdvice, Message, Rewrite, defect};
use crate::spelling::{self, closest};
use crate::unimported::UnimportedConstructor;
use faun_diagnostics::calls::{
    self, Called, ExtraArgument, FieldReader, MissingArguments, WrongArgument,
};
use faun_diagnostics::types::Expectation;
use faun_diagnostics::{constructors, functions, methods, returns, types};

#[derive(Clone, Copy)]
pub(super) struct PassedArguments<'a> {
    pub(super) callee: Callee,
    pub(super) spans: &'a [Span],
    pub(super) types: &'a [Ty],
    pub(super) parameters: &'a [Ty],
}

/// The reason that a tag isn't a constructor of the declared type expected
/// there.
pub(super) enum MissingConstructor<'a> {
    Undeclared { owner: Symbol, tag: Symbol },
    Unimported(&'a UnimportedConstructor),
}

impl Checker<'_> {
    /// Checks the use of a `where` member such as `a.empty`. The type
    /// variable's name in the signature selects the member. A member without
    /// parameters is a value and takes no argument list.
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
            let error = methods::unknown_variable(self.symbols.text(variable), similar.as_deref());
            return Err(error.at(module, variable_span));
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
            let taken = self.work.current.iter().find_map(|bound| {
                let is_method =
                    bound.reach != Reach::Type && bound.member == member && bound.owner == owner;
                match bound.ty.view() {
                    View::Function(taken, _) if is_method => Some(taken.len()),
                    _ => None,
                }
            });
            let name = self.symbols.text(variable);
            let member = self.symbols.text(member);
            return Err(match (taken, arguments) {
                (Some(_), Some([receiver, rest @ ..])) => {
                    let rest = rest.first().map(|first| Span {
                        start: first.span.start,
                        end: span.end,
                    });
                    return Err(methods::method_of_variable_called(name, member)
                        .at(module, span)
                        .rewritten(methods::call_on_first(receiver.span, member, rest)));
                }
                (Some(taken), _) => methods::method_of_variable_passed(name, member, taken),
                (None, _) => methods::unbounded_member(name, member),
            }
            .at(module, span));
        };
        let View::Function(parameters, result) = bound.ty.view() else {
            unreachable!("a bound's member is a function")
        };
        let arguments = match arguments {
            None if parameters.is_empty() => &[][..],
            Some([]) if parameters.is_empty() => {
                return Err(calls::value_called(&spelled(self)).at(module, span));
            }
            None => return Err(calls::function_uncalled(&spelled(self)).at(module, span)),
            Some(arguments) => arguments,
        };
        if parameters.len() != arguments.len() {
            let mut argument_types = Vec::with_capacity(arguments.len());
            for argument in arguments {
                argument_types.push(self.expr(module, argument, locals)?);
            }
            let call = WrittenCall {
                span,
                head,
                arguments,
                argument_types: &argument_types,
            };
            return Err(self.miscounted_call(module, call, parameters));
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
                Err(calls::not_a_function(&shown).at(module, head.span))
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
            .filter_map(|at| self.wrong_argument(module, passed, at))
            .collect();
        match wrong.len() {
            0 => error,
            1 => self.explain(error, module, callee.argument(at, spans.len()), None),
            _ => calls::wrong_arguments(self.written_callee(callee), &wrong),
        }
    }

    /// Suggests a signature if a declared type is passed to a definition
    /// without one. Reading fields of a parameter makes its inferred type a
    /// record, which doesn't accept the declared type.
    ///
    /// There is no suggestion if the definition returns a record built from its
    /// parameter, as an update does. With a signature, it still wouldn't accept
    /// the declared type.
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
        let function = self.symbols.spelling(definition);
        let reader = FieldReader {
            function,
            arrow: Arrow::of_name(function).text(),
            parameters: parameters.len(),
            at,
            passed: self.symbols.spelling(owner),
        };
        calls::reads_fields(error, reader)
    }

    pub(super) fn is_unsigned(&self, definition: Symbol) -> bool {
        self.program
            .functions
            .iter()
            .any(|function| function.name == definition && function.signature.is_none())
    }

    /// Returns the declared type `found` if the record it wraps has every field
    /// that `expected` reads.
    fn holder_of(&self, expected: Ty, found: Ty) -> Option<Symbol> {
        let (View::Record(read, _), View::Named(owner, _)) = (expected.view(), found.view()) else {
            return None;
        };
        let fields = self.wrapper_fields(owner)?;
        read.iter()
            .all(|(name, _)| fields.contains(name))
            .then_some(owner)
    }

    /// Returns the fields of the record that a wrapper type contains.
    fn wrapper_fields(&self, owner: Symbol) -> Option<Vec<Symbol>> {
        let constructor = self
            .declaration(owner)?
            .representation
            .wrapper()?
            .constructor;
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
    ) -> Option<WrongArgument> {
        let (span, actual, parameter) = (spans[at], types[at], parameters[at]);
        let written = ModuleSite { module, span };
        let wrong = |expected, found| WrongArgument {
            position: at + 1,
            at: written,
            expected,
            found,
        };
        let fitted = self.env.infer.probe(|trial| {
            let fits = trial.unify(actual, parameter).is_ok();
            fits.then(|| trial.resolve(parameter))
        });
        let Some(expected) = fitted else {
            let expected = self.env.infer.resolve(parameter);
            let TypePair { expected, found } =
                show_pair(expected, self.env.infer.resolve(actual), &self.names);
            return Some(wrong(expected, Some(found)));
        };
        (self.is_numeral(written) && !self.is_numeric(expected))
            .then(|| wrong(show(expected, &self.names), None))
    }

    pub(super) fn is_numeral(&self, ModuleSite { module, span }: ModuleSite) -> bool {
        self.work
            .pending_numerals
            .iter()
            .any(|numeral| numeral.module == module && numeral.span == span)
    }

    /// Returns whether some numeral, such as `1` or `1.5`, can have this type.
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
        let member;
        let called = match &head.kind {
            h::ExprKind::Global(name) => Called::Named(self.symbols.spelling(*name)),
            h::ExprKind::Constructor(name) => Called::Constructor(self.symbols.spelling(*name)),
            h::ExprKind::Associated(_) => {
                member = self.quoted(module, head.span);
                Called::Named(&member)
            }
            _ => Called::Unnamed,
        };
        let error =
            calls::miscounted(called, parameter_count, argument_count).at(module, head.span);
        if let Some(fields) = self.fields_to_write(module, head, arguments) {
            let Called::Constructor(name) = called else {
                unreachable!("a constructor takes the fields")
            };
            return calls::one_record(error, name, &fields);
        }
        if let Some(regrouped) = self.regrouped(head, arguments, argument_types, parameters) {
            return error.rewritten(regrouped);
        }
        if argument_count > parameter_count {
            let extra: Vec<_> = arguments[parameter_count..]
                .iter()
                .zip(&argument_types[parameter_count..])
                .map(|(argument, ty)| ExtraArgument {
                    at: ModuleSite {
                        module,
                        span: argument.span,
                    },
                    ty: show(self.env.infer.resolve(ty), &self.names),
                })
                .collect();
            return calls::extra_arguments(error, &extra);
        }
        let at = self.left_out(module, arguments, argument_types, parameters);
        let is_given = |position: &usize| !at.contains(position);
        let given_to = (0..parameter_count)
            .filter(is_given)
            .map(|at| parameters[at]);
        let names = &self.names;
        let missing: Vec<String> = self.env.infer.probe(|trial| {
            for (argument, parameter) in argument_types.iter().zip(given_to) {
                let _ = trial.unify(*argument, parameter);
            }
            at.iter()
                .map(|&at| show(trial.resolve(parameters[at]), names))
                .collect()
        });
        let parenthesized = Span {
            start: head.span.end,
            end: span.end,
        };
        let written = match head.kind {
            h::ExprKind::Global(_)
            | h::ExprKind::Constructor(_)
            | h::ExprKind::Local(_)
            | h::ExprKind::Associated(_) => Some(self.quoted(module, head.span)),
            _ => None,
        };
        let given: Vec<String> = arguments
            .iter()
            .map(|argument| self.quoted(module, argument.span))
            .collect();
        let error = calls::missing_arguments(
            error,
            MissingArguments {
                called,
                list: Some(ModuleSite {
                    module,
                    span: parenthesized,
                }),
                callee: written.as_deref(),
                given: &given,
                types: &missing,
                at: &at,
            },
        );
        let Some(name) = written.filter(|_| argument_count > 0) else {
            return error;
        };
        if let ([argument], 3) = (arguments, parameter_count)
            && matches!(&argument.kind, h::ExprKind::Record(fields) if fields.len() > 1)
        {
            return calls::suggest_builder(error, &name);
        }
        if at[0] == argument_count && self.is_passed(ModuleSite { module, span }) {
            return calls::pass_rest_later(error, &name, &given, missing.len());
        }
        error
    }

    /// Returns the positions of the parameters that a call with too few
    /// arguments leaves out. These are the last ones, unless the arguments fit
    /// only if others are left out.
    fn left_out(
        &self,
        module: ModuleId,
        arguments: &[h::Expr],
        argument_types: &[Ty],
        parameters: &[Ty],
    ) -> Vec<usize> {
        let (given, taken) = (arguments.len(), parameters.len());
        let could_take = |parameter: usize, argument: usize| {
            let written = ModuleSite {
                module,
                span: arguments[argument].span,
            };
            let parameter = self.env.infer.resolve(parameters[parameter]);
            self.could_be(argument_types[argument], parameter)
                && (!self.is_numeral(written) || self.is_numeric(parameter))
        };
        let last: Vec<usize> = (given..taken).collect();
        if (0..given).all(|at| could_take(at, at)) {
            return last;
        }
        // Give each argument the first parameter after the one before it that
        // could take it.
        let mut left_out = Vec::new();
        let mut argument = 0;
        for parameter in 0..taken {
            if argument < given && could_take(parameter, argument) {
                argument += 1;
            } else {
                left_out.push(parameter);
            }
        }
        if argument == given { left_out } else { last }
    }

    /// Returns whether the marked code is an argument of a call, where a lambda
    /// could replace it.
    fn is_passed(&self, ModuleSite { module, span }: ModuleSite) -> bool {
        let passes = |expression: &h::Expr| match &expression.kind {
            h::ExprKind::Call(head, arguments) => {
                !matches!(head.kind, h::ExprKind::Constructor(_) | h::ExprKind::Tag(_))
                    && arguments.iter().any(|argument| argument.span == span)
            }
            h::ExprKind::Method(_, _, _, arguments) => {
                arguments.iter().any(|argument| argument.span == span)
            }
            _ => false,
        };
        self.program.find_expression(module, passes).is_some()
    }

    /// Returns the fields of the record that the constructor `head` takes, in
    /// the order they are declared. If the call passes one argument for each
    /// field, the fields are paired with those values.
    fn fields_to_write(
        &self,
        module: ModuleId,
        head: &h::Expr,
        arguments: &[h::Expr],
    ) -> Option<Vec<(&str, String)>> {
        let h::ExprKind::Constructor(constructor) = head.kind else {
            return None;
        };
        let owner = self.constructor_owner(constructor)?;
        let data = self.declaration(owner)?;
        let h::Type::Record(fields, false) = &data.representation.wrapper()?.field else {
            return None;
        };
        let mut fields: Vec<_> = fields
            .iter()
            .map(|(field, _)| self.symbols.text(*field))
            .collect();
        let declared = self.declared_fields(data);
        fields.sort_by_key(|field| declared.iter().position(|name| name == field));
        let values = (arguments.len() == fields.len()).then_some(arguments);
        let written = fields.into_iter().enumerate().map(|(at, field)| {
            let value = values.map_or_else(
                || "…".to_owned(),
                |values| self.quoted(module, values[at].span),
            );
            (field, value)
        });
        Some(written.collect())
    }

    /// Suggests passing the arguments as one tuple, or the parts of a tuple as
    /// separate arguments, if that fits the function's parameters.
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
            return Some(calls::one_tuple(head.span, first.span.through(last.span)));
        }
        let ([argument], [given]) = (arguments, argument_types) else {
            return None;
        };
        let View::Tuple(members) = self.env.infer.resolve(given).view() else {
            return None;
        };
        // Suggest this even if a part has the wrong type. That is reported once
        // the parts are passed separately.
        if matches!(argument.kind, h::ExprKind::Tuple(_)) && members.len() == parameters.len() {
            return Some(calls::tuple_parts(head.span, argument.span));
        }
        fits(members, parameters).then(|| calls::destructured_tuple(argument.span, members.len()))
    }

    /// Checks `value?`. Its type is that of the value in `Ok`, and its error is
    /// added to the errors that the enclosing body returns. If a signature
    /// gives the result, only the tags it declares are accepted.
    pub(super) fn try_(
        &mut self,
        module: ModuleId,
        span: Span,
        value: &h::Expr,
        locals: &mut Vec<Option<Scheme>>,
    ) -> Result<Ty, PassError> {
        let marks = self.work.clause_marks.unwrap_or_else(|| self.marks());
        let operand_ty = self.expr(module, value, locals)?;
        if let Some(error) = self.not_a_result(operand_ty) {
            return Err(error.at(module, value.span));
        }
        let (ok, error) = (self.env.infer.fresh(), self.env.infer.fresh());
        let result = Ty::named(self.prelude.result, vec![ok, error]);
        let cause = Cause::Language(Expectation::QuestionMark);
        self.expect_type(module, value, &operand_ty, &result, cause)?;
        // Settle the operand first, so that the join gets the error row that
        // the operand produced.
        self.settle(marks)?;
        let Some(Some(join)) = self.work.return_joins.last().copied() else {
            return Err(defect(LEAVING_GUARD).at(ModuleSite { module, span }));
        };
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
                    return returns::expectation_tries().at(module, span);
                }
                let returned = show(self.env.infer.resolve(join_ty), &self.names);
                returns::body_without_result(&returned).at(module, span)
            })?;
        self.env
            .infer
            .subsume(error, returned_error)
            .map_err(|reason| {
                let types = [error, returned_error].map(|ty| self.env.infer.resolve(ty));
                let error = if matches!(
                    types.map(Ty::view),
                    [View::Variants(..), View::Variants(..)]
                ) {
                    let returned = Ty::named(self.prelude.result, vec![unknown, error]);
                    let error = self.mismatch(module, span, &returned, &join_ty, &reason);
                    let error = returns::returns_error_early(error);
                    if error.advice.help().is_empty() && error.rewrite.is_none() {
                        returns::name_or_convert_error(error, value.span)
                    } else {
                        error
                    }
                } else {
                    let [found, expected] = types.map(|ty| show(ty, &self.names));
                    returns::returns_other_error(&found, &expected)
                        .at(module, span)
                        .rewritten(returns::convert_error(value.span))
                };
                self.explain(error, module, Cause::Join(join), None)
            })?;
        Ok(ok)
    }

    /// Returns the error for a `?` after a value whose type is known and isn't
    /// a `Result`.
    fn not_a_result(&self, ty: Ty) -> Option<Message> {
        let ty = self.env.infer.resolve(ty);
        let is_other = match ty.view() {
            View::Named(name, _) => name != self.prelude.result,
            View::Tuple(_) => true,
            View::Record(fields, _) => !fields.is_empty(),
            _ => false,
        };
        is_other.then(|| returns::not_a_result(&show(ty, &self.names)))
    }

    pub(super) fn method_symbol(
        &self,
        module: ModuleId,
        span: Span,
        name: &str,
    ) -> Result<Symbol, PassError> {
        self.symbols
            .find(name)
            .ok_or_else(|| methods::unknown(name).at(module, span))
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
        let at = ModuleSite { module, span };
        self.env.infer.unify(*pattern, *matched).map_err(|reason| {
            let error = self.mismatch(module, span, pattern, matched, &reason);
            let error = self.explain_recorded(error, at, None);
            self.mark_missing(error, &reason)
        })
    }

    pub(super) fn mismatch(
        &self,
        module: ModuleId,
        span: Span,
        actual: &Ty,
        expected: &Ty,
        reason: &Mismatch,
    ) -> PassError {
        if let Some(effect) = self.effect_where_pure(module, span, *expected) {
            return functions::lambda_must_be_pure(effect).at(module, span);
        }
        // Naming the missing tag or field explains the mismatch better than
        // showing both types.
        let conflict = match reason {
            Mismatch::Conflict(conflict) => *conflict,
            Mismatch::NotAmong { tags, row } => {
                let is_record = matches!(row.view(), View::Record(..));
                if is_record
                    && self.env.infer.resolve(actual) == self.env.infer.resolve(*row)
                    && self.is_record_written(ModuleSite { module, span })
                    && !matches!(tags[..], [field] if self.similar_entry(field, *row).is_some())
                {
                    let fields: Vec<_> =
                        tags.iter().map(|field| self.symbols.text(*field)).collect();
                    return types::record_needs(&fields).at(module, span);
                }
                let error = reason.message(&self.names).at(module, span);
                let error = if is_record {
                    self.mark_missing(error, reason)
                } else {
                    error
                };
                if let [tag] = tags[..]
                    && let Some(similar) = self.similar_entry(tag, *row)
                {
                    return error.did_you_mean(Some(similar));
                }
                if reason.written_rest() {
                    let tags: Vec<_> = tags.iter().map(|tag| self.symbols.spelling(*tag)).collect();
                    return types::tags_beyond_rest(error, &tags);
                }
                return error;
            }
        };
        match self.missing_constructor(module, actual, expected) {
            Some(MissingConstructor::Unimported(unimported)) => {
                let error = self.not_imported(ModuleSite { module, span }, unimported);
                return self.mark_word(error, self.symbols.text(unimported.spelling));
            }
            Some(MissingConstructor::Undeclared { owner, tag }) => {
                let error = self.undeclared_constructor(module, owner, tag);
                return self.mark_word(error.at(module, span), self.symbols.text(tag));
            }
            None => {}
        }
        let actual = self.env.infer.resolve(actual);
        let types = [actual, self.env.infer.resolve(expected)];
        if let Some(counts) = callback_counts(&self.env.infer.resolve(expected), &actual) {
            let is_tuple = matches!(types[1].view(), View::Function([only], _)
                if matches!(self.env.infer.resolve(*only).view(), View::Tuple(members)
                    if members.len() == counts.parameter_count));
            return if is_tuple {
                calls::callback_takes_members(ModuleSite { module, span }, counts.parameter_count)
            } else {
                calls::miscounted_callback(counts.parameter_count, counts.argument_count)
                    .at(module, span)
            };
        }
        let nothing = matches!(actual.view(), View::Record(fields, None) if fields.is_empty());
        let shown = show_mismatch(self.env.infer.resolve(expected), actual, &self.names);
        if let Some(error) = self.point_left_out(ModuleSite { module, span }, Some(types[1])) {
            return error;
        }
        let error = types::mismatch(shown).at(module, span);
        if let Some(error) = self.unimported_in_mismatch(&error, module, types, reason) {
            return error;
        }
        if let Some(error) = self.unimported_word(module, span, types) {
            return error;
        }
        let error = self.owned_in_mismatch(error, module, types);
        let error = match self.holder_of(types[1], actual) {
            Some(holder) => types::contains_a_record(error, self.symbols.spelling(holder)),
            None => error,
        };
        let error = if nothing && self.ends_empty(ModuleSite { module, span }) {
            types::block_without_value(error)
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
        let is_list = matches!(actual.view(), View::Named(owner, _) if owner == self.prelude.list);
        if is_list && let Some(error) = self.meant_as_list(error.clone(), expected) {
            return error;
        }
        let at = ModuleSite { module, span };
        let error = match self.missing_operator(at, actual, expected) {
            Some(bound) => methods::numbers_need_bound(error, &bound),
            None => self.convert(error, actual, expected),
        };
        types::because_of_conflict(error, conflict)
    }

    /// Finds an effect in the lambda at `span` if `expected` is the type of a
    /// pure function.
    ///
    /// The effect is reported before any difference in the lambda's errors or
    /// result, because those are then no reason to change it.
    fn effect_where_pure(&self, module: ModuleId, span: Span, expected: Ty) -> Option<&str> {
        let expected = self.env.infer.resolve(expected);
        if !matches!(expected.view(), View::Function(..)) || expected.arrow() == Arrow::Effect {
            return None;
        }
        let is_lambda = |expression: &h::Expr| {
            expression.span == span && matches!(expression.kind, h::ExprKind::Lambda(..))
        };
        self.program.find_expression(module, is_lambda)?;
        let effect = |expression: &h::Expr| {
            let name = match &expression.kind {
                h::ExprKind::Global(name) | h::ExprKind::Method(_, name, ..) => {
                    self.symbols.spelling(*name)
                }
                _ => return None,
            };
            name.ends_with('!').then_some(name)
        };
        let is_effect = |expression: &h::Expr| {
            span.start <= expression.span.start
                && expression.span.end <= span.end
                && effect(expression).is_some()
        };
        effect(self.program.find_expression(module, is_effect)?)
    }

    /// Returns the bound that lets `2 * 3` have the type of a signature's type
    /// variable. Without the bound, the numbers have the type that numbers
    /// default to.
    fn missing_operator(&self, at: ModuleSite, actual: Ty, expected: Ty) -> Option<String> {
        let variable = self.names.variable(expected)?;
        if actual != Ty::named(self.prelude.nat, Vec::new()) {
            return None;
        }
        let marked = self.program.find_expression(at.module, |expression| {
            expression.span == at.span && matches!(expression.kind, h::ExprKind::Binary(..))
        })?;
        let h::ExprKind::Binary(operator, left, right) = &marked.kind else {
            return None;
        };
        let is_number = |side: &h::Expr| matches!(side.kind, h::ExprKind::Number(_));
        let method = binary_member(*operator);
        // The expression is a `Nat`, so the operator isn't a comparison, which
        // would return a `Bool`. It returns the type of its operands.
        (is_number(left) && is_number(right))
            .then(|| format!("{variable}.{method} : ({variable}, {variable}) -> {variable}"))
    }

    fn is_record_written(&self, at: ModuleSite) -> bool {
        let is_record = |expression: &h::Expr| {
            expression.span == at.span && matches!(expression.kind, h::ExprKind::Record(_))
        };
        self.program.find_expression(at.module, is_record).is_some()
    }

    /// Returns whether the marked code is a block without a last value, which
    /// returns `{}`.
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

    /// Returns why the tag in `actual` isn't a constructor of the declared type
    /// `expected`.
    ///
    /// A capitalised name that isn't a constructor in scope is read as a tag. A
    /// misspelled or unimported constructor therefore causes no error until its
    /// type is compared with the expected one.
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
        let declared = self.declaration(owner)?;
        let spelled = self.symbols.text(tag);
        let missing = !declared.representation.sum().is_empty()
            && constructor_names(declared).all(|name| self.symbols.spelling(name) != spelled);
        missing.then_some(MissingConstructor::Undeclared { owner, tag })
    }

    fn undeclared_constructor(&self, module: ModuleId, owner: Symbol, tag: Symbol) -> Message {
        let error = constructors::unknown(self.symbols.spelling(owner), self.symbols.text(tag));
        if owner == self.prelude.result
            && spelling::familiar_constructor(self.symbols.text(tag)).is_none()
        {
            return constructors::wrap_in_error(error, self.symbols.text(tag));
        }
        match self.similar_constructor(module, owner, tag) {
            Some(similar) => error.did_you_mean(Some(similar)),
            None => self.name_constructors(error, module, owner),
        }
    }

    /// Suggests only constructors that the module can name, because a type may
    /// keep its constructors private.
    fn similar_constructor(&self, module: ModuleId, owner: Symbol, tag: Symbol) -> Option<&str> {
        let visible = &self.program.visible_constructors[&module];
        let constructors: Vec<&str> = constructor_names(self.declaration(owner)?)
            .filter(|name| visible.contains(name))
            .map(|name| self.symbols.spelling(name))
            .collect();
        let written = self.symbols.text(tag);
        spelling::familiar_constructor(written)
            .filter(|familiar| constructors.contains(familiar))
            .or_else(|| closest(written, constructors))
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

    /// Sets the type of `name`, and records in `open` whether it has free
    /// variables. Generalization then checks only the names in `open`.
    pub(super) fn set_value(&mut self, name: Symbol, scheme: Scheme) {
        if free_scheme(&scheme).is_empty() {
            self.env.open.remove(&name);
        } else {
            self.env.open.insert(name);
        }
        self.env.values.insert(name, scheme);
    }

    /// Returns the type variables that generalization must leave free. These
    /// are the free variables of definitions outside `excluded`, and those of
    /// top-level values without a signature.
    ///
    /// Such a value is never generic, so its variables count even if it is in
    /// `excluded`.
    pub(super) fn fixed(&self, excluded: &HashSet<Symbol>) -> HashSet<u32> {
        self.env
            .open
            .iter()
            .filter(|name| !excluded.contains(name) || self.work.held.contains(name))
            .flat_map(|name| {
                let scheme = &self.env.values[name];
                // The type of a held value is still the provisional one.
                // Inference has since linked its variables to the types found
                // in the value's body, so resolve it first.
                free_variables(self.env.infer.resolve(scheme.ty))
                    .into_iter()
                    .filter(|variable| !scheme.variables.contains(variable))
            })
            .collect()
    }
}
