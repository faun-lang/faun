//! Builds the errors for a method that exists but does not fit the call, for
//! example because an argument has another type or there are too many.

use crate::ModuleId;
use crate::Symbol;
use crate::ast::Span;
use crate::check::calls::PassedArguments;
use crate::check::pending::argument_at;
use crate::check::render::{TypePair, show_pair};
use crate::check::{
    CallMismatch, Callee, Cause, Checker, FieldUse, MethodImpl, Mismatch, PendingMethod, Places,
    Reach, Requirement, Ty, TypedSpan, View,
};
use crate::diagnostic::{HasAdvice, ModuleSite, PassError, defect};
use crate::hir as h;
use faun_diagnostics::calls;
use faun_diagnostics::calls::{Called, ExtraArgument, MissingArguments};
use faun_diagnostics::methods;
use faun_diagnostics::methods::{Given, TypeMemberKind};
use faun_diagnostics::operators;
use faun_diagnostics::operators::Operands;
use faun_diagnostics::records;
use faun_diagnostics::types;
use faun_diagnostics::types::{Alike, Rest};

/// A member that is called through its type, as in `U8.wrap(300)`.
struct TypeMember {
    owner: Symbol,
    kind: TypeMemberKind,
}

/// The likely intention behind a call with too many arguments.
enum Meant {
    /// Another method of the type, which takes that many arguments.
    Method(String),
    /// The extra argument is a value to use instead of an `Error`.
    Fallback(Span),
    /// The arguments are parts of one string.
    OneString,
}

impl Checker<'_> {
    /// Creates the error for a call that does not fit the type of its method. It
    /// marks the argument or the operand of the wrong type.
    pub(super) fn misfit(
        &mut self,
        pending: &PendingMethod,
        misfit: CallMismatch,
        target: Option<Symbol>,
    ) -> PassError {
        let module = pending.module;
        if let Some(TypeMember { owner, kind }) = self.type_member(pending, &misfit, target) {
            return self.type_member_called(pending, self.symbols.spelling(owner), kind);
        }
        let (at, parameter, parameters, reason) = match misfit {
            CallMismatch::Defect(rule) => {
                return defect(rule).at(ModuleSite {
                    module,
                    span: pending.span,
                });
            }
            CallMismatch::Argument {
                at,
                parameter,
                parameters,
                reason,
            } => (at, parameter, parameters, reason),
            CallMismatch::Result { returned, reason } => {
                return self.wrong_result(pending, returned, &reason);
            }
            CallMismatch::TypeMember => {
                let owner = self.symbols.spelling(pending.name);
                return self.type_member_called(pending, owner, TypeMemberKind::Value);
            }
            CallMismatch::Count {
                parameter_count,
                missing,
                extra,
            } => return self.miscounted_method(pending, parameter_count, &missing, &extra),
        };
        let (Some(places), Some(argument)) = (&pending.places, argument_at(pending, at)) else {
            return self.misfit_without_argument(pending, at, parameter, &reason);
        };
        if places.same_operands {
            let name = self.symbols.text(pending.name);
            let error = operators::operands_differ(name).at(module, pending.span);
            // `a < b` cannot be written as `a.compare(b)`, which returns an
            // `Order`.
            if name == "compare" {
                return error;
            }
            let operands = Operands {
                left: places.receiver,
                right: argument,
            };
            return error.rewritten(match self.type_named_by(module, operands.left) {
                Some(owner) => {
                    operators::called_on_type(self.symbols.spelling(owner), name, operands)
                }
                None => operators::called_as_method(name, operands),
            });
        }
        let actual = pending.arguments[at - 1];
        let error = self.mismatch(module, argument, &actual, &parameter, &reason);
        let Some(_) = places.member else {
            let receiver = TypedSpan {
                span: places.receiver,
                ty: pending.receiver,
            };
            return self.explain(
                error,
                module,
                Cause::Equal(Alike::Operands, receiver),
                Some(parameter),
            );
        };
        let passed = PassedArguments {
            callee: Callee::method(pending.name, target),
            spans: &places.arguments,
            types: &pending.arguments,
            parameters,
        };
        self.argument_mismatch(module, error, passed, at - 1)
    }

    /// Returns the type with the same name as the constructor at `span`. If the
    /// type `A` has a constructor `A`, `A.add(3)` calls the member of the type.
    fn type_named_by(&self, module: ModuleId, span: Span) -> Option<Symbol> {
        let word = (self.program).find_expression(module, |each| each.span == span)?;
        let h::ExprKind::Constructor(constructor) = word.kind else {
            return None;
        };
        let spelled = self.symbols.spelling(constructor);
        self.constructor_owner(constructor)
            .filter(|&owner| self.symbols.spelling(owner) == spelled)
    }

    /// Returns the member that `pending` calls on a value, if it can only be
    /// called through its type.
    fn type_member(
        &self,
        pending: &PendingMethod,
        misfit: &CallMismatch,
        target: Option<Symbol>,
    ) -> Option<TypeMember> {
        let is_receiver_wrong = matches!(
            misfit,
            CallMismatch::TypeMember
                | CallMismatch::Count { .. }
                | CallMismatch::Argument { at: 0, .. }
        );
        if pending.reach == Reach::Type || !is_receiver_wrong {
            return None;
        }
        let method = self
            .env
            .methods
            .get(&pending.name)?
            .iter()
            .find(|method| Some(method.target) == target)?;
        let View::Function(parameters, _) = method.scheme.ty.view() else {
            return None;
        };
        let kind = match parameters.first().map(|receiver| receiver.view()) {
            None => TypeMemberKind::Value,
            Some(View::Var(_) | View::Rigid(_)) => return None,
            Some(View::Named(receiver, _)) if receiver == method.owner => return None,
            Some(_) => TypeMemberKind::Function,
        };
        Some(TypeMember {
            owner: method.owner,
            kind,
        })
    }

    pub(super) fn type_member_called(
        &self,
        pending: &PendingMethod,
        owner: &str,
        kind: TypeMemberKind,
    ) -> PassError {
        let name = self.symbols.text(pending.name);
        let member = methods::TypeMember { owner, name, kind };
        let at = pending.at();
        let error = methods::no_method(member).at(at.module, at.span);
        let Some(Requirement { definition, .. }) = pending.required_by else {
            return if pending.names_member() {
                methods::name_through_type(error, member)
            } else {
                methods::because_of_operator(error, name)
            };
        };
        let error = methods::needs_method(error, self.symbols.spelling(definition), name);
        match pending.origin {
            Some(origin) if origin != at => methods::used_as_method(error, origin, member),
            _ => error,
        }
    }

    /// Returns an error if `pending` reads a field of a sealed type in another
    /// module. If the type has a method with the name of the field, the error
    /// suggests calling it.
    pub(super) fn sealed_read(&self, pending: &PendingMethod) -> Option<PassError> {
        let at = pending.at();
        let written = pending.origin.unwrap_or(at);
        let data = self.sealed_record(pending.receiver, pending.reader())?;
        let error = self.sealed_fields(data, at, FieldUse::Read(pending.name));
        let error = self.explain_use(error, pending);
        if written == at && self.is_getter(pending.name, pending.receiver) {
            return Some(methods::call_getter(error));
        }
        let error = if written == at {
            error
        } else {
            records::read_here(error, written, self.symbols.text(pending.name))
        };
        Some(self.unseal(error, data))
    }

    /// Creates the error if there is no argument to mark. Either the receiver has
    /// the wrong type, or a bound requires the method and the program does not
    /// contain the call.
    fn misfit_without_argument(
        &self,
        pending: &PendingMethod,
        at: usize,
        parameter: Ty,
        reason: &Mismatch,
    ) -> PassError {
        let (given, actual) = if at == 0 {
            (Given::Receiver, pending.receiver)
        } else {
            (Given::Argument(at), pending.arguments[at - 1])
        };
        let error = self.mismatch(pending.module, pending.span, &actual, &parameter, reason);
        if let Mismatch::NotAmong { row, .. } = reason
            && pending.names_member()
        {
            return if matches!(row.view(), View::Record(_, Some(_))) {
                types::caller_chooses(error, Rest::Fields)
            } else {
                error
            };
        }
        let name = self.symbols.text(pending.name);
        let error = methods::because_of_given(error, given, name);
        self.explain_use(error, pending)
    }

    fn wrong_result(&self, pending: &PendingMethod, returned: Ty, reason: &Mismatch) -> PassError {
        let at = pending.at();
        if self.work.causes.contains_key(&at) || matches!(reason, Mismatch::NotAmong { .. }) {
            let error = self.mismatch(at.module, at.span, &returned, &pending.result, reason);
            return self.explain_recorded(error, at, Some(pending.result));
        }
        let result = self.env.infer.resolve(pending.result);
        let carried = self.carried(at, result);
        if carried.is_some() || (pending.places.is_some() && !pending.names_member()) {
            let at = ModuleSite {
                span: carried.unwrap_or(at.span),
                ..at
            };
            let error = self.mismatch(at.module, at.span, &returned, &result, reason);
            return self.explain_recorded(error, at, Some(result));
        }
        let TypePair { expected, found } =
            show_pair(result, self.env.infer.resolve(returned), &self.names);
        let error = methods::returns_other_type(self.symbols.text(pending.name), &found, &expected)
            .at(at.module, at.span);
        self.convert(error, returned, result)
    }

    fn miscounted_method(
        &self,
        pending: &PendingMethod,
        parameter_count: usize,
        missing: &[String],
        extra: &[String],
    ) -> PassError {
        let module = pending.module;
        let name = self.symbols.text(pending.name);
        let given = pending.arguments.len();
        let error = calls::miscounted(Called::Named(name), parameter_count, given);
        let missing_after = |error, list, arguments: &[Span]| {
            let given: Vec<String> = arguments
                .iter()
                .map(|&argument| self.quoted(module, argument))
                .collect();
            let missing = MissingArguments {
                called: Called::Named(name),
                list,
                callee: Some(name),
                given: &given,
                types: missing,
                at: &(given.len()..given.len() + missing.len()).collect::<Vec<_>>(),
            };
            calls::missing_arguments(error, missing)
        };
        let written = pending
            .places
            .as_ref()
            .and_then(|places| Some((places, places.member?)));
        let Some((places, member)) = written else {
            let error = error.at(module, pending.span);
            return if missing.is_empty() {
                calls::remove_extra_arguments(error, extra.len())
            } else {
                missing_after(error, None, &[])
            };
        };
        let error = error.at(module, member);
        if missing.is_empty() {
            let extra: Vec<_> = places.arguments[parameter_count..]
                .iter()
                .zip(extra)
                .map(|(&span, ty)| ExtraArgument {
                    at: ModuleSite { module, span },
                    ty: ty.clone(),
                })
                .collect();
            let marked = calls::mark_extra_arguments(error, &extra);
            return match self.meant_by_extra(pending, places, parameter_count) {
                Some(Meant::Method(similar)) => marked.did_you_mean(Some(&similar)),
                Some(Meant::Fallback(fallback)) => marked.rewritten(calls::fallback_after(
                    Span {
                        start: pending.span.start,
                        end: places.arguments[parameter_count - 1].end,
                    },
                    fallback,
                )),
                Some(Meant::OneString) => {
                    marked.rewritten(self.arguments_as_string(module, &places.arguments))
                }
                None => calls::remove_extra_arguments(marked, extra.len()),
            };
        }
        let parenthesized = Span {
            start: member.end,
            end: pending.span.end,
        };
        let list = ModuleSite {
            module,
            span: parenthesized,
        };
        missing_after(error, Some(list), &places.arguments)
    }

    fn meant_by_extra(
        &self,
        pending: &PendingMethod,
        places: &Places,
        parameter_count: usize,
    ) -> Option<Meant> {
        let receiver = self.env.infer.resolve(pending.receiver);
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let name = self.symbols.text(pending.name);
        let extra = &pending.arguments[parameter_count..];
        let is_function =
            |ty: &Ty| matches!(self.env.infer.resolve(*ty).view(), View::Function(..));
        if extra.iter().any(is_function) {
            let similar = ["on", "if", "while", "or"].map(|kind| format!("{name}_{kind}"));
            return similar
                .into_iter()
                .find(|similar| {
                    let symbol = self.symbols.find(similar);
                    self.has_method(owner, similar)
                        && symbol.is_some_and(|symbol| {
                            self.can_take(symbol, receiver, pending.arguments.len())
                        })
                })
                .map(Meant::Method);
        }
        if matches!(name, "println!" | "print!" | "eprintln!" | "eprint!") {
            return Some(Meant::OneString);
        }
        let returns_result = self.env.methods.get(&pending.name)?.iter().any(|method| {
            method.owner == owner
                && matches!(method.scheme.ty.view(), View::Function(_, result)
                    if self.success(result).is_some())
        });
        match places.arguments.get(parameter_count..)? {
            [fallback] if returns_result && parameter_count > 0 => Some(Meant::Fallback(*fallback)),
            _ => None,
        }
    }

    /// Returns an error if the two arguments of a call are swapped, with the
    /// lambda first, as in `xs.fold(|a, b| a + b, 0)`.
    pub(super) fn lambda_too_early(
        &self,
        pending: &PendingMethod,
        implementation: &MethodImpl,
    ) -> Option<PassError> {
        let places = pending.places.as_ref()?;
        places.member?;
        let View::Function([_, parameters @ ..], _) = implementation.scheme.ty.view() else {
            return None;
        };
        let is_function =
            |ty: &Ty| matches!(self.env.infer.resolve(*ty).view(), View::Function(..));
        let ([first, second], [taken_first, taken_second]) =
            (pending.arguments.as_slice(), parameters)
        else {
            return None;
        };
        let is_swapped = is_function(first)
            && !is_function(second)
            && !is_function(taken_first)
            && is_function(taken_second);
        is_swapped.then(|| {
            calls::lambda_last(
                ModuleSite {
                    module: pending.module,
                    span: places.arguments[0],
                },
                self.symbols.text(pending.name),
                places.arguments[1],
            )
        })
    }
}
