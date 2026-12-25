//! Builds the error for a field or a method that the receiver's type does not
//! have.
//!
//! [`Checker::lacking`] tries each known mistake in turn, such as a method of
//! another language or a conversion with another name, and suggests what to
//! write. If none fits, the error lists the members that the type has.

use crate::Symbol;
use crate::ast::{Arrow, Span};
use crate::check::render::show;
use crate::check::{
    Checker, Defaulted, NumeralOperation, PendingMethod, Reach, Requirement, Ty, View,
};
use crate::declarations as n;
use crate::diagnostic::{HasAdvice, ModuleSite, PassError, Rewrite};
use crate::hir as h;
use crate::spelling;
use crate::spelling::closest;
use faun_diagnostics::conversions::{Conversion, concatenation};
use faun_diagnostics::methods;
use faun_diagnostics::methods::{Derived, NatOrigin, TypeMemberKind};
use faun_diagnostics::numerals;
use faun_diagnostics::operators;
use faun_diagnostics::records;
use rustc_hash::FxHashSet as HashSet;

/// A method that the compiler writes if the type's block only gives its name.
struct Derivable<'a> {
    member: Derived,
    data: &'a n::Data,
}

/// A record inside a constructor, as in `User({name: Str}, Nat)`.
struct HeldRecord<'a> {
    constructor: &'a str,
    /// The position of the record among the constructor's fields.
    at: usize,
    /// The number of fields that the constructor has.
    count: usize,
}

/// One of the `count` parameters of `function`.
struct Parameter {
    function: Symbol,
    at: usize,
    count: usize,
}

impl Checker<'_> {
    pub(in crate::check) fn lacking(&self, pending: &PendingMethod, receiver: &Ty) -> PassError {
        if let Some(error) = self.no_numeral(pending) {
            return error;
        }
        let receiver = *receiver;
        let error = self.lacks_here(pending, receiver);
        if let Some(prefix) = pending.site.and_then(|site| self.work.prefixes.get(&site)) {
            return operators::because_of_prefix(error, *prefix);
        }
        let error = self.explain_use(error, pending);
        // The most specific explanation comes first.
        self.misread(&error, pending, receiver)
            .or_else(|| self.undeclared(&error, pending, receiver))
            .or_else(|| self.converts_to_text(&error, pending, receiver))
            .or_else(|| self.meant_as_list(error.clone(), receiver))
            .or_else(|| {
                Some(
                    error
                        .clone()
                        .rewritten(self.rewritten_call(pending, receiver)?),
                )
            })
            .or_else(|| self.unimported_owner(&error, pending, receiver))
            .or_else(|| self.method_of_int(&error, pending, receiver))
            .or_else(|| self.untyped_parameter(&error, pending, receiver))
            .or_else(|| {
                let similar = self.similar_member(pending, &receiver)?;
                Some(error.clone().did_you_mean(Some(&similar)))
            })
            .or_else(|| self.read_unopened(&error, pending, receiver))
            .or_else(|| self.of_fields(&error, pending, receiver))
            .unwrap_or_else(|| self.name_members(error, pending, receiver))
    }

    /// Creates the error without any suggestion, at the code to change. If a
    /// numeral took its default type, that is the numeral. If a called function
    /// requires the member, it is the argument of the wrong type.
    fn lacks_here(&self, pending: &PendingMethod, receiver: Ty) -> PassError {
        let name = self.symbols.text(pending.name);
        let shown = show(receiver, &self.names);
        let error = methods::lacks(&shown, pending.member_kind(), name);
        if let Some(Defaulted { written, ty }) = &pending.defaulted {
            let at = pending.origin.unwrap_or_else(|| pending.at());
            let default = show(ty, &self.names);
            return numerals::defaults_to(error.at(at.module, at.span), *written, &default);
        }
        let (Some(required), Some(passed)) =
            (pending.required_by, self.passed_value(pending, receiver))
        else {
            return error.at(pending.module, pending.span);
        };
        let definition = self.required_by(required);
        let error = methods::this_is(error, &shown).at(pending.module, passed);
        match pending.origin {
            Some(origin) => methods::needed_here(error, origin, definition, name),
            None => methods::because_of_definition(error, definition, name),
        }
    }

    /// The error for `x.name` where `name` is a method, a member of the type
    /// itself, or a field of a record inside the value.
    fn misread(
        &self,
        error: &PassError,
        pending: &PendingMethod,
        receiver: Ty,
    ) -> Option<PassError> {
        if pending.reach != Reach::Bare {
            return None;
        }
        let error = error.clone();
        if self.is_getter(pending.name, receiver) {
            return Some(methods::call_getter(error));
        }
        if let Some(owner) = self.type_value(pending, receiver) {
            return Some(self.type_member_called(pending, owner, TypeMemberKind::Value));
        }
        if let Some(error) = self.uncalled(error.clone(), pending, receiver) {
            return Some(error);
        }
        let held = self.held_record(pending.name, &receiver)?;
        Some(if held.count == 1 {
            let owner = show(receiver, &self.names);
            records::misnamed_wrapper(error, &owner, held.constructor)
        } else {
            records::take_record_out(error, held.constructor, held.at, held.count)
        })
    }

    /// The error for a method such as `compare` that the receiver's type can
    /// declare or derive.
    fn undeclared(
        &self,
        error: &PassError,
        pending: &PendingMethod,
        receiver: Ty,
    ) -> Option<PassError> {
        if let Some(data) = self.record_to_order(pending.name, &receiver) {
            return Some(self.uncompared(data, |uncompared| {
                methods::wrapped_record_has_no_order(error.clone(), uncompared)
            }));
        }
        let Derivable { member, data } = self.derivable(pending.name, &receiver)?;
        let owner = self.symbols.spelling(data.name);
        let variables: Vec<_> = data
            .parameters
            .iter()
            .map(|parameter| self.symbols.text(*parameter))
            .collect();
        Some(methods::derive_member(
            error.clone(),
            member,
            owner,
            &variables,
        ))
    }

    /// The error for `x.to_str()` and other names for a conversion to text.
    fn converts_to_text(
        &self,
        error: &PassError,
        pending: &PendingMethod,
        receiver: Ty,
    ) -> Option<PassError> {
        if !spelling::converts_to_text(self.symbols.text(pending.name)) {
            return None;
        }
        let error = error.clone();
        let value = pending.places.as_ref().map(|places| places.receiver);
        Some(match value {
            Some(value) if self.is_bytes(receiver) => {
                error.rewritten(Conversion::Decoding.of(value))
            }
            _ => methods::call_inspect(error, value),
        })
    }

    /// Returns the call that the program should have instead, if one of the
    /// known mistakes explains this one.
    fn rewritten_call(&self, pending: &PendingMethod, receiver: Ty) -> Option<Rewrite> {
        self.joined(pending)
            .or_else(|| self.taken_out(pending))
            .or_else(|| self.destructured(pending, receiver))
            .or_else(|| self.converted(pending))
            .or_else(|| self.called_on_type(pending, receiver))
            .or_else(|| self.function_of_module(pending))
            .or_else(|| self.foreign_method(pending, receiver))
    }

    fn unimported_owner(
        &self,
        error: &PassError,
        pending: &PendingMethod,
        receiver: Ty,
    ) -> Option<PassError> {
        let mut methods = self.env.methods.get(&pending.name)?.iter();
        methods.find_map(|method| {
            self.unimported_in_row(error, pending.module, method.owner, receiver)
        })
    }

    /// The error for a method of `Int` that is called on a `Nat`.
    fn method_of_int(
        &self,
        error: &PassError,
        pending: &PendingMethod,
        receiver: Ty,
    ) -> Option<PassError> {
        let mut methods = self.env.methods.get(&pending.name)?.iter();
        let is_nat = receiver == Ty::named(self.prelude.nat, Vec::new());
        if !is_nat || !methods.any(|method| method.owner == self.prelude.int) {
            return None;
        }
        let origin = if pending.defaulted.is_some() {
            NatOrigin::Default
        } else {
            NatOrigin::Known
        };
        let name = self.symbols.text(pending.name);
        let value = pending.places.as_ref().map(|places| places.receiver);
        Some(methods::method_of_int(error.clone(), name, origin, value))
    }

    /// Returns an error if `pending` converts an integer numeral and the receiver
    /// is not a number type. A type that defines `from_nat` itself is not one.
    pub(super) fn no_numeral(&self, pending: &PendingMethod) -> Option<PassError> {
        if pending.numeral != Some(NumeralOperation::Natural) {
            return None;
        }
        let receiver = self.env.infer.resolve(pending.receiver);
        if self.takes_integer_numeral(receiver) {
            return None;
        }
        let shown = show(receiver, &self.names);
        let at = pending.at();
        let error = match pending.required_by {
            None => numerals::integer_cannot_be(&shown),
            Some(Requirement { definition, .. }) => {
                numerals::needs_numeral_type(self.symbols.spelling(definition), &shown)
            }
        };
        let error = error.at(at.module, at.span);
        let error = self.explain_recorded(error, at, Some(receiver));
        Some(match pending.origin {
            Some(origin) if origin != at => numerals::would_be(error, origin, &shown),
            _ => error,
        })
    }

    /// Asks for the type of a parameter. Reading `x.name` in a function without a
    /// signature gives `x` a record type, and a record has no methods. This error
    /// applies if a declared type has the same fields and the method.
    fn untyped_parameter(
        &self,
        error: &PassError,
        pending: &PendingMethod,
        receiver: Ty,
    ) -> Option<PassError> {
        let View::Record(fields, Some(rest)) = receiver.view() else {
            return None;
        };
        if !matches!(rest.view(), View::Var(_)) {
            return None;
        }
        let Parameter {
            function,
            at,
            count,
        } = self.called_parameter(pending)?;
        let has_fields = |owner: Symbol| {
            fields.iter().all(|(field, _)| {
                let mut owners = self.env.fields.get(field).into_iter().flatten();
                owners.any(|field| field.owner == owner)
            })
        };
        let methods = self.env.methods.get(&pending.name)?;
        let owners: HashSet<Symbol> = methods
            .iter()
            .map(|method| method.owner)
            .filter(|&owner| has_fields(owner))
            .collect();
        let signature = match owners.into_iter().collect::<Vec<_>>()[..] {
            [] => return None,
            [owner] => Some(self.signature_with(function, owner, at, count)),
            _ => None,
        };
        Some(methods::untyped_parameter(
            error.clone(),
            signature.as_deref(),
        ))
    }

    /// Returns the parameter that the method is called on, in a function without a
    /// signature.
    fn called_parameter(&self, pending: &PendingMethod) -> Option<Parameter> {
        let site = pending.site?;
        let functions = self.program.functions.iter();
        let mut clauses = functions
            .filter(|function| function.module == pending.module && function.signature.is_none())
            .flat_map(|function| function.clauses.iter());
        clauses.find_map(|clause| {
            let mut written = clause.body.exprs().chain(clause.guard.as_ref());
            let call = written.find_map(|part| part.find(&|part: &h::Expr| part.site == site))?;
            let h::ExprKind::Method(receiver, ..) = &call.kind else {
                return None;
            };
            let h::ExprKind::Local(called) = receiver.kind else {
                return None;
            };
            let is_called = |pattern: &h::Pattern| matches!(pattern, h::Pattern::Bind(local) if *local == called);
            Some(Parameter {
                function: clause.name,
                at: clause.patterns.iter().position(is_called)?,
                count: clause.patterns.len(),
            })
        })
    }

    /// Writes a signature that gives the type of one parameter, such as
    /// `ask! : (Host, _) => _`.
    fn signature_with(&self, function: Symbol, owner: Symbol, at: usize, count: usize) -> String {
        let holes = |count| vec!["_"; count].join(", ");
        let taken = self
            .declaration(owner)
            .map_or(0, |data| data.parameters.len());
        let owner = self.symbols.spelling(owner);
        let typed = match taken {
            0 => owner.to_owned(),
            _ => format!("{owner}({})", holes(taken)),
        };
        let parameters = if count == 1 {
            typed
        } else {
            let mut parameters = vec!["_"; count];
            parameters[at] = &typed;
            format!("({})", parameters.join(", "))
        };
        let name = self.symbols.spelling(function);
        format!("{name} : {parameters} {} _", Arrow::of_name(name).text())
    }

    /// Returns the argument that has the type `ty` in a call of a function that
    /// requires the member, if there is only one.
    fn passed_value(&self, pending: &PendingMethod, ty: Ty) -> Option<Span> {
        pending.required_by?;
        let is_call = |expression: &h::Expr| matches!(&expression.kind, h::ExprKind::Call(head, _) if head.span == pending.span);
        let call = self.program.find_expression(pending.module, is_call)?;
        let h::ExprKind::Call(_, arguments) = &call.kind else {
            unreachable!("the test finds a call")
        };
        let is_wrong = |argument: &&h::Expr| {
            let mut typed = self.work.expression_types.iter().rev();
            typed
                .find(|typed| typed.site == argument.site)
                .is_some_and(|typed| self.env.infer.resolve(typed.ty) == ty)
        };
        let mut wrong = arguments.iter().filter(is_wrong);
        let only = wrong.next()?;
        wrong.next().is_none().then_some(only.span)
    }

    /// Suggests opening a file first, for `files.read!(name)` or
    /// `host.read_file!(name)`.
    fn read_unopened(
        &self,
        error: &PassError,
        pending: &PendingMethod,
        receiver: Ty,
    ) -> Option<PassError> {
        let opens = |ty: Ty| {
            matches!(ty.view(), View::Named(owner, _)
                if self.symbols.spelling(owner) == "Files" && self.has_method(owner, "open!"))
        };
        let places = pending.places.as_ref()?;
        let [path] = places.arguments[..] else {
            return None;
        };
        if !spelling::reads_a_file(self.symbols.text(pending.name)) {
            return None;
        }
        let open = if opens(receiver) {
            ".open!("
        } else {
            let files = self.symbols.find("files")?;
            let View::Function(_, ty) = self.declared_field_of(files, receiver)?.ty.view() else {
                return None;
            };
            if !opens(ty) {
                return None;
            }
            ".files.open!("
        };
        let call = methods::open_first(places.receiver, open, path);
        Some(error.clone().rewritten(call))
    }

    /// Names the fields of the receiver that have the method. If there are none,
    /// names a field that the method's name contains, such as `files` for
    /// `read_file!`.
    fn of_fields(
        &self,
        error: &PassError,
        pending: &PendingMethod,
        receiver: Ty,
    ) -> Option<PassError> {
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let places = pending.places.as_ref()?;
        let member = places.member?;
        let name = self.symbols.text(pending.name);
        let mut held: Vec<(&str, Symbol)> = self
            .fields_of(owner)
            .into_iter()
            .filter_map(|field| {
                let View::Function(_, ty) = self.declared_field_of(field, receiver)?.ty.view()
                else {
                    return None;
                };
                let View::Named(held, _) = ty.view() else {
                    return None;
                };
                Some((self.symbols.text(field), held))
            })
            .collect();
        held.sort_unstable();
        let takes = pending.arguments.len() + 1;
        let has_it = |held: Symbol| {
            let methods = self.env.methods.get(&pending.name).into_iter().flatten();
            methods.clone().any(|method| {
                method.owner == held
                    && matches!(method.scheme.ty.view(), View::Function(parameters, _)
                        if parameters.len() == takes)
            })
        };
        let fields: Vec<&str> = held
            .iter()
            .filter(|(_, held)| has_it(*held))
            .map(|(field, _)| *field)
            .collect();
        match fields.as_slice() {
            [] => {}
            [field] => {
                let call = Span {
                    start: member.start,
                    end: pending.span.end,
                };
                let call = methods::method_of_field(places.receiver, field, call);
                return Some(error.clone().rewritten(call));
            }
            _ => return Some(methods::fields_with_method(error.clone(), &fields, name)),
        }
        let (field, ty) = held
            .iter()
            .find(|(field, _)| spelling::mentions(name, field))?;
        let methods = self.member_texts(self.methods_of(*ty));
        Some(methods::mentioned_field(error.clone(), field, &methods))
    }

    fn member_texts(&self, members: Vec<Symbol>) -> Vec<&str> {
        let mut texts: Vec<&str> = members
            .into_iter()
            .map(|member| self.symbols.text(member))
            .collect();
        texts.sort_unstable();
        texts
    }

    /// Suggests destructuring a tuple instead of reading a field of it.
    fn destructured(&self, pending: &PendingMethod, receiver: Ty) -> Option<Rewrite> {
        let View::Tuple(parts) = receiver.view() else {
            return None;
        };
        if pending.reach != Reach::Bare {
            return None;
        }
        let read = format!(".{}", self.symbols.text(pending.name));
        let tuple = self.span_before(pending.module, pending.span, &read)?;
        Some(methods::destructure(tuple, parts.len()))
    }

    /// Lists the members of the receiver's type.
    fn name_members(&self, error: PassError, pending: &PendingMethod, receiver: Ty) -> PassError {
        let View::Named(owner, _) = receiver.view() else {
            return error;
        };
        if !pending.names_member() || pending.required_by.is_some() {
            return error;
        }
        let is_host = self.symbols.spelling(owner) == "Host"
            && (self.declaration(owner)).is_some_and(|data| !self.package.contains(&data.module));
        if is_host {
            return methods::lacks_on_target(error);
        }
        let is_sealed = self.sealed_record(receiver, pending.reader()).is_some();
        let fields = if is_sealed {
            Vec::new()
        } else {
            self.fields_of(owner)
        };
        let members = methods::Members {
            owner: self.symbols.spelling(owner),
            methods: &self.member_texts(self.methods_of(owner)),
            fields: &self.member_texts(fields),
        };
        methods::name_members(error, members)
    }

    /// The error for a method that is read as a field. If a function is expected
    /// there, the suggestion is a lambda that calls the method.
    fn uncalled(
        &self,
        error: PassError,
        pending: &PendingMethod,
        receiver: Ty,
    ) -> Option<PassError> {
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let name = self.symbols.text(pending.name);
        if !self.has_method(owner, name) {
            return None;
        }
        Some(match self.env.infer.resolve(pending.result).view() {
            View::Function(parameters, _) => {
                methods::call_method_in_lambda(error, name, pending.span, parameters.len())
            }
            _ => methods::call_method(error, name),
        })
    }

    /// Returns a pending `+` on two values of the type `ty`, if `ty` has `concat`.
    pub(in crate::check) fn sum_of(&self, ty: Ty) -> Option<&PendingMethod> {
        self.work.pending_methods.iter().find(|pending| {
            !pending.resolved
                && self.env.infer.resolve(pending.receiver) == ty
                && self.joined(pending).is_some()
        })
    }

    /// Suggests `concat` or interpolation for `a + b`. In `"n: " + 1`, inference
    /// gives the numeral the type of the string.
    fn joined(&self, pending: &PendingMethod) -> Option<Rewrite> {
        let receiver = self.env.infer.resolve(pending.receiver);
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let places = pending.places.as_ref()?;
        let [argument] = places.arguments[..] else {
            return None;
        };
        let is_sum = self.is_sum(pending.name) && !pending.names_member();
        if !is_sum || !self.has_method(owner, "concat") {
            return None;
        }
        let has_number =
            self.is_text(receiver)
                && self.work.pending_numerals.iter().any(|numeral| {
                    !numeral.resolved && self.env.infer.resolve(numeral.ty) == receiver
                });
        let operands = [places.receiver, argument];
        Some(if self.is_text(receiver) {
            self.joined_text(pending.module, operands, !has_number)
        } else {
            concatenation(places.receiver, argument)
        })
    }

    /// Suggests the conversion that a number has, for names such as `to_f64`.
    fn converted(&self, pending: &PendingMethod) -> Option<Rewrite> {
        let name = self.symbols.text(pending.name);
        let target = match name {
            "parse" | "parse_int" | "int"
                if self.is_text(self.env.infer.resolve(pending.receiver)) =>
            {
                "int"
            }
            _ => name.strip_prefix("to_")?,
        };
        let places = pending.places.as_ref()?;
        let conversion = self.conversion_to(pending.receiver, target)?;
        Some(conversion.of(places.receiver))
    }

    /// Suggests what to write for a list or string method of another language.
    fn foreign_method(&self, pending: &PendingMethod, receiver: Ty) -> Option<Rewrite> {
        let places = pending.places.as_ref()?;
        places.member?;
        let name = spelling::snake_case(self.symbols.text(pending.name));
        let call = methods::ForeignCall {
            name: &name,
            receiver: places.receiver,
            arguments: &places.arguments,
        };
        match receiver.view() {
            View::Named(owner, _) if owner == self.prelude.list => call.on_list(),
            _ if self.is_text(receiver) => call.on_text(),
            _ => None,
        }
    }

    /// Suggests `x.sqrt()` for `Math.sqrt(x)` if nothing is named `Math`.
    pub(super) fn called_on_type(&self, pending: &PendingMethod, receiver: Ty) -> Option<Rewrite> {
        if !matches!(receiver.view(), View::Variants([(_, fields)], _) if fields.is_empty()) {
            return None;
        }
        let places = pending.places.as_ref()?;
        places.member?;
        let [first, rest @ ..] = places.arguments.as_slice() else {
            return None;
        };
        let taker = self.env.infer.resolve(*pending.arguments.first()?);
        let name = self.symbols.text(pending.name);
        let has_it = match taker.view() {
            View::Named(owner, _) => self.has_method(owner, name),
            _ => self.env.methods.contains_key(&pending.name),
        };
        let rest = rest.first().map(|first| Span {
            start: first.start,
            end: pending.span.end,
        });
        has_it.then(|| methods::call_on_first(*first, name, rest))
    }

    /// Suggests `norm(p)` for `p.norm()` if the module defines the function `norm`.
    fn function_of_module(&self, pending: &PendingMethod) -> Option<Rewrite> {
        let places = pending.places.as_ref()?;
        let member = places.member?;
        let name = self.symbols.text(pending.name);
        let takes = places.arguments.len() + 1;
        let mut functions = self.program.functions.iter();
        let is_defined = functions.any(|function| {
            function.module == pending.module
                && self.symbols.spelling(function.name) == name
                && (function.clauses.first()).is_some_and(|clause| clause.patterns.len() == takes)
        });
        let rest = places.arguments.first().map(|first| Span {
            start: first.start,
            end: pending.span.end,
        });
        is_defined.then(|| methods::call_as_function(member, places.receiver, rest))
    }

    /// Suggests taking the value out of a `Result` if the value has the method.
    fn taken_out(&self, pending: &PendingMethod) -> Option<Rewrite> {
        let value = self.success(self.env.infer.resolve(pending.receiver))?;
        let View::Named(owner, _) = value.view() else {
            return None;
        };
        if !self.has_method(owner, self.symbols.text(pending.name)) {
            return None;
        }
        let places = pending.places.as_ref()?;
        let is_numeral = |span| {
            let module = pending.module;
            self.is_numeral(ModuleSite { module, span })
        };
        let result = std::iter::once(places.receiver)
            .chain(places.arguments.iter().copied())
            .find(|span| !is_numeral(*span))?;
        Some(self.value_or_fallback().of(result))
    }

    /// Returns a member with a similar name, or one with the same meaning in
    /// another language. A name that is only similar must take the same number of
    /// arguments. If a field is read and the member is a method, returns
    /// `name()`.
    fn similar_member(&self, pending: &PendingMethod, receiver: &Ty) -> Option<String> {
        if !pending.names_member()
            || pending.required_by.is_some()
            || pending.parent_requirement.is_some()
        {
            return None;
        }
        let members: Vec<Symbol> = match receiver.view() {
            View::Record(fields, _) => fields.iter().map(|(name, _)| *name).collect(),
            View::Named(owner, _) => [self.methods_of(owner), self.fields_of(owner)].concat(),
            _ => return None,
        };
        let written = self.symbols.text(pending.name);
        let texts = || members.iter().map(|member| self.symbols.text(*member));
        let callable = members.iter().filter(|member| {
            pending.reach != Reach::Called
                || self.can_take(**member, *receiver, pending.arguments.len())
        });
        let callable = callable.map(|member| self.symbols.text(*member));
        let similar =
            spelling::familiar(written, &texts()).or_else(|| closest(written, callable))?;
        let member = *members
            .iter()
            .find(|member| self.symbols.text(**member) == similar)?;
        let is_call = pending.reach == Reach::Bare
            && self.declared_field_of(member, *receiver).is_none()
            && self.is_getter(member, *receiver);
        Some(if is_call {
            format!("{similar}()")
        } else {
            similar.to_owned()
        })
    }

    /// Returns the record that has `field`, if the receiver's type has a single
    /// constructor with such a record inside. If the constructor had the name of
    /// the type and no other fields, `x.field` would work.
    fn held_record(&self, field: Symbol, receiver: &Ty) -> Option<HeldRecord<'_>> {
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let data = self.declaration(owner)?;
        let [only] = data.constructors.as_slice() else {
            return None;
        };
        let scheme = self.env.constructors.get(&only.name)?;
        let View::Function(held, _) = scheme.ty.view() else {
            return None;
        };
        let has_field = |ty: &Ty| {
            matches!(ty.view(), View::Record(fields, _)
                if fields.iter().any(|(name, _)| *name == field))
        };
        Some(HeldRecord {
            constructor: self.symbols.spelling(only.name),
            at: held.iter().position(has_field)?,
            count: held.len(),
        })
    }

    /// Returns the member that the compiler can derive for the receiver's type, if
    /// the type is declared in this package.
    fn derivable(&self, member: Symbol, receiver: &Ty) -> Option<Derivable<'_>> {
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let data = self.declaration(owner)?;
        if !self.package.contains(&data.module) {
            return None;
        }
        let is = |derived: Option<Symbol>| derived == Some(member);
        let member = if is(self.prelude.equals) {
            Derived::Equals
        } else if is(self.prelude.compare) {
            Derived::Compare
        } else if is(self.prelude.inspect) {
            Derived::Inspect
        } else if is(self.prelude.hash_into) {
            Derived::HashInto
        } else {
            return None;
        };
        Some(Derivable { member, data })
    }
}
