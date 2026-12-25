use super::{
    BoundMember, BoundSite, CallMismatch, Checker, ConstructorRecord, Defaulted, HashSet,
    MethodImpl, MethodSource, ModuleSite, NumeralOperation, Pass, PassError, PendingMethod, Places,
    Reach, Requirement, Scheme, Symbol, Ty, TypePair, View, apply_signature, argument_at, defect,
    free_variables, h, n, show, show_pair,
};
use crate::ModuleId;
use crate::ast::{Arrow, Span};
use crate::check::calls::PassedArguments;
use crate::check::{Callee, Cause, FieldUse, Mismatch, TypedSpan};
use crate::diagnostic::{HasAdvice, Rewrite};
use crate::spelling::{self, closest};
use faun_diagnostics::calls::{self, Called, ExtraArgument, MissingArguments};
use faun_diagnostics::conversions::{Conversion, concatenation};
use faun_diagnostics::methods::{
    self, ComparedRecord, Derived, Given, MemberKind, MissingBound, NatOrigin, RecordOrder,
    TypeMemberKind, Uncompared, Unknown,
};
use faun_diagnostics::operators::{self, Operands};
use faun_diagnostics::types::{self, Alike, Rest};
use faun_diagnostics::{numerals, records};

/// How many method calls a numeral's types are followed through.
const NUMERAL_CHAIN: usize = 8;

/// A member of a type that no value of the type can call.
struct TypeMember {
    owner: Symbol,
    kind: TypeMemberKind,
}

/// A member that the compiler derives in the block of a declared type.
struct Derivable<'a> {
    member: Derived,
    data: &'a n::Data,
}

/// The record at `at` of the `count` values that `constructor` holds.
struct HeldRecord<'a> {
    constructor: &'a str,
    at: usize,
    count: usize,
}

/// What was meant by a call with an argument too many.
enum Meant {
    /// Another method of the type, which takes that many.
    Method(String),
    /// The argument is what to use in place of an `Error`.
    Fallback(Span),
    /// The arguments are parts of one string.
    OneString,
}

/// Parameter `at` of the `count` that `function` takes.
struct Parameter {
    function: Symbol,
    at: usize,
    count: usize,
}

impl Checker<'_> {
    /// The final pass rejects ambiguity except on a generic receiver, which
    /// gets a bound.
    pub(in crate::check) fn settle_methods(
        &mut self,
        start: usize,
        pass: Pass,
        generic: &HashSet<u32>,
    ) -> Result<(), PassError> {
        let final_pass = pass == Pass::Final;
        let mut generic = generic.clone();
        let mut unresolved: Vec<_> = (start..self.work.pending_methods.len())
            .filter(|index| !self.work.pending_methods[*index].resolved)
            .collect();
        loop {
            if pass != Pass::Waiting && self.may_spread(&unresolved, &generic) {
                self.spread_generic(start, &mut generic);
            }
            let mut progress = false;
            let mut next = Vec::new();
            let pushed = self.work.pending_methods.len();
            for index in unresolved {
                let pending = self.work.pending_methods[index].clone();
                let fields = self.field_candidates(&pending);
                if let [field] = fields.as_slice() {
                    self.apply_field(&pending, field)?;
                    self.work.pending_methods[index].resolved = true;
                    progress = true;
                    continue;
                }
                if fields.len() > 1 {
                    next.push(index);
                    continue;
                }
                match self.structural(&pending, pass)? {
                    Some(true) => {
                        self.work.pending_methods[index].resolved = true;
                        progress = true;
                        continue;
                    }
                    None => {
                        next.push(index);
                        continue;
                    }
                    Some(false) => {}
                }
                let owned = self.owned_methods(&pending);
                // Wait for receiver inference before selecting among a
                // numeral's types. A generic receiver needs a bound.
                let unknown = matches!(
                    self.env.infer.resolve(pending.receiver).view(),
                    View::Var(_)
                );
                let generic_receiver = matches!(
                    self.env.infer.resolve(pending.receiver).view(),
                    View::Var(variable) if generic.contains(&variable)
                );
                let waits = unknown && (pass == Pass::Waiting || generic_receiver);
                // Checking a known receiver's sole method gives an argument
                // error at the call.
                let candidates: Vec<_> = if waits {
                    Vec::new()
                } else if let [only] = owned.as_slice()
                    && (final_pass || !unknown)
                {
                    vec![only.clone()]
                } else {
                    owned
                        .iter()
                        .filter(|implementation| self.fits(&pending, implementation))
                        .cloned()
                        .collect()
                };
                match candidates.as_slice() {
                    // A field read of a receiver of no known type reads the
                    // field of the type whose block it is written in, where
                    // that type has it, and otherwise a record.
                    [] if pending.reach == Reach::Bare
                        && pending.arguments.is_empty()
                        && matches!(
                            self.env.infer.resolve(pending.receiver).view(),
                            View::Var(_)
                        ) =>
                    {
                        if final_pass {
                            let field = self
                                .block_field(&pending)
                                .unwrap_or_else(|| Self::projection(pending.name));
                            self.apply_field(&pending, &field)?;
                            self.work.pending_methods[index].resolved = true;
                            progress = true;
                        } else {
                            next.push(index);
                        }
                    }
                    [] if unknown => next.push(index),
                    // Wait for the result type before suggesting a complete
                    // bound.
                    [] if !final_pass => next.push(index),
                    [] if pending.reach != Reach::Bare && self.postpone(&pending) => {
                        self.work.pending_methods[index].resolved = true;
                        progress = true;
                    }
                    // Report a type mismatch for an existing field rather than
                    // reporting a missing member.
                    [] if let Some(field) = self.declared_field(&pending) => {
                        self.apply_field(&pending, &field)?;
                        self.work.pending_methods[index].resolved = true;
                        progress = true;
                    }
                    [] => {
                        let receiver = self.env.infer.resolve(pending.receiver);
                        let error = match receiver.view() {
                            View::Rigid(_) => self.unbounded(&pending),
                            _ if let Some(error) = self.unordered(&pending, &receiver) => error,
                            _ => self.lacking(&pending, &receiver),
                        };
                        return Err(error);
                    }
                    [candidate] => {
                        if let Some(error) = self.no_numeral(&pending) {
                            return Err(error);
                        }
                        self.work.resolving_requirement = Some(index);
                        let applied = self.apply_method(&pending, candidate);
                        self.work.resolving_requirement = None;
                        applied?;
                        self.work.pending_methods[index].resolved = true;
                        progress = true;
                    }
                    _ => next.push(index),
                }
            }
            next.extend(pushed..self.work.pending_methods.len());
            if next.is_empty() {
                return Ok(());
            }
            if !progress {
                let waiting = next.iter().find(|index| {
                    !matches!(self.env.infer.resolve(self.work.pending_methods[**index].receiver).view(),
                        View::Var(variable) if generic.contains(&variable))
                });
                if final_pass && let Some(&index) = waiting {
                    let pending = self.work.pending_methods[index].clone();
                    if self.is_only_consumed(pending.receiver, &next) {
                        let empty = Ty::variants(Vec::new(), None);
                        self.unify_at(pending.module, pending.span, &pending.receiver, &empty)?;
                        unresolved = next;
                        continue;
                    }
                    return Err(self.undecided(&pending));
                }
                return Ok(());
            }
            unresolved = next;
        }
    }

    /// Only prelude integers support this numeral syntax, even if another type
    /// defines `from_nat`.
    pub(in crate::check) fn no_numeral(&self, pending: &PendingMethod) -> Option<PassError> {
        if pending.numeral != Some(NumeralOperation::Natural) {
            return None;
        }
        let receiver = self.env.infer.resolve(pending.receiver);
        if self.takes_integer_numeral(receiver) {
            return None;
        }
        let shown = show(receiver, &self.names);
        let at = ModuleSite {
            module: pending.module,
            span: pending.span,
        };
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

    /// For a defaulted numeral, point at the member request near the numeral
    /// rather than a later use.
    pub(in crate::check) fn lacking(&self, pending: &PendingMethod, receiver: &Ty) -> PassError {
        if let Some(error) = self.no_numeral(pending) {
            return error;
        }
        let name = self.symbols.text(pending.name);
        let shown = show(receiver, &self.names);
        let error = methods::lacks(&shown, member_kind(pending), name);
        let passed = self.passed_value(pending, *receiver);
        let error = match &pending.defaulted {
            Some(Defaulted {
                written,
                ty: default,
            }) => {
                let at = pending.origin.unwrap_or(ModuleSite {
                    module: pending.module,
                    span: pending.span,
                });
                let default = show(default, &self.names);
                numerals::defaults_to(error.at(at.module, at.span), *written, &default)
            }
            None if let (Some(passed), Some(required)) = (passed, pending.required_by) => {
                let definition = self.required_by(required);
                let error = methods::this_is(error, &shown).at(pending.module, passed);
                match pending.origin {
                    Some(origin) => methods::needed_here(error, origin, definition, name),
                    None => methods::because_of_definition(error, definition, name),
                }
            }
            None => error.at(pending.module, pending.span),
        };
        if let Some(prefix) = pending.site.and_then(|site| self.work.prefixes.get(&site)) {
            return operators::because_of_prefix(error, *prefix);
        }
        let error = self.explain_use(error, pending);
        if pending.reach == Reach::Bare {
            if self.has_getter(pending, *receiver) {
                return methods::call_getter(error);
            }
            if let Some(owner) = self.type_value(pending, *receiver) {
                return self.type_member_called(pending, owner, TypeMemberKind::Value);
            }
            if let Some(error) = self.uncalled(error.clone(), pending, *receiver) {
                return error;
            }
            if let Some(held) = self.held_record(pending.name, receiver) {
                let owner = show(receiver, &self.names);
                return match held.count {
                    1 => records::misnamed_wrapper(error, &owner, held.constructor),
                    _ => records::take_record_out(error, held.constructor, held.at, held.count),
                };
            }
        }
        if let Some(data) = self.record_to_order(pending.name, receiver) {
            return self.uncompared(data, |uncompared| {
                methods::wrapped_record_has_no_order(error, uncompared)
            });
        }
        if let Some(Derivable { member, data }) = self.derivable(pending.name, receiver) {
            let owner = self.symbols.spelling(data.name);
            let variables: Vec<_> = data
                .parameters
                .iter()
                .map(|parameter| self.symbols.text(*parameter))
                .collect();
            return methods::derive_member(error, member, owner, &variables);
        }
        if spelling::converts_to_text(name) {
            let value = pending.places.as_ref().map(|places| places.receiver);
            if let Some(value) = value
                && self.is_bytes(*receiver)
            {
                return error.rewritten(Conversion::Decoding.of(value));
            }
            return methods::call_inspect(error, value);
        }
        if let Some(error) = self.meant_as_list(error.clone(), *receiver) {
            return error;
        }
        let help = self
            .joined(pending)
            .or_else(|| self.taken_out(pending))
            .or_else(|| self.destructured(pending, *receiver))
            .or_else(|| self.converted(pending))
            .or_else(|| self.called_on_type(pending, *receiver))
            .or_else(|| self.function_of_module(pending))
            .or_else(|| self.foreign_method(pending, *receiver));
        if let Some(help) = help {
            return error.rewritten(help);
        }
        let owners = self.env.methods.get(&pending.name).into_iter().flatten();
        let unimported = owners
            .map(|method| method.owner)
            .find_map(|owner| self.unimported_in_row(&error, pending.module, owner, *receiver));
        if let Some(error) = unimported {
            return error;
        }
        let int = self.prelude.int;
        let int_has = self
            .env
            .methods
            .get(&pending.name)
            .is_some_and(|implementations| implementations.iter().any(|it| it.owner == int));
        if *receiver == Ty::named(self.prelude.nat, Vec::new()) && int_has {
            let origin = if pending.defaulted.is_some() {
                NatOrigin::Default
            } else {
                NatOrigin::Known
            };
            let value = pending.places.as_ref().map(|places| places.receiver);
            return methods::method_of_int(error, name, origin, value);
        }
        if let Some(error) = self.untyped_parameter(&error, pending, *receiver) {
            return error;
        }
        match self.similar_member(pending, receiver) {
            Some(similar) => error.did_you_mean(Some(&similar)),
            None => self
                .read_unopened(&error, pending, *receiver)
                .or_else(|| self.of_fields(&error, pending, *receiver))
                .unwrap_or_else(|| self.name_members(error, pending, *receiver)),
        }
    }

    /// Ask for the type of a parameter that was taken to be a record because a
    /// field of it is read, where a type with those fields has the method.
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

    /// The parameter of an unsigned function that the method is called on.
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

    /// A signature of `function` that leaves all but one parameter's type to
    /// inference, as `ask! : (Host, _) => _`.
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

    /// The one argument of the type `ty` in a call that asks a member of it.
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

    /// `files.read!(name)` or `host.read_file!(name)`, for a file that has
    /// to be opened first.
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

    /// Say which fields of the receiver have the method, or one that its name
    /// mentions, as `read_file!` does `files`.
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

    /// The parts of a tuple whose field is read.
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

    /// Say what the receiver's type has, for a member the program writes.
    fn name_members(&self, error: PassError, pending: &PendingMethod, receiver: Ty) -> PassError {
        let View::Named(owner, _) = receiver.view() else {
            return error;
        };
        if !names_member(pending) || pending.required_by.is_some() {
            return error;
        }
        let is_host = self.symbols.spelling(owner) == "Host"
            && (self.declaration(owner)).is_some_and(|data| !self.package.contains(&data.module));
        if is_host {
            return methods::lacks_on_target(error);
        }
        let is_sealed = self.sealed_record(receiver, reader(pending)).is_some();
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

    /// The methods that a value of the type `owner` has.
    fn methods_of(&self, owner: Symbol) -> Vec<Symbol> {
        let takes_value = |method: &MethodImpl| {
            let View::Function([receiver, ..], _) = method.scheme.ty.view() else {
                return false;
            };
            method.owner == owner
                && !matches!(receiver.view(), View::Named(taken, _) if taken != owner)
        };
        let methods = self.env.methods.iter();
        methods
            .filter(|(_, methods)| methods.iter().any(takes_value))
            .map(|(name, _)| *name)
            .collect()
    }

    fn fields_of(&self, owner: Symbol) -> Vec<Symbol> {
        let fields = self.env.fields.iter();
        fields
            .filter(|(_, fields)| fields.iter().any(|field| field.owner == owner))
            .map(|(name, _)| *name)
            .collect()
    }

    /// A method read as a field. Where a function is needed, the help is a
    /// lambda that calls it.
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

    /// The `+` whose operands are both of type `ty`, where `ty` has `concat`
    /// and no `add`.
    pub(in crate::check) fn sum_of(&self, ty: Ty) -> Option<&PendingMethod> {
        self.work.pending_methods.iter().find(|pending| {
            !pending.resolved
                && self.env.infer.resolve(pending.receiver) == ty
                && self.joined(pending).is_some()
        })
    }

    /// What to write for `a + b`, where `concat` joins their type. A number
    /// may have been given the type of the text beside it.
    fn joined(&self, pending: &PendingMethod) -> Option<Rewrite> {
        let receiver = self.env.infer.resolve(pending.receiver);
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let places = pending.places.as_ref()?;
        let [argument] = places.arguments[..] else {
            return None;
        };
        let is_sum = self.is_sum(pending.name) && !names_member(pending);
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

    /// What to write for `to_nat`, `to_f64` and the like on a number that has
    /// another conversion.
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

    /// A method that other languages have on a list or a string, and that Faun
    /// writes with others.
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

    /// `x.sqrt()` for `Math.sqrt(x)`, where nothing is named `Math`.
    fn called_on_type(&self, pending: &PendingMethod, receiver: Ty) -> Option<Rewrite> {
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

    /// `norm(p)` for `p.norm()`, where the module defines `norm`.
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

    /// The value in a `Result` whose own type has the method.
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

    /// Suggest only for a member the program writes, which an operator's or a
    /// bound's is not, and by its spelling only one that takes as many
    /// arguments. Where a field read names a method that takes only the
    /// receiver, the suggestion is the call.
    fn similar_member(&self, pending: &PendingMethod, receiver: &Ty) -> Option<String> {
        if !names_member(pending)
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

    /// Say where a member comes from that the marked code does not write.
    fn explain_use(&self, error: PassError, pending: &PendingMethod) -> PassError {
        let at = ModuleSite {
            module: pending.module,
            span: pending.span,
        };
        let name = self.symbols.text(pending.name);
        if let Some(required) = pending.required_by {
            if error.at == at {
                methods::because_of_definition(error, self.required_by(required), name)
            } else {
                error
            }
        } else if pending.places.is_some() && !names_member(pending) {
            let error = methods::because_of_operator(error, name);
            let receiver = self.env.infer.resolve(pending.receiver);
            let is_number = matches!(receiver.view(), View::Named(owner, _)
                if matches!(self.symbols.spelling(owner), "Int" | "F64" | "F32"));
            if is_number && matches!(name, "and" | "or") {
                methods::no_bits(error)
            } else {
                error
            }
        } else {
            error
        }
    }

    /// The name of the definition as the program writes it.
    fn required_by(&self, required: Requirement) -> &str {
        match self.symbols.spelling(required.definition) {
            // A build replaces `dbg` by one of these.
            "dbg_shown" | "dbg_hidden" => "dbg",
            written => written,
        }
    }

    /// Records lack an intrinsic order, so a declared type supplies its own
    /// `compare`.
    fn record_to_order(&self, member: Symbol, receiver: &Ty) -> Option<&n::Data> {
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let data = self.declaration(owner)?;
        let is_wrapper = || self.wrapped_record(data).is_some();
        (self.prelude.compare == Some(member) && is_wrapper()).then_some(data)
    }

    /// The record with the field that the one constructor of the receiver's
    /// type holds. The type is no wrapper that the field is read through: the
    /// constructor holds more than the record, or is named otherwise than its
    /// type.
    fn held_record(&self, field: Symbol, receiver: &Ty) -> Option<HeldRecord<'_>> {
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let data = self.declaration(owner)?;
        let [only] = data.representation.sum() else {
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

    /// The member of `receiver`'s type that the compiler would derive, if the
    /// package can declare it.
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

    pub(in crate::check) fn unordered(
        &self,
        pending: &PendingMethod,
        receiver: &Ty,
    ) -> Option<PassError> {
        let View::Record(fields, _) = receiver.view() else {
            return None;
        };
        if self.prelude.compare != Some(pending.name) {
            return None;
        }
        let record = show(receiver, &self.names);
        if let Some(data) = self.deriving(pending) {
            let message = self.uncompared(data, |uncompared| {
                methods::compare_not_derivable(uncompared, &record)
            });
            return Some(message.at(pending.module, pending.span));
        }
        let error = methods::lacks(
            &record,
            member_kind(pending),
            self.symbols.text(pending.name),
        );
        let error = self.explain_use(error.at(pending.module, pending.span), pending);
        let sorts = |Requirement { definition, .. }: Requirement| {
            self.symbols.spelling(definition) == "List.sort"
        };
        let key = self.key(fields);
        let order = match (&key, pending.required_by) {
            (Some(key), Some(requirement)) if sorts(requirement) => RecordOrder::SortByKey(key),
            (Some(key), None) => RecordOrder::CompareKeys(key),
            _ => RecordOrder::Wrapper,
        };
        Some(methods::record_has_no_order(error, order))
    }

    /// The type whose derived member uses `pending`.
    fn deriving(&self, pending: &PendingMethod) -> Option<&n::Data> {
        // A derived member's clauses share its signature span.
        let at = ModuleSite {
            module: pending.module,
            span: pending.span,
        };
        self.env
            .methods
            .values()
            .flatten()
            .find(|method| self.env.defined.get(&method.target) == Some(&at))
            .and_then(|method| self.program.data.get(&method.owner))
    }

    pub(in crate::check) fn named(&self, fields: &[(Symbol, Ty)]) -> Vec<Symbol> {
        let mut names: Vec<_> = fields.iter().map(|(name, _)| *name).collect();
        names.sort_by(|a, b| self.symbols.order(*a, *b));
        names
    }

    /// Use name order to make the suggested ordering key deterministic.
    pub(in crate::check) fn key(&self, fields: &[(Symbol, Ty)]) -> Option<String> {
        let names: Vec<_> = self
            .named(fields)
            .into_iter()
            .take(2)
            .map(|name| format!("r.{}", self.symbols.spelling(name)))
            .collect();
        match names.as_slice() {
            [] => None,
            [one] => Some(one.clone()),
            _ => Some(format!("({})", names.join(", "))),
        }
    }

    fn wrapped_record(&self, data: &n::Data) -> Option<ConstructorRecord> {
        let constructor = data.representation.wrapper()?.constructor;
        let scheme = self.env.constructors.get(&constructor)?;
        let View::Function(fields, _) = scheme.ty.view() else {
            return None;
        };
        fields.iter().find_map(|field| match field.view() {
            View::Record(fields, None) => Some(ConstructorRecord {
                constructor,
                fields: self.named(fields),
            }),
            _ => None,
        })
    }

    /// Words an error about `data`, which needs a `compare` of its own.
    fn uncompared<T>(&self, data: &n::Data, written: impl FnOnce(Uncompared<'_>) -> T) -> T {
        let record = self
            .wrapped_record(data)
            .filter(|record| !record.fields.is_empty());
        let fields = record.as_ref().map_or(&[][..], |record| &record.fields);
        let fields: Vec<_> = fields
            .iter()
            .map(|field| self.symbols.spelling(*field))
            .collect();
        written(Uncompared {
            owner: self.symbols.spelling(data.name),
            record: record.map(|record| ComparedRecord {
                constructor: self.symbols.spelling(record.constructor),
                fields: &fields,
            }),
        })
    }

    /// A type only consumed by comparison or display can default to `[]`: no
    /// invocation can receive a value of it.
    pub(in crate::check) fn is_only_consumed(&self, receiver: Ty, waiting: &[usize]) -> bool {
        let receiver = self.env.infer.resolve(receiver);
        if !matches!(receiver.view(), View::Var(_)) {
            return false;
        }
        let consumers = [self.prelude.equals, self.prelude.inspect];
        waiting
            .iter()
            .map(|&index| &self.work.pending_methods[index])
            .filter(|pending| self.env.infer.resolve(pending.receiver) == receiver)
            .all(|pending| pending.numeral.is_none() && consumers.contains(&Some(pending.name)))
    }

    pub(in crate::check) fn undecided(&self, pending: &PendingMethod) -> PassError {
        let member = self.symbols.text(pending.name);
        let mut origin = pending;
        while let Some(index) = origin.parent_requirement {
            origin = &self.work.pending_methods[index];
        }
        let error = if std::ptr::eq(origin, pending) {
            methods::undecided(member, Unknown::Receiver)
        } else {
            let part = Unknown::Part {
                receiver: &show(self.env.infer.resolve(origin.receiver), &self.names),
                member: self.symbols.text(origin.name),
            };
            methods::undecided(member, part)
        };
        error.at(pending.module, pending.span)
    }

    /// The value of the numeral at `pending`, if it is small.
    fn numeral_value(&self, pending: &PendingMethod) -> Option<usize> {
        let numeral = self
            .work
            .pending_numerals
            .iter()
            .find(|numeral| numeral.module == pending.module && numeral.span == pending.span)?;
        usize::try_from(&numeral.magnitude).ok()
    }

    pub(in crate::check) fn unbounded(&self, pending: &PendingMethod) -> PassError {
        let member = self.symbols.text(pending.name);
        let receiver = self.env.infer.resolve(pending.receiver);
        let variable = self.names.variable(receiver);
        let is_type_member = self.work.current.iter().any(|bound| {
            bound.reach == Reach::Type
                && bound.member == pending.name
                && self.env.infer.resolve(bound.owner) == receiver
                && matches!(bound.ty.view(), View::Function([], _))
        });
        if let Some(variable) = variable
            && is_type_member
        {
            return self.type_member_called(pending, variable, TypeMemberKind::Value);
        }
        let error = methods::variable_lacks(variable, member_kind(pending), member)
            .at(pending.module, pending.span);
        if let Some(error) =
            variable.and_then(|variable| self.meant_as_type(error.clone(), variable))
        {
            return error;
        }
        // The caller chooses the type of a numeral here, whatever the
        // signature's `where` says.
        if let (Some(operation), None) = (pending.numeral, pending.required_by) {
            let error = match operation {
                NumeralOperation::Natural => {
                    numerals::integer_on_variable(variable, self.numeral_value(pending))
                }
                NumeralOperation::Decimal => numerals::decimal_on_variable(variable),
                NumeralOperation::Negation => numerals::negative_on_variable(variable),
            };
            return error.at(pending.module, pending.span);
        }
        // A signature bounds methods, never fields, so a bare read of a
        // bounded variable is a missing `()` or a record the signature
        // should write.
        if pending.reach == Reach::Bare && pending.required_by.is_none() {
            let bounded = self.work.current.iter().any(|bound| {
                bound.reach != Reach::Type
                    && bound.member == pending.name
                    && self.env.infer.resolve(bound.owner) == receiver
                    && matches!(bound.ty.view(), View::Function([_], _))
            });
            return if bounded {
                methods::call_getter(error)
            } else {
                methods::write_record(error, variable, member)
            };
        }
        let error = self.explain_use(error, pending);
        let through = pending.required_by.and_then(|required| required.through);
        if let Some(variable) = variable {
            if let Some(alias) = through {
                let alias = self.symbols.spelling(alias);
                return methods::needs_bound(error, MissingBound::Alias { alias, variable });
            }
            // A derived `hash_into` feeds the hasher itself, in code nobody wrote.
            if self.prelude.write_u64 == Some(pending.name) && self.deriving(pending).is_some() {
                let alias = "Hasher";
                return methods::needs_bound(error, MissingBound::Alias { alias, variable });
            }
        }
        let written = variable.and_then(|variable| self.written_bound(pending, variable));
        let bound = written
            .as_deref()
            .map_or(MissingBound::Member(member), MissingBound::Written);
        methods::needs_bound(error, bound)
    }

    pub(in crate::check) fn written_bound(
        &self,
        pending: &PendingMethod,
        variable: &str,
    ) -> Option<String> {
        if pending.reach != Reach::Called {
            return None;
        }
        let parameters: Vec<Ty> = std::iter::once(&pending.receiver)
            .chain(&pending.arguments)
            .map(|ty| self.env.infer.resolve(ty))
            .collect();
        let member = self.symbols.text(pending.name);
        let arrow = Arrow::of_name(member);
        let ty = Ty::function(parameters, arrow, self.env.infer.resolve(pending.result));
        let shown = show(ty, &self.names);
        (!shown.contains('_')).then(|| format!("{variable}.{member} : {shown}"))
    }

    pub(in crate::check) fn field_candidates(&mut self, pending: &PendingMethod) -> Vec<Scheme> {
        if pending.reach != Reach::Bare || !pending.arguments.is_empty() {
            return Vec::new();
        }
        let receiver = self.env.infer.resolve(pending.receiver);
        if let View::Record(fields, tail) = receiver.view() {
            let has = tail.is_some() || fields.iter().any(|(name, _)| *name == pending.name);
            return if has {
                vec![Self::projection(pending.name)]
            } else {
                Vec::new()
            };
        }
        // A field on an unrelated declared type must not change how an unknown
        // receiver is inferred.
        let View::Named(owner, _) = receiver.view() else {
            return Vec::new();
        };
        // A sealed type's field is no candidate where it is hidden, so the
        // read is refused below.
        if self.sealed_record(receiver, reader(pending)).is_some() {
            return Vec::new();
        }
        let Some(fields) = self.env.fields.get(&pending.name) else {
            return Vec::new();
        };
        fields
            .iter()
            .filter(|field| field.owner == owner)
            .filter(|field| {
                self.env.infer.probe(|trial| {
                    apply_signature(trial, pending, &field.scheme, &self.names).is_ok()
                })
            })
            .map(|field| field.scheme.clone())
            .collect()
    }

    /// Whether `receiver`'s type has a method of the pending name that takes
    /// only the receiver, which `p.name()` would call.
    fn has_getter(&self, pending: &PendingMethod, receiver: Ty) -> bool {
        self.is_getter(pending.name, receiver)
    }

    /// Whether the receiver's type has a method of the name that takes only
    /// the receiver.
    fn is_getter(&self, name: Symbol, receiver: Ty) -> bool {
        let View::Named(owner, _) = self.env.infer.resolve(receiver).view() else {
            return false;
        };
        self.env
            .methods
            .get(&name)
            .into_iter()
            .flatten()
            .any(|method| {
                method.owner == owner
                    && matches!(method.source, MethodSource::Definition)
                    && matches!(method.scheme.ty.view(), View::Function(parameters, _) if parameters.len() == 1)
            })
    }

    /// Whether a call of the member could pass this many arguments beside the
    /// receiver. A field is not a method, and is never ruled out.
    fn can_take(&self, member: Symbol, receiver: Ty, arguments: usize) -> bool {
        let View::Named(owner, _) = receiver.view() else {
            return true;
        };
        let methods = self.env.methods.get(&member).into_iter().flatten();
        let mut counts = methods
            .filter(|method| method.owner == owner)
            .filter_map(|method| match method.scheme.ty.view() {
                View::Function(parameters, _) => Some(parameters.len()),
                _ => None,
            })
            .peekable();
        counts.peek().is_none() || counts.any(|count| count == arguments + 1)
    }

    /// The type that `receiver` is, where its block has a value of the
    /// pending name, which is named through the type and not read from a
    /// receiver.
    fn type_value(&self, pending: &PendingMethod, receiver: Ty) -> Option<&str> {
        let View::Named(owner, _) = self.env.infer.resolve(receiver).view() else {
            return None;
        };
        let is_value = self.env.methods.get(&pending.name)?.iter().any(|method| {
            method.owner == owner && matches!(method.scheme.ty.view(), View::Function([], _))
        });
        is_value.then(|| self.symbols.spelling(owner))
    }

    pub(in crate::check) fn declared_field(&self, pending: &PendingMethod) -> Option<Scheme> {
        if pending.reach != Reach::Bare || !pending.arguments.is_empty() {
            return None;
        }
        self.declared_field_of(pending.name, pending.receiver)
    }

    fn declared_field_of(&self, name: Symbol, receiver: Ty) -> Option<Scheme> {
        let View::Named(owner, _) = self.env.infer.resolve(receiver).view() else {
            return None;
        };
        let fields = self.env.fields.get(&name)?;
        let field = fields.iter().find(|field| field.owner == owner)?;
        Some(field.scheme.clone())
    }

    /// The field of the type whose block `pending` is written in, which a
    /// read of a value of no known type means.
    fn block_field(&self, pending: &PendingMethod) -> Option<Scheme> {
        let block = pending.block?;
        let fields = self.env.fields.get(&pending.name)?;
        let field = fields.iter().find(|field| field.owner == block)?;
        Some(field.scheme.clone())
    }

    /// Skip spreading when no pending receiver can gain information, because
    /// each spread scans the whole worklist.
    pub(in crate::check) fn may_spread(
        &self,
        unresolved: &[usize],
        generic: &HashSet<u32>,
    ) -> bool {
        !generic.is_empty()
            && unresolved.iter().any(|&index| {
                matches!(
                    self.env.infer.resolve(self.work.pending_methods[index].receiver).view(),
                    View::Var(variable) if !generic.contains(&variable)
                )
            })
    }

    pub(in crate::check) fn spread_generic(&self, start: usize, generic: &mut HashSet<u32>) {
        loop {
            let before = generic.len();
            let bound: Vec<u32> = generic
                .iter()
                .flat_map(|&variable| free_variables(self.env.infer.resolve(Ty::var(variable))))
                .collect();
            generic.extend(bound);
            for pending in &self.work.pending_methods[start..] {
                let receiver = free_variables(self.env.infer.resolve(pending.receiver));
                if receiver.iter().any(|variable| generic.contains(variable)) {
                    generic.extend(receiver);
                    for ty in pending.arguments.iter().chain([&pending.result]) {
                        generic.extend(free_variables(self.env.infer.resolve(ty)));
                    }
                }
            }
            if generic.len() == before {
                return;
            }
        }
    }

    /// The scheme must be instantiated before linking either variable.
    pub(in crate::check) fn projection(name: Symbol) -> Scheme {
        let (field, rest) = (u32::MAX, u32::MAX - 1);
        Scheme {
            variables: vec![field, rest],
            ty: Ty::function(
                vec![Ty::record(
                    vec![(name, Ty::var(field))],
                    Some(Ty::var(rest)),
                )],
                Arrow::Pure,
                Ty::var(field),
            ),
        }
    }

    /// Structural members depend on each component's implementation. An open
    /// record or tag row cannot supply all components.
    pub(in crate::check) fn structural(
        &mut self,
        pending: &PendingMethod,
        pass: Pass,
    ) -> Result<Option<bool>, PassError> {
        // A structural member is a method, which a bare read never calls.
        if pending.reach == Reach::Bare {
            return Ok(Some(false));
        }
        let receiver = self.env.infer.resolve(pending.receiver);
        let components = match receiver.view() {
            View::Tuple(members) => members.to_vec(),
            View::Record(fields, _) => fields.iter().map(|(_, ty)| *ty).collect(),
            View::Variants(tags, _) => tags
                .iter()
                .flat_map(|(_, fields)| fields.iter().copied())
                .collect(),
            _ => return Ok(Some(false)),
        };
        // Prelude symbols decide which operations exist independently of their
        // diagnostic names.
        let is = |member: Option<Symbol>| member == Some(pending.name);
        // A tag row feeds its hasher a word for the tag's name.
        let fed_word = match receiver.view() {
            View::Variants(..) => self.prelude.write_u64.zip(self.prelude.u64_()),
            _ => None,
        };
        let hashing = is(self.prelude.hash_into)
            && (fed_word.is_some() || !matches!(receiver.view(), View::Variants(..)))
            && pending.arguments.len() == 1;
        let return_ty = if is(self.prelude.equals) {
            Ty::named(self.prelude.bool_, Vec::new())
        } else if is(self.prelude.compare) && matches!(receiver.view(), View::Tuple(_)) {
            Ty::named(self.prelude.order, Vec::new())
        } else if is(self.prelude.inspect) {
            Ty::named(self.prelude.str_, Vec::new())
        } else if hashing {
            pending.arguments[0]
        } else {
            return Ok(Some(false));
        };
        if let View::Record(_, Some(tail)) = receiver.view() {
            if pass != Pass::Final && matches!(tail.view(), View::Var(_)) {
                return Ok(None);
            }
            return Err(self.lacks_component(pending, receiver, Rest::Fields));
        }
        // Close row tails only after inference has finished filling them.
        if let View::Variants(_, Some(tail)) = receiver.view() {
            match tail.view() {
                View::Var(_) if pass != Pass::Final => return Ok(None),
                View::Var(_) => {}
                _ => {
                    return Err(self.lacks_component(pending, receiver, Rest::Tags));
                }
            }
        }
        let unary = is(self.prelude.inspect);
        match pending.arguments.as_slice() {
            [] if unary => {}
            [_] if hashing => {}
            [other] if !unary => self.unify_at(pending.module, pending.span, other, &receiver)?,
            _ => return Ok(Some(false)),
        }
        self.unify_at(pending.module, pending.span, &return_ty, &pending.result)?;
        for component in &components {
            if self.env.infer.is_label(*component) {
                continue;
            }
            let arguments = if unary {
                Vec::new()
            } else if hashing {
                vec![return_ty]
            } else {
                vec![*component]
            };
            let required = required_part(pending, *component, pending.name, arguments, return_ty);
            self.work.pending_methods.push(required);
        }
        if let Some((write_u64, u64_)) = fed_word.filter(|_| hashing) {
            let word = vec![Ty::named(u64_, Vec::new())];
            let required = required_part(pending, return_ty, write_u64, word, return_ty);
            self.work.pending_methods.push(required);
        }
        if let Some(site) = pending.site {
            self.work.checked.methods.insert(site, pending.name);
        }
        Ok(Some(true))
    }

    /// A structural member needs one from every part of `receiver`, and the
    /// parts that `rest` stands for are not known.
    fn lacks_component(&self, pending: &PendingMethod, receiver: Ty, rest: Rest) -> PassError {
        let shown = show(receiver, &self.names);
        let name = self.symbols.text(pending.name);
        let error = methods::lacks(&shown, MemberKind::Method, name);
        types::caller_chooses(error.at(pending.module, pending.span), rest)
    }

    /// The methods `pending` may call, of which a bare read has none.
    pub(in crate::check) fn owned_methods(&self, pending: &PendingMethod) -> Vec<MethodImpl> {
        if pending.reach == Reach::Bare {
            return Vec::new();
        }
        let implementations = self
            .env
            .methods
            .get(&pending.name)
            .map_or(&[][..], Vec::as_slice);
        let receiver = self.env.infer.resolve(pending.receiver);
        // A bound is a candidate for an unknown receiver because it may resolve
        // to a rigid variable.
        let bounded = self
            .work
            .current
            .iter()
            .filter(|bound| {
                bound.member == pending.name
                    && (bound.reach == Reach::Type) == (pending.reach == Reach::Type)
                    && match receiver.view() {
                        View::Rigid(_) => self.env.infer.resolve(bound.owner) == receiver,
                        View::Var(_) => true,
                        _ => false,
                    }
            })
            .map(|bound| MethodImpl {
                owner: pending.name,
                target: pending.name,
                scheme: Scheme {
                    variables: Vec::new(),
                    ty: bound.ty,
                },
                source: MethodSource::Bound,
            });
        // A numeral's type is one of the closed list of numeral types, so
        // its methods are those types' and never another visible type's.
        let owners = match receiver.view() {
            View::Named(owner, _) => vec![owner],
            View::Var(_) => self.numeral_types(receiver),
            _ => Vec::new(),
        };
        implementations
            .iter()
            .filter(|implementation| owners.contains(&implementation.owner))
            .cloned()
            .chain(bounded)
            .collect()
    }

    /// The types an undecided `ty` may be, where a numeral decides them: a
    /// numeral's type is one of the closed list of numeral types, and what a
    /// method of such a receiver returns is one of those methods' results.
    /// Otherwise none, and the receiver's methods wait for its type.
    fn numeral_types(&self, ty: Ty) -> Vec<Symbol> {
        self.numeral_types_within(ty, NUMERAL_CHAIN)
    }

    fn numeral_types_within(&self, ty: Ty, depth: usize) -> Vec<Symbol> {
        let work = &self.work;
        let written = work
            .held_numerals
            .iter()
            .copied()
            .chain(work.component_numerals..work.pending_numerals.len())
            .map(|index| &work.pending_numerals[index])
            .find(|numeral| !numeral.resolved && self.env.infer.resolve(numeral.ty) == ty)
            .map(|numeral| numeral.scale.is_some());
        let methods = || {
            work.held_methods
                .iter()
                .copied()
                .chain(work.component_methods..work.pending_methods.len())
                .map(|index| &work.pending_methods[index])
        };
        let required = || {
            methods()
                .filter(|pending| {
                    !pending.resolved && self.env.infer.resolve(pending.receiver) == ty
                })
                .find_map(|pending| match pending.numeral {
                    Some(NumeralOperation::Natural) => Some(false),
                    Some(NumeralOperation::Decimal) => Some(true),
                    Some(NumeralOperation::Negation) | None => None,
                })
        };
        match written.or_else(required) {
            Some(true) => return self.prelude.floats.iter().map(|float| float.ty).collect(),
            Some(false) => {
                return [self.prelude.nat, self.prelude.int]
                    .into_iter()
                    .chain(self.prelude.words.iter().map(|word| word.ty))
                    .collect();
            }
            None => {}
        }
        let Some(depth) = depth.checked_sub(1) else {
            return Vec::new();
        };
        let Some(call) = methods().find(|pending| {
            !pending.resolved
                && pending.reach == Reach::Called
                && self.env.infer.resolve(pending.result) == ty
        }) else {
            return Vec::new();
        };
        let owners = self.numeral_types_within(self.env.infer.resolve(call.receiver), depth);
        let mut results: Vec<Symbol> = self
            .env
            .methods
            .get(&call.name)
            .into_iter()
            .flatten()
            .filter(|implementation| owners.contains(&implementation.owner))
            .filter_map(|implementation| match implementation.scheme.ty.view() {
                View::Function(_, result) => match result.view() {
                    View::Named(owner, _) => Some(owner),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        results.sort_unstable();
        results.dedup();
        results
    }

    pub(in crate::check) fn fits(
        &mut self,
        pending: &PendingMethod,
        implementation: &MethodImpl,
    ) -> bool {
        let names = &self.names;
        self.env
            .infer
            .probe(|trial| apply_signature(trial, pending, &implementation.scheme, names).is_ok())
    }

    pub(in crate::check) fn apply_field(
        &mut self,
        pending: &PendingMethod,
        scheme: &Scheme,
    ) -> Result<(), PassError> {
        if let Some(error) = self.sealed_read(pending) {
            return Err(error);
        }
        apply_signature(&mut self.env.infer, pending, scheme, &self.names)
            .map_err(|misfit| self.misfit(pending, misfit, None))?;
        self.merge_read(pending)?;
        // A bound satisfied by a field needs no method at the original access.
        if let Some(site) = pending.site {
            self.work.checked.projections.insert(site, pending.name);
        }
        Ok(())
    }

    /// A field read of a sealed type where [`reader`] cannot see it. Where
    /// the type has a getter of the field's name, the help calls it.
    fn sealed_read(&self, pending: &PendingMethod) -> Option<PassError> {
        let at = ModuleSite {
            module: pending.module,
            span: pending.span,
        };
        let written = pending.origin.unwrap_or(at);
        let data = self.sealed_record(pending.receiver, reader(pending))?;
        let error = self.sealed_fields(data, at, FieldUse::Read(pending.name));
        let error = self.explain_use(error, pending);
        if written == at && self.has_getter(pending, pending.receiver) {
            return Some(methods::call_getter(error));
        }
        let error = if written == at {
            error
        } else {
            records::read_here(error, written, self.symbols.text(pending.name))
        };
        Some(self.unseal(error, data))
    }

    /// The type whose name the constructor at `span` has, so that `A.add(3)`
    /// calls the type's member and not the value's method.
    fn type_named_by(&self, module: ModuleId, span: Span) -> Option<Symbol> {
        let word = (self.program).find_expression(module, |each| each.span == span)?;
        let h::ExprKind::Constructor(constructor) = word.kind else {
            return None;
        };
        let spelled = self.symbols.spelling(constructor);
        self.constructor_owner(constructor)
            .filter(|&owner| self.symbols.spelling(owner) == spelled)
    }

    /// Point at an ill-typed argument or operator operand, where the caller can
    /// edit it.
    pub(in crate::check) fn misfit(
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
            return self.misfit_bound(pending, at, parameter, &reason);
        };
        if places.same_operands {
            let name = self.symbols.text(pending.name);
            let error = operators::operands_differ(name).at(module, pending.span);
            // `compare` returns an `Order`, and the operator a `Bool`.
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

    /// The member that `pending` calls on a value, if no value can be its
    /// receiver.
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

    fn type_member_called(
        &self,
        pending: &PendingMethod,
        owner: &str,
        kind: TypeMemberKind,
    ) -> PassError {
        let name = self.symbols.text(pending.name);
        let member = methods::TypeMember { owner, name, kind };
        let at = ModuleSite {
            module: pending.module,
            span: pending.span,
        };
        let error = methods::no_method(member).at(at.module, at.span);
        let Some(Requirement { definition, .. }) = pending.required_by else {
            return if names_member(pending) {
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

    /// A bound's member is called where no argument is written.
    fn misfit_bound(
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
            && names_member(pending)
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
        let at = ModuleSite {
            module: pending.module,
            span: pending.span,
        };
        if self.work.causes.contains_key(&at) || matches!(reason, Mismatch::NotAmong { .. }) {
            let error = self.mismatch(at.module, at.span, &returned, &pending.result, reason);
            return self.explain_recorded(error, at, Some(pending.result));
        }
        let result = self.env.infer.resolve(pending.result);
        let carried = self.carried(at, result);
        if carried.is_some() || (pending.places.is_some() && !names_member(pending)) {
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

    pub(in crate::check) fn miscounted_method(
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

    /// What a call with more arguments than its method takes was meant to be.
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

    /// The one lambda of a call that is passed too early. No type variable is
    /// a function, so the value after it was meant to be before it.
    fn lambda_too_early(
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

    pub(in crate::check) fn apply_method(
        &mut self,
        pending: &PendingMethod,
        implementation: &MethodImpl,
    ) -> Result<(), PassError> {
        if let Some(error) = self.lambda_too_early(pending, implementation) {
            return Err(error);
        }
        let replacements = apply_signature(
            &mut self.env.infer,
            pending,
            &implementation.scheme,
            &self.names,
        )
        .map_err(|misfit| self.misfit(pending, misfit, Some(implementation.target)))?;
        // Calls through bounds choose their implementation only during
        // specialization.
        if implementation.source == MethodSource::Bound {
            if let Some(site) = pending.site {
                self.work.bound_sites.push(BoundSite {
                    site,
                    binding: BoundMember {
                        owner: pending.receiver,
                        member: pending.name,
                    },
                });
            }
        } else {
            if let Some(site) = pending.site {
                self.work
                    .checked
                    .methods
                    .insert(site, implementation.target);
            }
            self.oblige(
                pending.module,
                pending.span,
                implementation.target,
                &replacements,
            )?;
        }
        Ok(())
    }
}

fn member_kind(pending: &PendingMethod) -> MemberKind {
    match pending.reach {
        Reach::Bare => MemberKind::Field,
        Reach::Type if names_member(pending) => MemberKind::Member,
        Reach::Called | Reach::Type => MemberKind::Method,
    }
}

/// The `member` that a structural `pending` needs from a part of its receiver
/// or from its hasher.
const fn required_part(
    pending: &PendingMethod,
    owner: Ty,
    member: Symbol,
    arguments: Vec<Ty>,
    result: Ty,
) -> PendingMethod {
    PendingMethod {
        site: None,
        module: pending.module,
        span: pending.span,
        name: member,
        receiver: owner,
        arguments,
        result,
        reach: Reach::Called,
        resolved: false,
        required_by: None,
        parent_requirement: pending.parent_requirement,
        numeral: None,
        origin: pending.origin,
        block: pending.block,
        defaulted: pending.defaulted,
        places: None,
    }
}

/// An operator's member is not written.
fn names_member(pending: &PendingMethod) -> bool {
    let places = pending.places.as_ref();
    pending.reach == Reach::Bare || places.is_some_and(|places| places.member.is_some())
}

/// The module that wrote a member's use: for a bound, the definition that
/// used it, and not the call that meets the bound.
fn reader(pending: &PendingMethod) -> ModuleId {
    pending
        .origin
        .map_or(pending.module, |origin| origin.module)
}
