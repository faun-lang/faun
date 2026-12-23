use super::{
    Advised, BoundMember, BoundSite, CallMismatch, Checker, ConstructorRecord, Defaulted, HashSet,
    MethodImpl, MethodSource, ModuleSite, NumeralOperation, Pass, PassError, PendingMethod, Reach,
    Requirement, Scheme, SuppliedArguments, Symbol, Ty, TypePair, View, apply_signature,
    argument_at, counted, defect, extra_arguments, free_variables, given, h, missing_arguments, n,
    show, show_pair,
};
use crate::ModuleId;
use crate::ast::Arrow;
use crate::check::calls::PassedArguments;
use crate::check::conversions::{Operand, concatenation};
use crate::check::{
    Callee, Cause, FieldUse, Mismatch, NUMERAL_NOTE, TO_STR_HELP, TO_STR_NOTE, TypedSpan,
};
use crate::diagnostic::{Piece, Rewrite, with_article};
use crate::spelling::{self, closest};

/// How many method calls a numeral's types are followed through.
const NUMERAL_CHAIN: usize = 8;

/// A member of a type that no value of the type can call.
struct TypeMember {
    owner: Symbol,
    kind: TypeMemberKind,
}

#[derive(Clone, Copy)]
enum TypeMemberKind {
    Value,
    Function,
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
        let message = pending.required_by.map_or_else(
            || format!("this numeral cannot be {}", with_article(&shown)),
            |Requirement { definition, .. }| {
                let definition = self.symbols.spelling(definition);
                format!(
                    "`{definition}` needs a numeral type, not {}",
                    with_article(&shown)
                )
            },
        );
        let error = PassError::at(pending.module, pending.span, message).note(NUMERAL_NOTE);
        let at = ModuleSite {
            module: pending.module,
            span: pending.span,
        };
        let error = self.explain_recorded(error, at, Some(receiver));
        Some(match pending.origin {
            Some(ModuleSite { module, span })
                if (module, span) != (pending.module, pending.span) =>
            {
                error.also(
                    module,
                    span,
                    format!("this numeral would be {}", with_article(&shown)),
                )
            }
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
        let message = format!("`{shown}` has no {} `{name}`", member_noun(pending));
        let error = match &pending.defaulted {
            Some(Defaulted {
                written: ModuleSite { module, span },
                ty: default,
            }) => {
                let ModuleSite {
                    module: at_module,
                    span: at_span,
                } = pending.origin.unwrap_or(ModuleSite {
                    module: pending.module,
                    span: pending.span,
                });
                let default = show(default, &self.names);
                PassError::at(at_module, at_span, message).also(
                    *module,
                    *span,
                    format!("this numeral defaults to `{default}`"),
                )
            }
            None => PassError::at(pending.module, pending.span, message),
        };
        if let Some(prefix) = pending.site.and_then(|site| self.work.prefixes.get(&site)) {
            return prefix.explain(error);
        }
        let error = self.explain_use(error, pending);
        if pending.reach == Reach::Bare {
            if self.has_getter(pending, *receiver) {
                return error.complete("call the method", "()");
            }
            if let Some(owner) = self.type_value(pending, *receiver) {
                return self.type_member_called(pending, owner, TypeMemberKind::Value);
            }
            if let Some(error) = self.uncalled(error.clone(), pending, *receiver) {
                return error;
            }
            if let Some(constructor) = self.misnamed_wrapper(pending.name, receiver) {
                let owner = show(receiver, &self.names);
                return error
                    .note("a record's fields are read through a constructor named like its type")
                    .help(format!(
                        "name the constructor `{owner}`, or take the record out first: `{constructor}(fields) = …`"
                    ));
            }
        }
        if let Some(data) = self.record_to_order(pending.name, receiver) {
            let name = self.symbols.spelling(data.name);
            return error
                .note(format!("`{name}` contains a record, which has no order"))
                .help(self.write_compare(data));
        }
        if let Some(help) = self.derivable(pending.name, receiver) {
            return error.help(help);
        }
        if spelling::converts_to_text(name) {
            return error.note(TO_STR_NOTE).help(TO_STR_HELP);
        }
        let help = self
            .joined(pending)
            .or_else(|| self.taken_out(pending))
            .or_else(|| self.converted(pending));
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
            let help = if pending.defaulted.is_some() {
                "give it the type `Int` in a signature, or convert it: `Int.of_nat(…)`"
            } else {
                "convert it to an `Int`: `Int.of_nat(…)`"
            };
            return error
                .note(format!("`Int` has a method `{name}`"))
                .help(help);
        }
        error.did_you_mean(self.similar_member(pending, receiver).as_deref())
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
        let error = error.note(format!("`{name}` is a method, which can only be called"));
        let View::Function(parameters, _) = self.env.infer.resolve(pending.result).view() else {
            return Some(error.complete("call it", "(…)"));
        };
        let parameters: Vec<String> = match parameters.len() {
            1 => vec!["x".to_owned()],
            count => (1..=count).map(|at| format!("x{at}")).collect(),
        };
        let parameters = parameters.join(", ");
        let code = vec![
            Piece::Text(format!("|{parameters}| ")),
            Piece::Source(pending.span),
            Piece::Text(format!("({parameters})")),
        ];
        Some(error.rewrite("pass a lambda that calls it", code))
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

    /// `a + b` written with `concat`. An operand is spliced into a string
    /// where a number was given the type of the text beside it.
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
        let is_string = |span| {
            let string = |written: &h::Expr| {
                written.span == span && matches!(written.kind, h::ExprKind::String(_))
            };
            self.program
                .find_expression(pending.module, string)
                .is_some()
        };
        let operand = |span| Operand {
            span,
            is_spliced: has_number && !is_string(span),
        };
        Some(concatenation(operand(places.receiver), operand(argument)))
    }

    /// What to write for `to_nat`, `to_f64` and the like on a number that has
    /// another conversion.
    fn converted(&self, pending: &PendingMethod) -> Option<Rewrite> {
        let target = self.symbols.text(pending.name).strip_prefix("to_")?;
        let places = pending.places.as_ref()?;
        let conversion = self.conversion_to(pending.receiver, target)?;
        Some(conversion.of(places.receiver))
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
        let has_receiver = |method: &MethodImpl| {
            match method.scheme.ty.view() {
            View::Function(parameters, _) => parameters.first().is_some_and(|parameter| {
                !matches!(parameter.view(), View::Named(taken, _) if taken != method.owner)
            }),
            _ => false,
        }
        };
        let members: Vec<Symbol> = match receiver.view() {
            View::Record(fields, _) => fields.iter().map(|(name, _)| *name).collect(),
            View::Named(owner, _) => {
                let methods = self.env.methods.iter().filter(|(_, implementations)| {
                    implementations
                        .iter()
                        .any(|method| method.owner == owner && has_receiver(method))
                });
                let fields = self
                    .env
                    .fields
                    .iter()
                    .filter(|(_, fields)| fields.iter().any(|field| field.owner == owner));
                methods
                    .map(|(name, _)| *name)
                    .chain(fields.map(|(name, _)| *name))
                    .collect()
            }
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
        if let Some(Requirement { definition, .. }) = pending.required_by {
            let definition = match self.symbols.spelling(definition) {
                // A build replaces `dbg` by one of these.
                "dbg_shown" | "dbg_hidden" => "dbg",
                written => written,
            };
            if error.at == at {
                error.note(format!("`{definition}` needs `{name}`"))
            } else {
                error
            }
        } else if pending.places.is_some() && !names_member(pending) {
            error.note(format!("this operator calls `{name}`"))
        } else {
            error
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

    /// The constructor of a type of one constructor, holding one record
    /// with the field, that is named otherwise than its type, so the type is
    /// no wrapper and the field is not read through it.
    fn misnamed_wrapper(&self, field: Symbol, receiver: &Ty) -> Option<&str> {
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let data = self.declaration(owner)?;
        let [only] = data.constructors.as_slice() else {
            return None;
        };
        let scheme = self.env.constructors.get(&only.name)?;
        let View::Function([record], _) = scheme.ty.view() else {
            return None;
        };
        let View::Record(fields, _) = record.view() else {
            return None;
        };
        fields
            .iter()
            .any(|(name, _)| *name == field)
            .then(|| self.symbols.spelling(only.name))
    }

    pub(in crate::check) fn derivable(&self, member: Symbol, receiver: &Ty) -> Option<String> {
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let data = self.declaration(owner)?;
        if !self.package.contains(&data.module) {
            return None;
        }
        let name = self.symbols.spelling(owner);
        let variables: Vec<_> = data
            .parameters
            .iter()
            .map(|parameter| self.symbols.text(*parameter))
            .collect();
        let ty = if variables.is_empty() {
            name.to_owned()
        } else {
            format!("{name}({})", variables.join(", "))
        };
        let is = |derived: Option<Symbol>| derived == Some(member);
        let (shape, bound): (String, fn(&str) -> String) = if is(self.prelude.equals) {
            (format!("({ty}, {ty}) -> Bool"), |a| {
                format!("Equatable({a})")
            })
        } else if is(self.prelude.compare) {
            (format!("({ty}, {ty}) -> Order"), |a| {
                format!("Ordered({a})")
            })
        } else if is(self.prelude.inspect) {
            (format!("{ty} -> Str"), |a| format!("Printable({a})"))
        } else if is(self.prelude.hash_into) {
            (format!("({ty}, h) -> h"), |a| {
                format!("{a}.hash_into : ({a}, h) -> h")
            })
        } else {
            return None;
        };
        let mut bounds: Vec<_> = variables.iter().map(|variable| bound(variable)).collect();
        if is(self.prelude.hash_into) {
            bounds.insert(0, "Hasher(h)".to_owned());
        }
        let bounds = if bounds.is_empty() {
            String::new()
        } else {
            format!(" where {}", bounds.join(" & "))
        };
        let member = self.symbols.text(member);
        Some(format!(
            "derive it in the block of `{name}`: `{member} : {shape}{bounds}`"
        ))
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
            let name = self.symbols.spelling(data.name);
            let message = format!("the compiler cannot derive `compare` for `{name}`");
            return Some(
                PassError::at(pending.module, pending.span, message)
                    .note(format!(
                        "`{name}` contains `{record}`, and a record has no order"
                    ))
                    .help(self.write_compare(data)),
            );
        }
        let message = format!("`{record}` has no {} `compare`", member_noun(pending));
        let error = PassError::at(pending.module, pending.span, message);
        let error = self.explain_use(error, pending);
        let error = error.note("a record has no order");
        let sorts = |Requirement { definition, .. }: Requirement| {
            self.symbols.spelling(definition) == "List.sort"
        };
        Some(error.help(match (self.key(fields), pending.required_by) {
            (Some(key), Some(requirement)) if sorts(requirement) => {
                format!("sort by a key: `sort_on(|r| {key})`")
            }
            (Some(key), None) => format!("compare a key of each record, such as `{key}`"),
            _ => "wrap the record in a type with a `compare` clause".to_owned(),
        }))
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
        let constructor = data.wrapper.as_ref()?.constructor;
        let scheme = self.env.constructors.get(&constructor)?;
        let View::Function(fields, _) = scheme.ty.view() else {
            return None;
        };
        fields.iter().find_map(|field| match field.view() {
            View::Record(fields, None) => Some(ConstructorRecord {
                constructor,
                first: self.named(fields).first().copied(),
            }),
            _ => None,
        })
    }

    pub(in crate::check) fn write_compare(&self, data: &n::Data) -> String {
        let name = self.symbols.spelling(data.name);
        let example = self.wrapped_record(data).and_then(|record| {
            let field = self.symbols.spelling(record.first?);
            let constructor = self.symbols.spelling(record.constructor);
            Some(format!(
                ": `compare({constructor}(a), {constructor}(b)) -> a.{field}.compare(b.{field})`"
            ))
        });
        format!(
            "write a `compare` clause in the block of `{name}`{}",
            example.unwrap_or_default()
        )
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
        let message = format!("the compiler cannot infer which `{member}` this calls");
        let mut origin = pending;
        while let Some(index) = origin.parent_requirement {
            origin = &self.work.pending_methods[index];
        }
        let note = if std::ptr::eq(origin, pending) {
            "nothing decides the type of the value it is called on".to_owned()
        } else {
            let receiver = show(self.env.infer.resolve(origin.receiver), &self.names);
            let owner = self.symbols.text(origin.name);
            format!(
                "`{owner}` on {} needs the `{member}` of an unknown type, `_`",
                with_article(&receiver)
            )
        };
        PassError::at(pending.module, pending.span, message)
            .note(note)
            .help("give the value a type in a signature")
    }

    /// A member name for the numeral at `pending`, such as `two` for `2`.
    fn numeral_word(&self, pending: &PendingMethod) -> &'static str {
        const WORDS: [&str; 11] = [
            "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
        ];
        self.work
            .pending_numerals
            .iter()
            .find(|numeral| numeral.module == pending.module && numeral.span == pending.span)
            .and_then(|numeral| usize::try_from(&numeral.magnitude).ok())
            .and_then(|magnitude| WORDS.get(magnitude).copied())
            .unwrap_or("value")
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
        let message = variable.map_or_else(
            || {
                format!(
                    "this type variable has no {} `{member}`",
                    member_noun(pending)
                )
            },
            |variable| {
                format!(
                    "type variable `{variable}` has no {} `{member}`",
                    member_noun(pending)
                )
            },
        );
        if let Some(error) = variable.and_then(|variable| {
            let error = PassError::at(pending.module, pending.span, &message);
            self.meant_as_type(error, variable)
        }) {
            return error;
        }
        // A numeral implicitly requires a member, so the diagnostic names both
        // the numeral and its complete bound.
        if let (Some(operation), None) = (pending.numeral, pending.required_by) {
            let named = variable.unwrap_or("a");
            let what = match operation {
                NumeralOperation::Natural => "a numeral",
                NumeralOperation::Decimal => "a decimal",
                NumeralOperation::Negation => {
                    let message = variable.map_or_else(
                        || "this type variable cannot be a negative numeral".to_owned(),
                        |variable| {
                            format!("type variable `{variable}` cannot be a negative numeral")
                        },
                    );
                    let bound = format!("{named}.neg : {named} -> {named}");
                    return PassError::at(pending.module, pending.span, message)
                        .label(format!("negating this numeral needs `{named}.{member}`"))
                        .help(add_bound(&bound));
                }
            };
            let message = variable.map_or_else(
                || format!("this type variable cannot be {what}"),
                |variable| format!("type variable `{variable}` cannot be {what}"),
            );
            // A numeral is only ever a built-in number, whatever the
            // signature's `where` says, so the honest way to a value of the
            // variable's type is one the caller supplies.
            let (note, example) = if operation == NumeralOperation::Decimal {
                ("a decimal can only be `F32` or `F64`", "half")
            } else {
                (
                    "a numeral can only be `Nat`, `Int`, `U8`, `U16`, `U32` or `U64`",
                    self.numeral_word(pending),
                )
            };
            return PassError::at(pending.module, pending.span, message)
                .note(note)
                .help(format!(
                    "take the value as a parameter, or require a member such as `{named}.{example} : {named}`"
                ));
        }
        let error = PassError::at(pending.module, pending.span, message);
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
                error.complete("call the method", "()")
            } else {
                let field = self.symbols.text(pending.name);
                error.note("a signature cannot bound a field").help(format!(
                    "write a record with the field: `{{{field}: _, *}}`"
                ))
            };
        }
        let written = variable.and_then(|variable| self.written_bound(pending, variable));
        let help = written.map_or_else(
            || format!("add a bound for `{member}` to the signature's `where`"),
            |bound| add_bound(&bound),
        );
        let error = self.explain_use(error, pending);
        let through = pending.required_by.and_then(|required| required.through);
        error.help(match (through, variable) {
            (Some(alias), Some(variable)) => {
                add_bound(&format!("{}({variable})", self.symbols.spelling(alias)))
            }
            // A derived `hash_into` feeds the hasher itself, in code nobody wrote.
            (None, Some(variable))
                if self.prelude.write_u64 == Some(pending.name)
                    && self.deriving(pending).is_some() =>
            {
                add_bound(&format!("Hasher({variable})"))
            }
            _ => help,
        })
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
        let spelled = self.symbols.text(pending.name);
        let hashing = is(self.prelude.hash_into)
            && matches!(receiver.view(), View::Tuple(_) | View::Record(..))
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
            return Err(PassError::at(
                pending.module,
                pending.span,
                format!(
                    "`{}` has no method `{spelled}`",
                    show(receiver, &self.names)
                ),
            )
            .note("the caller chooses the fields that `*` stands for"));
        }
        // Close row tails only after inference has finished filling them.
        if let View::Variants(_, Some(tail)) = receiver.view() {
            match tail.view() {
                View::Var(_) if pass != Pass::Final => return Ok(None),
                View::Var(_) => {}
                _ => {
                    return Err(PassError::at(
                        pending.module,
                        pending.span,
                        format!(
                            "`{}` has no method `{spelled}`",
                            show(receiver, &self.names)
                        ),
                    )
                    .note("the caller chooses the tags that `*` stands for"));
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
            let arguments = if unary {
                Vec::new()
            } else if hashing {
                vec![return_ty]
            } else {
                vec![*component]
            };
            self.work.pending_methods.push(PendingMethod {
                site: None,
                module: pending.module,
                span: pending.span,
                name: pending.name,
                receiver: *component,
                arguments,
                result: return_ty,
                reach: Reach::Called,
                resolved: false,
                required_by: None,
                parent_requirement: pending.parent_requirement,
                numeral: None,
                origin: pending.origin,
                block: pending.block,
                defaulted: pending.defaulted,
                places: None,
            });
        }
        if let Some(site) = pending.site {
            self.work.checked.methods.insert(site, pending.name);
        }
        Ok(Some(true))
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
            return Some(error.complete("call the method", "()"));
        }
        let error = if written == at {
            error
        } else {
            let field = self.symbols.text(pending.name);
            error.also(
                written.module,
                written.span,
                format!("this reads `{field}`"),
            )
        };
        Some(self.unseal(error, data))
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
            return PassError::at(
                module,
                pending.span,
                "both operands of this operator must have the same type",
            )
            .note(format!("`{name}` takes two different types"))
            .help(format!("call `{name}` as a method"));
        }
        let actual = pending.arguments[at - 1];
        let error = self.mismatch(module, argument, &actual, &parameter, &reason);
        let Some(member) = places.member else {
            let receiver = TypedSpan {
                span: places.receiver,
                ty: pending.receiver,
            };
            return self.explain(error, module, Cause::Equal(receiver), Some(parameter));
        };
        let passed = PassedArguments {
            callee: Callee::method(member, target),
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
        let member = self.symbols.text(pending.name);
        let (noun, help, use_) = match kind {
            TypeMemberKind::Value => (
                "value",
                format!("write it without a receiver: `{owner}.{member}`"),
                format!("this reads `{member}` from {}", with_article(owner)),
            ),
            TypeMemberKind::Function => (
                "function",
                format!("call it on the type: `{owner}.{member}(…)`"),
                format!("this calls `{member}` on {}", with_article(owner)),
            ),
        };
        let message = format!("`{owner}.{member}` is a {noun}, not a method");
        let at = ModuleSite {
            module: pending.module,
            span: pending.span,
        };
        let error = PassError::at(at.module, at.span, message);
        let Some(Requirement { definition, .. }) = pending.required_by else {
            return if names_member(pending) {
                error.help(help)
            } else {
                error.note(format!("this operator calls `{member}`"))
            };
        };
        let definition = self.symbols.spelling(definition);
        let error = error.note(format!("`{definition}` needs `{member}` to be a method"));
        match pending.origin {
            Some(origin) if origin != at => error.also(origin.module, origin.span, use_),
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
        let (which, actual) = if at == 0 {
            ("the receiver".to_owned(), pending.receiver)
        } else {
            (format!("argument {at}"), pending.arguments[at - 1])
        };
        let error = self.mismatch(pending.module, pending.span, &actual, &parameter, reason);
        if let Mismatch::NotAmong { row, .. } = reason
            && names_member(pending)
        {
            return if matches!(row.view(), View::Record(_, Some(_))) {
                error.note("the caller chooses the fields that `*` stands for")
            } else {
                error
            };
        }
        let name = self.symbols.text(pending.name);
        let error = error.note(format!("this is {which} of `{name}`"));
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
        PassError::at(
            at.module,
            at.span,
            format!(
                "`{}` returns `{found}`, but this call needs `{expected}`",
                self.symbols.text(pending.name)
            ),
        )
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
        let message = format!(
            "`{name}` takes {}, but {} given",
            counted(parameter_count, "argument"),
            given(pending.arguments.len())
        );
        let written = pending
            .places
            .as_ref()
            .and_then(|places| Some((places, places.member?)));
        let Some((places, member)) = written else {
            let error = PassError::at(module, pending.span, message);
            if missing.is_empty() {
                return error.help(if extra.len() == 1 {
                    "remove the extra argument"
                } else {
                    "remove the extra arguments"
                });
            }
            let supplied = SuppliedArguments {
                name: Some(name),
                argument_count: pending.arguments.len(),
            };
            return missing_arguments(error, module, None, supplied, missing);
        };
        let error = PassError::at(module, member, message);
        if missing.is_empty() {
            let extra: Vec<_> = places.arguments[parameter_count..]
                .iter()
                .copied()
                .zip(extra.iter().cloned())
                .collect();
            return extra_arguments(error, module, &extra);
        }
        let parenthesized = crate::ast::Span {
            start: member.end,
            end: pending.span.end,
        };
        let supplied = SuppliedArguments {
            name: Some(name),
            argument_count: pending.arguments.len(),
        };
        missing_arguments(error, module, Some(parenthesized), supplied, missing)
    }

    pub(in crate::check) fn apply_method(
        &mut self,
        pending: &PendingMethod,
        implementation: &MethodImpl,
    ) -> Result<(), PassError> {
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

fn add_bound(bound: &str) -> String {
    format!("add a bound to the signature's `where`: `{bound}`")
}

fn member_noun(pending: &PendingMethod) -> &'static str {
    match pending.reach {
        Reach::Bare => "field",
        Reach::Type if names_member(pending) => "member",
        Reach::Called | Reach::Type => "method",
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
