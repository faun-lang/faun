use super::{
    Advised, BoundMember, BoundSite, CallMismatch, Checker, ConstructorRecord, Defaulted, HashMap,
    HashSet, MethodImpl, ModuleSite, NumeralOperation, Pass, PassError, PendingMethod, Reach,
    Requirement, Scheme, SuppliedArguments, Symbol, Ty, View, apply_signature, argument_at,
    counted, extra_arguments, failure, free_variables, given, missing_arguments, n, replaced, show,
};
use crate::check::miscounted_callback;

impl Checker<'_> {
    /// Resolve pending methods. On the final pass one still ambiguous is an
    /// error, except on a receiver in `generic`, which becomes a bound.
    pub(in crate::check) fn settle_methods(
        &mut self,
        start: usize,
        pass: Pass,
        generic: &HashSet<u32>,
    ) -> Result<(), PassError> {
        let final_pass = pass == Pass::Final;
        let mut generic = generic.clone();
        let mut unresolved: Vec<_> = (start..self.pending_methods.len())
            .filter(|index| !self.pending_methods[*index].resolved)
            .collect();
        loop {
            if pass != Pass::Waiting && self.may_spread(&unresolved, &generic) {
                self.spread_generic(start, &mut generic);
            }
            let mut progress = false;
            let mut next = Vec::new();
            let pushed = self.pending_methods.len();
            for index in unresolved {
                let pending = self.pending_methods[index].clone();
                let fields = self.field_candidates(&pending);
                if let [field] = fields.as_slice() {
                    self.apply_field(&pending, field)?;
                    self.pending_methods[index].resolved = true;
                    progress = true;
                    continue;
                }
                if fields.len() > 1 {
                    next.push(index);
                    continue;
                }
                match self.structural(&pending, pass)? {
                    Some(true) => {
                        self.pending_methods[index].resolved = true;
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
                // A bare word with nothing handed it, on a receiver nothing
                // has said anything of yet, is a field of whatever it turns
                // out to be, as Ori reads `.name` without parentheses: it
                // waits for the receiver, and is no guess at a method.
                let may_be_field = pending.reach == Reach::Bare
                    && pending.arguments.is_empty()
                    && matches!(self.infer.resolve(pending.receiver).view(), View::Var(_));
                // A receiver not yet known is taken for a type in scope
                // whose method fits only once its definition is done, as
                // what follows may make it a type not in scope with such a
                // method of its own, as `host.stdout` is; and a generic one
                // never is, owing the method as a bound.
                let unknown = matches!(self.infer.resolve(pending.receiver).view(), View::Var(_));
                let generic_receiver = matches!(
                    self.infer.resolve(pending.receiver).view(),
                    View::Var(variable) if generic.contains(&variable)
                );
                let waits = unknown && (pass == Pass::Waiting || generic_receiver);
                // The one method the receiver has is applied whether or not
                // it fits, which says why where it does not; on a receiver
                // not yet known, only once nothing else will say it, as the
                // call that answers it may have no such method itself.
                let candidates: Vec<_> = if may_be_field || waits {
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
                    // A field of a receiver nothing else says anything of is
                    // a field of whatever record it turns out to be, unless
                    // the receiver is generic: then it is a bound, met by
                    // any record or declared type having the field.
                    [] if pending.reach == Reach::Bare
                        && pending.arguments.is_empty()
                        && matches!(self.infer.resolve(pending.receiver).view(), View::Var(_)) =>
                    {
                        if final_pass && !generic_receiver {
                            let projection = Self::projection(pending.name);
                            self.apply_field(&pending, &projection)?;
                            self.pending_methods[index].resolved = true;
                            progress = true;
                        } else {
                            next.push(index);
                        }
                    }
                    // A receiver not yet known may be one that has it, or a
                    // generic one owing it as a bound.
                    [] if match self.infer.resolve(pending.receiver).view() {
                        View::Var(variable) => !final_pass || generic.contains(&variable),
                        _ => false,
                    } =>
                    {
                        next.push(index);
                    }
                    // Said on the final pass, when what the call answers is
                    // known too, so the bound the refusal suggests is whole.
                    [] if !final_pass => next.push(index),
                    // A declared type's field that does not fit is still
                    // the field read, so what it answers is told against
                    // what is wanted rather than the field said missing.
                    [] if let Some(field) = self.declared_field(&pending) => {
                        self.apply_field(&pending, &field)?;
                        self.pending_methods[index].resolved = true;
                        progress = true;
                    }
                    // A failed expectation's side whose type has no
                    // `to_str` is left unshown, its type named instead.
                    [] if let Some(root) = pending.shown => {
                        self.unshow(root, &pending);
                        self.pending_methods[index].resolved = true;
                        progress = true;
                    }
                    [] => {
                        let name = self.symbols.text(pending.name);
                        let receiver = self.infer.resolve(pending.receiver);
                        let error = match receiver.view() {
                            View::Var(_) => {
                                let message = format!("no field or method `{name}` is in scope");
                                failure(pending.module, pending.span, message)
                            }
                            // A signature's variable has only what its bounds give.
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
                        self.resolving_requirement = Some(index);
                        let applied = self.apply_method(&pending, candidate);
                        self.resolving_requirement = None;
                        applied?;
                        self.pending_methods[index].resolved = true;
                        progress = true;
                    }
                    _ => next.push(index),
                }
            }
            // What resolving these owes, and the calls a structural member
            // makes of its components, are asked in the next round.
            next.extend(pushed..self.pending_methods.len());
            if next.is_empty() {
                return Ok(());
            }
            if !progress {
                let waiting = next.iter().find(|index| {
                    !matches!(self.infer.resolve(self.pending_methods[**index].receiver).view(),
                        View::Var(variable) if generic.contains(&variable))
                });
                if final_pass && let Some(&index) = waiting {
                    let pending = self.pending_methods[index].clone();
                    if self.is_only_consumed(pending.receiver, &next) {
                        let empty = Ty::variants(Vec::new(), None);
                        self.unify_at(pending.module, pending.span, &pending.receiver, &empty)?;
                        unresolved = next;
                        continue;
                    }
                    let Some(root) = pending.shown else {
                        return Err(self.undecided(&pending));
                    };
                    self.unshow(root, &pending);
                    self.pending_methods[index].resolved = true;
                    next.retain(|&waiting| waiting != index);
                    unresolved = next;
                    continue;
                }
                return Ok(());
            }
            unresolved = next;
        }
    }

    /// The refusal of a numeral `pending` owes its type's `from_nat` for,
    /// where the type has one and still takes no numeral: only the
    /// prelude's integers do, whatever a type defines. Told where the type
    /// is handed, with the numeral it would have been.
    pub(in crate::check) fn no_numeral(&self, pending: &PendingMethod) -> Option<PassError> {
        if pending.numeral != Some(NumeralOperation::Natural) {
            return None;
        }
        let receiver = self.infer.resolve(pending.receiver);
        let takes = match receiver.view() {
            View::Named(name, []) => {
                name == self.prelude.nat
                    || name == self.prelude.int
                    || self.prelude.words.iter().any(|word| word.ty == name)
            }
            View::Var(_) | View::Rigid(_) => true,
            _ => false,
        };
        if takes {
            return None;
        }
        let shown = show(receiver, self.symbols);
        let error = failure(
            pending.module,
            pending.span,
            format!("a numeral cannot be a `{shown}`"),
        )
        .note("a numeral is a `Nat`, `Int`, `U8`, `U16`, `U32`, or `U64`");
        Some(match pending.origin {
            Some(ModuleSite { module, span })
                if (module, span) != (pending.module, pending.span) =>
            {
                error.also(module, span, format!("this numeral would be a `{shown}`"))
            }
            _ => error,
        })
    }

    /// The refusal of `receiver`, a type known, lacking the member
    /// `pending` asks for. Where a numeral's default chose the type, it is
    /// told where the member is asked for, beside the numeral, rather than
    /// at the use that took the default, far from both.
    pub(in crate::check) fn lacking(&self, pending: &PendingMethod, receiver: &Ty) -> PassError {
        let name = self.symbols.text(pending.name);
        let shown = show(receiver, self.symbols);
        let message = format!("`{shown}` has no field or method `{name}`");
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
                let default = show(default, self.symbols);
                failure(at_module, at_span, message).also(
                    *module,
                    *span,
                    format!("nothing decides this numeral's type, so it is a `{default}`"),
                )
            }
            None => failure(pending.module, pending.span, message),
        };
        if let Some(help) = pending.site.and_then(|site| self.prefix_helps.get(&site)) {
            return error.help(*help);
        }
        if let Some(help) = self.derivable(pending.name, receiver) {
            return error.help(help);
        }
        let int = self.prelude.int;
        let int_has = self
            .methods
            .get(&pending.name)
            .is_some_and(|implementations| implementations.iter().any(|it| it.owner == int));
        if *receiver == Ty::named(self.prelude.nat, Vec::new()) && int_has {
            let help = if pending.defaulted.is_some() {
                "`Nat` has no negative numbers: use `Int` here, for example with a signature, or by writing `Int.of_nat(…)`"
            } else {
                "`Nat` has no negative numbers: use `Int` here, for example by writing `Int.of_nat(…)`"
            };
            return error.help(help);
        }
        error
    }

    /// Leave the failed expectation's side `root` shows unshown, as
    /// `pending`, which it is or owes, cannot be met: the receiver's type
    /// is named in its place.
    pub(in crate::check) fn unshow(&mut self, root: usize, pending: &PendingMethod) {
        let site = self.pending_methods[root]
            .site
            .expect("a shown side is a written call");
        let receiver = show(self.infer.resolve(pending.receiver), self.symbols);
        self.checked.unshown.entry(site).or_insert(receiver);
    }

    /// How a declared type asks for `member`, where it is one the compiler
    /// derives from what the type holds: its signature, written with no
    /// body in the type's block, a `where` bound asking the same of each
    /// variable the type takes.
    pub(in crate::check) fn derivable(&self, member: Symbol, receiver: &Ty) -> Option<String> {
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let data = self.data.get(&owner).or_else(|| self.earlier.get(&owner))?;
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
        // A record has no order, so `cmp` is not derived from one: the
        // type writes its own.
        if is(self.prelude.cmp) && self.find_constructor_record(data).is_some() {
            return Some(format!(
                "`{name}` holds a record, which has no order: {}",
                self.write_cmp(data)
            ));
        }
        let (shape, bound): (String, fn(&str) -> String) = if is(self.prelude.equals) {
            (format!("({ty}, {ty}) -> Bool"), |a| {
                format!("Equatable({a})")
            })
        } else if is(self.prelude.cmp) {
            (format!("({ty}, {ty}) -> Order"), |a| {
                format!("Ordered({a})")
            })
        } else if is(self.prelude.to_str) {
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
            format!(" where {}", bounds.join(", "))
        };
        let member = self.symbols.text(member);
        Some(format!(
            "declare `{member} : {shape}{bounds}` with no body in `{name}`'s block to derive it"
        ))
    }

    /// A record asked for its `cmp`, which no record has, since nothing in
    /// `{name, age}` says which field comes first. Asked by a `cmp` a
    /// type derives, it is that type that cannot have one derived, and
    /// writes its own; asked elsewhere, the order is by a key.
    pub(in crate::check) fn unordered(
        &self,
        pending: &PendingMethod,
        receiver: &Ty,
    ) -> Option<PassError> {
        let View::Record(fields, _) = receiver.view() else {
            return None;
        };
        if self.prelude.cmp != Some(pending.name) {
            return None;
        }
        let record = show(receiver, self.symbols);
        // A derived member's clauses are written at its signature, where
        // nothing else is.
        let at = ModuleSite {
            module: pending.module,
            span: pending.span,
        };
        let deriving = self
            .methods
            .values()
            .flatten()
            .find(|method| self.defined.get(&method.target) == Some(&at))
            .and_then(|method| self.data.get(&method.owner));
        if let Some(data) = deriving {
            let message = format!(
                "`{}`'s `cmp` cannot be derived: it holds `{record}`, and a record has no order",
                self.symbols.spelling(data.name)
            );
            let help = self.write_cmp(data);
            return Some(failure(pending.module, pending.span, message).help(help));
        }
        let message = format!("`{record}` has no field or method `cmp`");
        let help = self.key(fields).map_or_else(
            || "a record has no order: wrap it in a type whose block writes `cmp`".to_owned(),
            |key| format!(
                "a record has no order: order by a key, as `sort_on(|r| {key})` does, or wrap it in a type whose block writes `cmp`"
            ),
        );
        Some(failure(pending.module, pending.span, message).help(help))
    }

    /// The names of a record's `fields`, in their order.
    pub(in crate::check) fn named(&self, fields: &[(Symbol, Ty)]) -> Vec<Symbol> {
        let mut names: Vec<_> = fields.iter().map(|(name, _)| *name).collect();
        names.sort_by(|a, b| self.symbols.order(*a, *b));
        names
    }

    /// A key that orders records of `fields`: the first field, or a tuple
    /// of the first two, in the order of their names; none for `{}`.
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

    /// A record `data` holds as one of a constructor's fields.
    fn find_constructor_record(&self, data: &n::Data) -> Option<ConstructorRecord> {
        let wrapper = data
            .wrapper
            .iter()
            .map(|wrapper| (wrapper.constructor, true));
        let constructors = data
            .constructors
            .iter()
            .map(|constructor| (constructor.name, false));
        wrapper
            .chain(constructors)
            .find_map(|(constructor, wraps)| {
                let scheme = self.constructors.get(&constructor)?;
                let View::Function(fields, _) = scheme.ty.view() else {
                    return None;
                };
                fields.iter().find_map(|field| match field.view() {
                    View::Record(fields, None) => Some(ConstructorRecord {
                        constructor,
                        wraps,
                        first: self.named(fields).first().copied(),
                    }),
                    _ => None,
                })
            })
    }

    /// How a type holding a record has a `cmp`: it writes one, ordering
    /// by the fields its domain orders by, as a wrapper's example shows.
    pub(in crate::check) fn write_cmp(&self, data: &n::Data) -> String {
        let name = self.symbols.spelling(data.name);
        let example = self.find_constructor_record(data).and_then(|record| {
            let field = self.symbols.spelling(record.first?);
            let constructor = self.symbols.spelling(record.constructor);
            record.wraps.then(|| {
                format!(
                    ", as `cmp({constructor}(a), {constructor}(b)) -> a.{field}.cmp(b.{field})`"
                )
            })
        });
        format!(
            "write `cmp`'s clauses in `{name}`'s block{}",
            example.unwrap_or_default()
        )
    }

    /// Whether every member still waiting on `receiver`, a type nothing
    /// decides, only reads a value of it: `equals` or `to_str`. Such a type
    /// defaults to `[]`, which has both. Nothing builds its values, so no
    /// call of them runs and the choice cannot change what the program does.
    pub(in crate::check) fn is_only_consumed(&self, receiver: Ty, waiting: &[usize]) -> bool {
        let receiver = self.infer.resolve(receiver);
        if !matches!(receiver.view(), View::Var(_)) {
            return false;
        }
        let consumers = [self.prelude.equals, self.prelude.to_str];
        waiting
            .iter()
            .map(|&index| &self.pending_methods[index])
            .filter(|pending| self.infer.resolve(pending.receiver) == receiver)
            .all(|pending| pending.numeral.is_none() && consumers.contains(&Some(pending.name)))
    }

    /// A member asked of a value whose type nothing decides, where more
    /// than one type has it. Where another member's bound asks it, the
    /// value whose member was called is quoted, with the part left open.
    pub(in crate::check) fn undecided(&self, pending: &PendingMethod) -> PassError {
        let member = self.symbols.text(pending.name);
        let message = format!("`{member}` is asked where nothing decides a type it needs");
        let mut origin = pending;
        while let Some(index) = origin.parent_requirement {
            origin = &self.pending_methods[index];
        }
        let note = if std::ptr::eq(origin, pending) {
            format!("more than one type has `{member}`, and nothing here says which this value is")
        } else {
            let receiver = show(self.infer.resolve(origin.receiver), self.symbols);
            let owner = self.symbols.text(origin.name);
            format!(
                "`{receiver}`'s `{owner}` asks the `{member}` of its `_`, and nothing here says what that is"
            )
        };
        failure(pending.module, pending.span, message)
            .note(note)
            .help("let a signature decide it")
    }

    /// Why a signed body's own variable has no `pending`: its signature
    /// gives it none. Where a definition used here asks it, that says so,
    /// and the alias it asks through is what to write.
    pub(in crate::check) fn unbounded(&self, pending: &PendingMethod) -> PassError {
        let member = self.symbols.text(pending.name);
        let receiver = self.infer.resolve(pending.receiver);
        let variable = self
            .current_names
            .iter()
            .find(|(_, ty)| self.infer.resolve(*ty) == receiver)
            .map(|(name, _)| self.symbols.text(*name));
        let message = variable.map_or_else(
            || format!("a type variable has no field or method `{member}`"),
            |variable| format!("the type variable `{variable}` has no field or method `{member}`"),
        );
        // A numeral asks its member of the type without writing it, so the
        // refusal says the numeral is why, and the bound whole.
        if let (Some(operation), None) = (pending.numeral, pending.required_by) {
            let named = variable.unwrap_or("a");
            let (what, needs, bound) = match operation {
                NumeralOperation::Natural => (
                    "a numeral",
                    "this numeral needs",
                    format!("{named}.from_nat : Nat -> Result({named}, e)"),
                ),
                NumeralOperation::Decimal => (
                    "a decimal",
                    "this decimal needs",
                    format!("{named}.of_decimal : (Nat, Nat) -> {named}"),
                ),
                NumeralOperation::Negation => (
                    "a negative numeral",
                    "negating this numeral needs",
                    format!("{named}.neg : {named} -> {named}"),
                ),
            };
            let message = variable.map_or_else(
                || format!("this type variable cannot take {what}"),
                |variable| format!("the type variable `{variable}` cannot take {what}"),
            );
            return failure(pending.module, pending.span, message)
                .label(format!("{needs} `{named}.{member}`"))
                .help(format!("add `{bound}` to the signature's `where`"));
        }
        let error = failure(pending.module, pending.span, message);
        let written = variable.and_then(|variable| self.written_bound(pending, variable));
        let help = written.map_or_else(
            || format!("give it `{member}` with a `where` bound in the signature"),
            |bound| format!("write `{bound}` in the signature's `where`"),
        );
        let Some(Requirement {
            definition,
            through,
        }) = pending.required_by
        else {
            return error.help(help);
        };
        let definition = self.symbols.spelling(definition);
        let error = error.note(format!("`{definition}`, used here, asks for `{member}`"));
        match (through, variable) {
            (Some(alias), Some(variable)) => error.help(format!(
                "write `{}({variable})` in the signature's `where`, as `{definition}` does",
                self.symbols.spelling(alias)
            )),
            _ => error.help(help),
        }
    }

    /// The bound that would give `variable` what `pending` calls on it, as
    /// a signature writes it, where every type in it is known.
    pub(in crate::check) fn written_bound(
        &self,
        pending: &PendingMethod,
        variable: &str,
    ) -> Option<String> {
        if pending.reach != Reach::Called {
            return None;
        }
        let names: HashMap<u32, Symbol> = self
            .current_names
            .iter()
            .filter_map(|(name, ty)| match self.infer.resolve(ty).view() {
                View::Rigid(variable) => Some((variable, *name)),
                _ => None,
            })
            .collect();
        let parameters: Vec<Ty> = std::iter::once(&pending.receiver)
            .chain(&pending.arguments)
            .map(|ty| self.infer.resolve(ty))
            .collect();
        let ty = Ty::function(parameters, self.infer.resolve(pending.result));
        let known = replaced(ty, &|leaf| match leaf.view() {
            View::Rigid(variable) => names
                .get(&variable)
                .map(|name| Ty::named(*name, Vec::new())),
            _ => None,
        });
        let shown = show(known, self.symbols);
        let member = self.symbols.text(pending.name);
        (!shown.contains(['_', '\''])).then(|| format!("{variable}.{member} : {shown}"))
    }

    pub(in crate::check) fn field_candidates(&mut self, pending: &PendingMethod) -> Vec<Scheme> {
        if pending.reach != Reach::Bare || !pending.arguments.is_empty() {
            return Vec::new();
        }
        let receiver = self.infer.resolve(pending.receiver);
        // A closed record without the field has none, and is refused as
        // having no such member.
        if let View::Record(fields, tail) = receiver.view() {
            let has = tail.is_some() || fields.iter().any(|(name, _)| *name == pending.name);
            return if has {
                vec![Self::projection(pending.name)]
            } else {
                Vec::new()
            };
        }
        let Some(fields) = self.fields.get(&pending.name) else {
            return Vec::new();
        };
        // A receiver not yet known waits to be known, and is at the last
        // a record having the field: which declared types have a field of
        // that name says nothing of it, and one declared anywhere would
        // otherwise change what an unrelated projection means.
        let View::Named(owner, _) = receiver.view() else {
            return Vec::new();
        };
        fields
            .iter()
            .filter(|field| field.owner == owner)
            .filter(|field| {
                self.infer.probe(|trial| {
                    apply_signature(trial, pending, &field.scheme, self.symbols).is_ok()
                })
            })
            .map(|field| field.scheme.clone())
            .collect()
    }

    /// The field `pending` reads off a declared type having one of that
    /// name, whether or not it fits.
    pub(in crate::check) fn declared_field(&self, pending: &PendingMethod) -> Option<Scheme> {
        if pending.reach != Reach::Bare || !pending.arguments.is_empty() {
            return None;
        }
        let View::Named(owner, _) = self.infer.resolve(pending.receiver).view() else {
            return None;
        };
        let fields = self.fields.get(&pending.name)?;
        let field = fields.iter().find(|field| field.owner == owner)?;
        Some(field.scheme.clone())
    }

    /// Whether spreading `generic` could say anything of these: only a
    /// receiver not yet known, and not yet held generic, asks it. Each
    /// spread walks every pending method, and a pass may go round once
    /// for each it resolves.
    pub(in crate::check) fn may_spread(
        &self,
        unresolved: &[usize],
        generic: &HashSet<u32>,
    ) -> bool {
        !generic.is_empty()
            && unresolved.iter().any(|&index| {
                matches!(
                    self.infer.resolve(self.pending_methods[index].receiver).view(),
                    View::Var(variable) if !generic.contains(&variable)
                )
            })
    }

    /// Add to `generic` what a member of a receiver holding a generic
    /// variable reads and answers: a field read off a generic record, or
    /// what a generic value's member takes and answers, is as generic as
    /// the value, and a bound on it will say so. Until nothing more joins.
    pub(in crate::check) fn spread_generic(&self, start: usize, generic: &mut HashSet<u32>) {
        loop {
            let before = generic.len();
            // A generic variable since bound to a record holds what the
            // record does.
            let bound: Vec<u32> = generic
                .iter()
                .flat_map(|&variable| free_variables(self.infer.resolve(Ty::var(variable))))
                .collect();
            generic.extend(bound);
            for pending in &self.pending_methods[start..] {
                let receiver = free_variables(self.infer.resolve(pending.receiver));
                if receiver.iter().any(|variable| generic.contains(variable)) {
                    generic.extend(receiver);
                    for ty in pending.arguments.iter().chain([&pending.result]) {
                        generic.extend(free_variables(self.infer.resolve(ty)));
                    }
                }
            }
            if generic.len() == before {
                return;
            }
        }
    }

    /// Reading field `name` of a record: `{name: t, *} -> t`, which reads it
    /// from a record that has it and asks it of one that is open. Its two
    /// variables are the scheme's own, never linked, since a scheme is
    /// instantiated before it is used.
    pub(in crate::check) fn projection(name: Symbol) -> Scheme {
        let (field, rest) = (u32::MAX, u32::MAX - 1);
        Scheme {
            variables: vec![field, rest],
            ty: Ty::function(
                vec![Ty::record(
                    vec![(name, Ty::var(field))],
                    Some(Ty::var(rest)),
                )],
                Ty::var(field),
            ),
        }
    }

    /// `equals` and `to_str` on a closed record, a tuple or a tag row, `cmp`
    /// on a tuple, and `hash_into` on a record or a tuple, which such values have with no
    /// declaration: each asks the same of every component, position by
    /// position for a tuple and field by field of each tag for a row. A
    /// record and a row have no `cmp`, having no order of their fields or
    /// tags, and an open record has neither, its other fields being a
    /// caller's, as a row a caller may add tags to has neither `equals` nor
    /// `to_str`. Answers whether `pending` was one, or nothing while a record
    /// or row may yet be closed.
    pub(in crate::check) fn structural(
        &mut self,
        pending: &PendingMethod,
        pass: Pass,
    ) -> Result<Option<bool>, PassError> {
        let receiver = self.infer.resolve(pending.receiver);
        let components = match receiver.view() {
            View::Tuple(members) => members.to_vec(),
            View::Record(fields, _) => fields.iter().map(|(_, ty)| *ty).collect(),
            View::Variants(tags, _) => tags
                .iter()
                .flat_map(|(_, fields)| fields.iter().copied())
                .collect(),
            _ => return Ok(Some(false)),
        };
        // Which of the members a structural type has is asked, by the
        // symbols the prelude resolved; the spelling is only for messages.
        let is = |member: Option<Symbol>| member == Some(pending.name);
        let spelled = self.symbols.text(pending.name);
        // `hash_into` feeds each component to a hasher and answers it fed:
        // what it answers is whatever hasher it was handed.
        let hashing = is(self.prelude.hash_into)
            && matches!(receiver.view(), View::Tuple(_) | View::Record(..))
            && pending.arguments.len() == 1;
        let return_ty = if is(self.prelude.equals) {
            Ty::named(self.prelude.bool_, Vec::new())
        } else if is(self.prelude.cmp) && matches!(receiver.view(), View::Tuple(_)) {
            Ty::named(self.prelude.order, Vec::new())
        } else if is(self.prelude.to_str) {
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
            return Err(failure(
                pending.module,
                pending.span,
                format!(
                    "a record with `*` has no `{spelled}`: the `*` stands for fields the caller chooses"
                ),
            ));
        }
        // A row's rest nothing else fills closes to nothing, but may be
        // filled yet until checking is done.
        if let View::Variants(_, Some(tail)) = receiver.view() {
            match tail.view() {
                View::Var(_) if pass != Pass::Final => return Ok(None),
                View::Var(_) => {}
                _ => {
                    return Err(failure(
                        pending.module,
                        pending.span,
                        format!(
                            "`{}` has no `{spelled}`: its `*` stands for tags the caller chooses",
                            show(receiver, self.symbols)
                        ),
                    ));
                }
            }
        }
        // `to_str` takes the value alone, `hash_into` a hasher, and the
        // others a second like it.
        let unary = is(self.prelude.to_str);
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
            self.pending_methods.push(PendingMethod {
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
                parent_requirement: None,
                numeral: None,
                origin: pending.origin,
                defaulted: pending.defaulted,
                places: None,
                shown: pending.shown,
            });
        }
        if let Some(site) = pending.site {
            self.checked.methods.insert(site, pending.name);
        }
        Ok(Some(true))
    }

    /// The visible methods named at `pending` that its receiver could have.
    pub(in crate::check) fn owned_methods(&self, pending: &PendingMethod) -> Vec<MethodImpl> {
        let implementations = self
            .methods
            .get(&pending.name)
            .map_or(&[][..], Vec::as_slice);
        let receiver = self.infer.resolve(pending.receiver);
        // A rigid receiver is a signed body's own variable: what it has is
        // what its bounds say. One not yet known may be such a variable too,
        // so a bound is as much a candidate for it as a declared method.
        let bounded = self
            .current
            .iter()
            .filter(|bound| {
                bound.member == pending.name
                    && bound.associated == (pending.reach == Reach::Type)
                    && match receiver.view() {
                        View::Rigid(_) => self.infer.resolve(bound.owner) == receiver,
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
                bound: true,
            });
        if let View::Rigid(_) = receiver.view() {
            return bounded.collect();
        }
        // A value's own type's methods are its, wherever the value went and
        // whether or not its type was imported; one not yet known may have
        // only those in scope, which are what inference chooses among.
        let visible = &self.visible_methods[&pending.module];
        implementations
            .iter()
            .filter(|implementation| match receiver.view() {
                View::Named(owner, _) => implementation.owner == owner,
                View::Var(_) => visible.contains(&implementation.target),
                _ => false,
            })
            .cloned()
            .chain(bounded)
            .collect()
    }

    /// Whether `implementation` takes the arguments given at `pending`.
    pub(in crate::check) fn fits(
        &mut self,
        pending: &PendingMethod,
        implementation: &MethodImpl,
    ) -> bool {
        let symbols = self.symbols;
        self.infer
            .probe(|trial| apply_signature(trial, pending, &implementation.scheme, symbols).is_ok())
    }

    pub(in crate::check) fn apply_field(
        &mut self,
        pending: &PendingMethod,
        scheme: &Scheme,
    ) -> Result<(), PassError> {
        apply_signature(&mut self.infer, pending, scheme, self.symbols)
            .map_err(|misfit| self.misfit(pending, misfit, None))?;
        // A bound a use owes, met by a field, names nothing where it stands.
        if let Some(site) = pending.site {
            self.checked.projections.insert(site, pending.name);
        }
        Ok(())
    }

    /// Why `pending` does not fit the member it reaches, `target` where that
    /// is a definition. An argument that does not fit is pointed at where it
    /// is written, as Rust does, with the method whose arguments are
    /// incorrect, or for an operator, the operand whose type it wanted.
    pub(in crate::check) fn misfit(
        &self,
        pending: &PendingMethod,
        misfit: CallMismatch,
        target: Option<Symbol>,
    ) -> PassError {
        let module = pending.module;
        let (at, expected_type, given) = match misfit {
            CallMismatch::Message(message) => return failure(module, pending.span, message),
            CallMismatch::Argument {
                at,
                expected_type,
                given,
                callback,
            } => match callback.zip(argument_at(pending, at)) {
                Some((counts, argument)) => {
                    return miscounted_callback(module, argument, counts);
                }
                None => (at, expected_type, given),
            },
            CallMismatch::Count {
                parameter_count,
                missing,
                extra,
            } => return self.miscounted_method(pending, parameter_count, &missing, &extra),
        };
        let written = pending.places.as_ref().and_then(|places| {
            let argument = *places.arguments.get(at.checked_sub(1)?)?;
            Some((places, argument))
        });
        let Some((places, argument)) = written else {
            let which = if at == 0 {
                "the receiver".to_owned()
            } else {
                format!("argument {at}")
            };
            let name = self.symbols.text(pending.name);
            return failure(
                module,
                pending.span,
                format!("{which} of `{name}` should be `{expected_type}`, but is `{given}`"),
            );
        };
        let error = failure(module, argument, "mismatched types")
            .expected_found(expected_type.clone(), given);
        let Some(member) = places.member else {
            let receiver = show(self.infer.resolve(pending.receiver), self.symbols);
            return if receiver == expected_type {
                error.also(
                    module,
                    places.receiver,
                    format!("expected because this is `{expected_type}`"),
                )
            } else {
                error
            };
        };
        let error = error.also(module, member, "arguments to this method are incorrect");
        match target.and_then(|target| self.defined.get(&target)) {
            Some(&ModuleSite { module, span }) => error.also(module, span, "method defined here"),
            None => error,
        }
    }

    /// A method call handed more or fewer arguments than its method takes,
    /// `taken`: pointed at as rustc does, at the method's name, with the
    /// argument list that misses some or each argument too many.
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
            let error = failure(module, pending.span, message);
            if missing.is_empty() {
                return error.help(if extra.len() == 1 {
                    "remove the extra argument"
                } else {
                    "remove the extra arguments"
                });
            }
            let supplied = SuppliedArguments {
                name,
                argument_count: pending.arguments.len(),
            };
            return missing_arguments(error, module, None, supplied, missing);
        };
        let error = failure(module, member, message);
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
            name,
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
            &mut self.infer,
            pending,
            &implementation.scheme,
            self.symbols,
        )
        .map_err(|misfit| self.misfit(pending, misfit, Some(implementation.target)))?;
        // An obligation names nothing where it stands; a call through a
        // bound names its implementation only once it is specialized; a call
        // of an implementation owes that implementation's own bounds.
        if implementation.bound {
            if let Some(site) = pending.site {
                self.bound_sites.push(BoundSite {
                    site,
                    binding: BoundMember {
                        owner: pending.receiver,
                        member: pending.name,
                    },
                });
            }
        } else {
            if let Some(site) = pending.site {
                self.checked.methods.insert(site, implementation.target);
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
