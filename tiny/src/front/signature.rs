//! Match a declaration to one specialization and check its callbacks.
use super::{Arg, Def, DefId, Front, LAST, NAT, NUM, Ty, Type, Val, Value};
use crate::check::{END_RECORD, FAILED, NOTHING, RECORD, RESULT, members};
use crate::index::{Bound, Index, Signature};

/// What each type variable of a signature stands for, if known.
pub(super) type Bindings = Vec<Option<Ty>>;

const fn variable(ty: Type) -> Option<u16> {
    match ty {
        Type::Variable(name, _) => Some(name),
        _ => None,
    }
}

fn bind(bindings: &mut Bindings, i: usize, t: Ty) {
    bindings.resize(bindings.len().max(i + 1), None);
    bindings[i] = Some(t);
}

/// The type variable that decides the errors of a value of a type.
fn error_variable(sig: &Signature<'_>, t: Type) -> Option<u16> {
    match t {
        Type::Variable(name, false) => Some(name),
        Type::Applied(at, 2) => match sig.applied(at, 2) {
            (RESULT, &[_, Type::Variable(name, false)]) => Some(name),
            _ => None,
        },
        _ => None,
    }
}

/// Whether values of two types have the same errors.
fn same_errors(sig: &Signature<'_>, a: Type, b: Type) -> bool {
    let whole = |t| matches!(t, Type::Variable(..));
    whole(a) == whole(b) && error_variable(sig, a) == error_variable(sig, b)
}

impl<'a> Front<'a, '_> {
    /// Match the types of arguments with a signature that names a generic type.
    pub(super) fn declared_arguments(
        &mut self,
        def: DefId,
        args: &mut [Arg],
        callback: bool,
    ) -> Option<()> {
        let (file, d) = self.definition(def);
        if d.signature != 0 {
            let sig = file.signature(d)?;
            let mut bindings = std::mem::take(&mut self.types.substitutions);
            for (i, &ty) in sig.args.iter().enumerate() {
                let Arg::Data(t) = *args.get(i)? else {
                    continue;
                };
                if self.always_fails(t) {
                    continue;
                }
                if let Some(name) = variable(ty) {
                    self.grown(&sig, args, (name, t), &mut bindings)?;
                    let bound = bindings.get(usize::from(name)).is_some_and(Option::is_some);
                    if self.types.empty(t) && !bound {
                        self.callback_results(&sig, args, &mut bindings)?;
                    }
                }
                let u = self.resolve(&sig, ty, Some(t), &mut bindings)?;
                self.types.unify(t, u)?;
                args[i] = Arg::Data(u);
            }
            bindings.clear();
            self.types.substitutions = bindings;
            // In a call like m.update_or(k, 0, .add(1)), the callback and 0
            // share a type that the caller can still decide from the result.
            if callback
                && matches!(sig.result, Type::Applied(..))
                && self.resolution != super::Resolution::Initializer
            {
                return Some(());
            }
        }
        for arg in args {
            if let Arg::Data(t) = arg {
                *t = self.types.fix(*t)?;
            }
        }
        Some(())
    }

    /// Find the type of a list that starts empty, as in `update_or(k, [], .append(v))`.
    /// A callback that takes it returns a list that has an item.
    fn grown(
        &mut self,
        sig: &Signature<'_>,
        args: &[Arg],
        (name, start): (u16, Ty),
        bindings: &mut Bindings,
    ) -> Option<()> {
        let start = self.types.root(start);
        let number = start == NUM || self.types.undecided(start) || self.types.unsettled(start);
        let i = usize::from(name);
        let bound = bindings.get(i).and_then(|&t| Some(self.types.root(t?)));
        if !number && !self.types.empty(start) || bound.is_some_and(|t| t <= LAST) {
            return Some(());
        }
        let start = self.types.open(start);
        for (&arg, &ty) in args.iter().zip(sig.args) {
            let (Arg::Callback(def), Type::Callback(first, n)) = (arg, ty) else {
                continue;
            };
            let (params, result) = sig.callback(first, n);
            if result != Type::Variable(name, false) || !params.contains(&result) {
                continue;
            }
            let mut empty = bindings.clone();
            bind(&mut empty, i, start);
            let params = params.iter();
            let args = params.map(|&t| self.resolve(sig, t, None, &mut empty).map(Arg::Data));
            let Some(args) = args.collect::<Option<Vec<_>>>() else {
                continue;
            };
            self.boxes.insert(def);
            let (id, t) = self.keyed(def, &args)?;
            if self.instances[id].state & super::STARTED == 0 {
                self.force(id)?;
            }
            if number {
                self.types.unify(start, t)?;
                if let Some(bound) = bound {
                    return self.types.unify(bound, start);
                }
                bind(bindings, i, start);
                return Some(());
            }
            let t = self.types.fix(t)?;
            return self.types.unify(bound?, t);
        }
        Some(())
    }

    /// Bind the type variables in what a callback returns, if the others decide
    /// what it takes. An empty list can have their type.
    fn callback_results(
        &mut self,
        sig: &Signature<'_>,
        args: &[Arg],
        bindings: &mut Bindings,
    ) -> Option<()> {
        for (&arg, &ty) in args.iter().zip(sig.args) {
            let (Arg::Callback(def), Type::Callback(first, n)) = (arg, ty) else {
                continue;
            };
            let (params, result) = sig.callback(first, n);
            let params = params.iter();
            let args = params.map(|&t| self.resolve(sig, t, None, bindings).map(Arg::Data));
            if let Some(args) = args.collect::<Option<Vec<_>>>() {
                self.boxes.insert(def);
                let (id, t) = self.keyed(def, &args)?;
                if self.instances[id].state & super::STARTED == 0 {
                    self.force(id)?;
                }
                let t = self.types.fix(t)?;
                self.resolve(sig, result, Some(t), bindings)?;
            }
        }
        Some(())
    }

    /// Give arguments whose type isn't known yet the one that the signature of the
    /// function that took `def` first gives them.
    pub(super) fn parameter_types(&mut self, def: DefId, args: &[Arg]) -> Option<()> {
        let Some(Some(known)) = self.takes.get(&def) else {
            return Some(());
        };
        for (&arg, t) in args.iter().zip(known.clone()) {
            if let Arg::Data(arg) = arg
                && crate::check::variable(self.types.root(arg))
            {
                self.types.unify(arg, t)?;
            }
        }
        Some(())
    }

    /// The type that a signature gives a value. `actual` is the value's own type,
    /// which binds the type variables.
    pub(super) fn resolve(
        &mut self,
        sig: &Signature<'_>,
        ty: Type,
        actual: Option<Ty>,
        bindings: &mut Bindings,
    ) -> Option<Ty> {
        match ty {
            Type::Data(t) => Some(Ty::from(t)),
            Type::Record(first, n) => {
                let fields = &sig.required[crate::wide(first)..][..usize::from(n)];
                self.required_fields(sig, fields, actual?, bindings)
            }
            Type::Variable(name, list) => {
                self.resolve_variable(sig, (name.into(), list), actual, bindings)
            }
            Type::List(at) => {
                let item = actual.and_then(|t| self.types.item(t));
                let item = self.resolve(sig, sig.inner(at), item, bindings)?;
                self.known_list(item)
            }
            Type::Applied(start, n) => self.resolve_applied(sig, (start, n), actual, bindings),
            Type::Never => Some(NOTHING),
            Type::Callback(..) => None,
        }
    }

    /// A caller can supply extra fields, but must meet every requirement
    /// even when the body never reads the field.
    fn required_fields(
        &mut self,
        sig: &Signature<'_>,
        fields: &[(&str, Type)],
        actual: Ty,
        bindings: &mut Bindings,
    ) -> Option<Ty> {
        let layout = self.types.layout(actual);
        if self.declared_type(layout).is_some() || !(RECORD..=END_RECORD).contains(&layout) {
            return self.types.fail("expected a record");
        }
        let mut shape = self.named_shape(actual);
        for &(name, expected) in fields {
            let field = if let Some((c, args)) = &mut shape {
                let i = c.names.iter().position(|&n| n == name)?;
                self.schema(c.ty, c.fields[i], None, args)?
            } else {
                self.fields(layout)?.iter().find(|f| f.0 == name)?.1
            };
            let ty = self.resolve(sig, expected, Some(field), bindings)?;
            self.types.supply(field, ty)?;
        }
        Some(actual)
    }

    fn resolve_applied(
        &mut self,
        sig: &Signature<'_>,
        (start, n): (u32, u16),
        actual: Option<Ty>,
        bindings: &mut Bindings,
    ) -> Option<Ty> {
        let (template, params) = sig.applied(start, n);
        if let (RESULT, &[value, error]) = (template, params) {
            return self.resolve_result(sig, (value, error), actual, bindings);
        }
        self.resolve_parts(sig, (template, params), actual, bindings)
    }

    /// The type of a result whose error is a type variable. Two results hold the
    /// value and the error, unless the errors are names.
    fn resolve_result(
        &mut self,
        sig: &Signature<'_>,
        (value, error): (Type, Type),
        actual: Option<Ty>,
        bindings: &mut Bindings,
    ) -> Option<Ty> {
        let halves = actual.map(|t| self.carried(t));
        let named = match (halves, error) {
            (Some(halves), _) => halves.is_none(),
            (None, Type::Variable(name, _)) => {
                let bound = bindings.get(usize::from(name)).copied().flatten();
                bound.is_none_or(|t| self.types.root(t) == FAILED)
            }
            _ => false,
        };
        if named {
            return self.resolve_parts(sig, (RESULT, &[value]), actual, bindings);
        }
        let (a, b) = halves.flatten().unzip();
        let a = self.resolve_parts(sig, (RESULT, &[value]), a, bindings)?;
        let b = self.resolve_parts(sig, (RESULT, &[error]), b, bindings)?;
        actual.or_else(|| self.types.apply(crate::check::PAIR, vec![a, b]))
    }

    fn resolve_parts(
        &mut self,
        sig: &Signature<'_>,
        (template, params): (Ty, &[Type]),
        actual: Option<Ty>,
        bindings: &mut Bindings,
    ) -> Option<Ty> {
        if let Some(t) = actual {
            let root = self.types.expect(t, template)?;
            for (i, &param) in params.iter().enumerate() {
                let given = self.types.given(root, i)?;
                let expected = self.resolve(sig, param, Some(given), bindings)?;
                self.types.supply(given, expected)?;
            }
            self.types.layout(root);
            return Some(self.types.root(root));
        }
        let mut args = Vec::with_capacity(params.len());
        for &param in params {
            if let Type::Variable(name, false) = param
                && bindings.get(usize::from(name)).is_none_or(Option::is_none)
            {
                self.loose = true;
                bind(bindings, usize::from(name), self.types.fresh());
            }
            args.push(self.resolve(sig, param, None, bindings)?);
        }
        self.types.apply(template, args)
    }

    /// The type of a list whose items can have type `item`.
    fn known_list(&mut self, mut item: Ty) -> Option<Ty> {
        if self.is_result(item) {
            item = self.types.apply(crate::check::tuple(1)?, vec![item])?;
        }
        self.types.list(item)
    }

    /// Once a literal is tied to a slot, varying the result without its
    /// specialization would give the literal and its use different widths.
    fn own_result(&self, id: usize) -> bool {
        let (file, d) = self.definition(self.instances[id].def);
        file.bounds(d).is_some() || !file.numbers.is_empty() && d.needs_caller()
    }

    /// Recover the type arguments of a specialization for its body.
    fn instance_types(&mut self, id: usize, sig: &Signature<'_>) -> Bindings {
        let mut bindings = std::mem::take(&mut self.types.substitutions);
        let args = self.instances[id].args().map(Some).chain([None]);
        let result = Arg::Data(self.instances[id].result);
        for (i, &ty) in args.zip(sig.args.iter().chain([&sig.result])) {
            let arg = i.map_or(result, |i| self.args[i]);
            if let Arg::Data(t) = arg {
                let t = self.types.root(t);
                self.resolve(sig, ty, Some(t), &mut bindings);
            }
        }
        bindings
    }

    pub(super) fn number_type(&mut self, number: crate::infer::Number) -> Option<Ty> {
        use crate::infer::Number;
        match number {
            Number::Integer(t) => Some(t),
            Number::Parameter(i) => {
                let id = self.frame.id;
                let (file, d) = self.definition(self.instances[id].def);
                let mut bindings = self.instance_types(id, &file.signature(d)?);
                let ty = bindings.get(i).copied().flatten();
                bindings.clear();
                self.types.substitutions = bindings;
                ty
            }
        }
    }

    /// Let the body of a function with a `where` clause use its type variables.
    pub(super) fn name_types(&mut self, id: usize, file: &'a Index<'a>, d: Def) -> Option<()> {
        let Some(bounds) = file.bounds(d) else {
            return Some(());
        };
        let sig = file.signature(d)?;
        let mut bindings = self.instance_types(id, &sig);
        for &bound in &bounds.members {
            if let Some(&Some(t)) = bindings.get(bound.variable) {
                let grows = bounds.grows.then_some(self.instances[id].def);
                self.require_member(t, bound, grows, bounds.open)?;
            }
        }
        for (&name, &t) in bounds.names.iter().zip(&bindings) {
            if let Some(t) = t {
                self.locals
                    .push((name, Arg::Type(self.types.root(t)), Val::NONE));
            }
        }
        bindings.clear();
        self.types.substitutions = bindings;
        Some(())
    }

    /// A numeral can default to Nat. The item type of an empty list
    /// needs a caller if a method will be used on it.
    pub(super) fn require_owner(&mut self, t: Ty, name: &str) -> Option<()> {
        if crate::check::variable(t)
            && !self.types.undecided(t)
            && !matches!(name, "equals" | "inspect")
        {
            return self
                .types
                .fail(format!("the type that supplies `{name}` is unknown"));
        }
        Some(())
    }

    /// A caller supplies all the members in the signature, including unused ones.
    fn require_member(
        &mut self,
        t: Ty,
        bound: Bound<'_>,
        grows: Option<DefId>,
        open: u16,
    ) -> Option<()> {
        use crate::check::{END_LIST, INTS, TEXT, TEXTS};
        use crate::standard::{lookup, ty};
        let t = self.types.template(t);
        let name = bound.name;
        self.require_owner(t, name)?;
        let arity = if let Some(id) = self.method_named(t, name) {
            if grows == Some(id) {
                return self.types.fail("this bound needs larger and larger types");
            }
            Some(self.definition(id).1.arity())
        } else if let Some(d) = super::Derived::ALL.into_iter().find(|d| d.name() == name) {
            Some(usize::from(d != super::Derived::Inspect) + 1)
        } else {
            let entry = match t {
                crate::check::HOST => lookup(ty::HOST, name),
                TEXT => lookup(ty::STR, name),
                INTS..=END_LIST | TEXTS => lookup(ty::LIST, name),
                RESULT => lookup(ty::RESULT, name),
                _ if self.unknown(t) => return Some(()),
                _ => self.numeric_entry(t, name),
            };
            if open != 0 && entry.is_some_and(|e| e.open == open) {
                return self.types.fail("the bound leaves its result type open");
            }
            entry.map(|e| usize::from(e.arity))
        };
        match arity {
            Some(n) if n == bound.arity => Some(()),
            Some(_) => self
                .types
                .fail(format!("wrong number of arguments for {name}")),
            None => self.types.fail(format!("the type has no member {name}")),
        }
    }

    /// The type of the variable with number `i`, or of a list of them.
    fn resolve_variable(
        &mut self,
        sig: &Signature<'_>,
        (i, list): (usize, bool),
        actual: Option<Ty>,
        bindings: &mut Bindings,
    ) -> Option<Ty> {
        if i >= bindings.len() {
            bindings.resize(i + 1, None);
        }
        if bindings[i].is_none() {
            let t = actual?;
            let t = if list { self.types.item(t)? } else { t };
            // The arguments of a type can't be numerals.
            let decided = t == NUM && sig.names_types();
            bindings[i] = Some(if decided { NAT } else { t });
        }
        let value = self.types.root(bindings[i]?);
        if list
            && value > LAST
            && let Some(items) = actual.and_then(|t| self.types.item(t))
        {
            self.types.unify(value, items)?;
        }
        let value = self.types.root(value);
        if list {
            self.types.list(value)
        } else {
            Some(value)
        }
    }

    pub(super) fn constrain(&mut self, id: usize, sig: &Signature<'_>) -> Option<()> {
        let mut bindings = std::mem::take(&mut self.types.substitutions);
        self.constrain_arguments(id, sig, &mut bindings)?;
        let kept = self.constrain_callbacks(id, sig, &mut bindings)?;
        self.member_results(id, sig, &mut bindings);
        // The errors of `Result(a, _)` can have fields if those of an argument have.
        if kept
            && let Type::Applied(at, 2) = sig.result
            && let (RESULT, &[_, Type::Variable(error, _)]) = sig.applied(at, 2)
            && bindings.get(usize::from(error)).is_none_or(Option::is_none)
        {
            bind(&mut bindings, error.into(), self.types.fresh());
        }
        self.constrain_result(id, sig, &mut bindings)?;
        bindings.clear();
        self.types.substitutions = bindings;
        Some(())
    }

    /// Bind the type variables in the arguments that are values.
    fn constrain_arguments(
        &mut self,
        id: usize,
        sig: &Signature<'_>,
        bindings: &mut Bindings,
    ) -> Option<()> {
        let range = self.instances[id].args();
        let n = sig.args.len();
        for i in 0..2 * n {
            let (at, ty) = (range.start + i % n, sig.args[i % n]);
            // The other arguments decide what an empty list holds.
            let empty = matches!({ self.args[at] }, Arg::Data(t) if self.types.empty(t));
            if empty != (i >= n) {
                continue;
            }
            match (self.args[at], ty) {
                (Arg::Data(t), Type::Applied(at, 2)) if self.always_fails(t) => {
                    let error = self.types.given(t, 1)?;
                    let ty = sig.applied(at, 2).1[1];
                    let expected = self.resolve(sig, ty, Some(error), bindings)?;
                    self.types.unify(error, expected)?;
                }
                (Arg::Data(t), _) => {
                    let actual = self.types.root(t);
                    let expected = self.resolve(sig, ty, Some(actual), bindings)?;
                    self.types.supply(t, expected)?;
                    self.args[at] = Arg::Data(expected);
                }
                (Arg::Callback(_), Type::Callback(..)) => {}
                _ => return self.types.fail("expected a function here"),
            }
        }
        Some(())
    }

    /// Check the arguments that are functions, and find the errors that they pass on.
    /// Return whether an argument has errors with fields.
    fn constrain_callbacks(
        &mut self,
        id: usize,
        sig: &Signature<'_>,
        bindings: &mut Bindings,
    ) -> Option<bool> {
        // In (a -> b, a) -> b the last argument supplies the callback input.
        let mut kept = false;
        let mut failures = self.passes_errors(sig).then_some(0);
        let (file, d) = self.definition(self.instances[id].def);
        let added = if file.in_library() && self.valued {
            crate::standard::added_errors(file.tokens[d.start()].text(file.source))
        } else {
            &[]
        };
        if !added.is_empty() {
            failures = added
                .iter()
                .try_fold(0, |all, tag| Some(all | self.one_written(tag)?));
        }
        for (i, &ty) in self.instances[id].args().zip(sig.args) {
            match (self.args[i], ty) {
                (Arg::Callback(def), Type::Callback(start, count)) => {
                    let (params, result) = sig.callback(start, count);
                    let own = self.args[self.instances[id].args()].to_vec();
                    let types = (params, result);
                    let (callback, t) =
                        self.constrain_callback(sig, (&own, def), types, bindings)?;
                    if !added.is_empty() || same_errors(sig, result, sig.result) {
                        let errors = self.errors_from(callback);
                        failures = failures.and_then(|all| Some(all | errors?));
                    }
                    kept |= self.valued && self.carried(t).is_some();
                }
                (Arg::Data(t), _) => kept |= self.valued && self.carried(t).is_some(),
                _ => (),
            }
        }
        if let Some(errors) = failures {
            self.failures.insert(id, errors);
        }
        Some(kept)
    }

    /// Bind the type variables in what the methods of a `where` clause return.
    fn member_results(&mut self, id: usize, sig: &Signature<'_>, bindings: &mut Bindings) {
        let (file, d) = self.definition(self.instances[id].def);
        let Some(bounds) = file.bounds(d) else { return };
        for bound in &bounds.members {
            if let Some(result @ (Type::Applied(..) | Type::List(_) | Type::Variable(..))) =
                bound.result
                && let Some(&Some(t)) = bindings.get(bound.variable)
                && let Some(actual) = self.member_result(t, bound.name)
            {
                self.resolve(sig, result, Some(actual), bindings);
            }
        }
    }

    /// The type that the signature of a method gives its result.
    fn member_result(&mut self, owner: Ty, name: &str) -> Option<Ty> {
        let template = self.types.template(owner);
        let id = self.method_named(template, name)?;
        let (file, d) = self.definition(id);
        let sig = file.signature(d)?;
        let mut bindings = vec![];
        self.resolve(&sig, *sig.args.first()?, Some(owner), &mut bindings)?;
        let loose = self.loose;
        let result = self.resolve(&sig, sig.result, None, &mut bindings);
        self.loose = loose;
        result
    }

    fn constrain_result(
        &mut self,
        id: usize,
        sig: &Signature<'_>,
        bindings: &mut Bindings,
    ) -> Option<()> {
        let result = self.instances[id].result;
        let open = matches!(
            sig.result,
            Type::Variable(..) | Type::Applied(..) | Type::List(_)
        );
        if open || id == 0 {
            self.loose = false;
            // Each call decides what a function such as `unwrap : Wrapped -> a` returns.
            let undecided = |t: &Type| {
                let name = variable(*t);
                name.is_some_and(|i| bindings.get(usize::from(i)).is_none_or(Option::is_none))
            };
            let mut own = self.own_result(id);
            if undecided(&sig.result) {
                self.loose = true;
                own = true;
                // In `List(a)`, `a` must have its own type apart from the list.
                bind(bindings, variable(sig.result)?.into(), self.types.fresh());
            } else if let Type::Applied(at, n) = sig.result {
                let (owner, items) = sig.applied(at, n);
                own |= members(owner).is_some() && items.iter().any(undecided);
            }
            let ty = self.resolve(sig, sig.result, None, bindings)?;
            // In Result(a, _), the body decides the error for all callers.
            if self.loose && !(self.valued && self.carried(ty).is_some()) {
                self.varied.insert(id, own);
            }
            if matches!(sig.result, Type::Applied(..))
                && let Some(types) = self.few_members(ty)
                && self.instances[id].count > 0
            {
                self.tuple_calls.entry(id).or_default().output = Some(types[0]);
            }
            self.types.unify(result, ty)?;
        }
        if self.takes_tuples(id, sig) {
            self.tuple_calls.entry(id).or_default().inputs = true;
        }
        (open || matches!(sig.result, Type::Data(_) | Type::Never)).then_some(())
    }

    /// Whether a type is a result whose errors have fields.
    fn keeps_errors(&self, sig: &Signature<'_>, t: Type, bindings: &Bindings) -> bool {
        let Type::Applied(at, 2) = t else {
            return false;
        };
        match sig.applied(at, 2) {
            (crate::check::PAIR, _) => true,
            (RESULT, &[_, Type::Variable(name, _)]) => bindings
                .get(usize::from(name))
                .copied()
                .flatten()
                .is_some_and(|t| self.is_union(t)),
            (_, &[Type::Applied(..) | Type::Data(_), Type::Applied(at, 1)]) => {
                sig.applied(at, 1).0 == RESULT
            }
            _ => false,
        }
    }

    fn constrain_callback(
        &mut self,
        sig: &Signature<'_>,
        (own, def): (&[Arg], DefId),
        (params, result): (&[Type], Type),
        bindings: &mut Bindings,
    ) -> Option<(usize, Ty)> {
        let mut args = Vec::with_capacity(params.len());
        for &t in params {
            // No argument decides this type if the function never calls it.
            let any = variable(t).map(|_| self.types.fresh());
            args.push(Arg::Data(self.resolve(sig, t, any, bindings)?));
        }
        self.parameter_types(def, &args)?;
        self.note_parameters(def, &args);
        let fresh = self.instances.len();
        self.boxes.insert(def);
        let (id, actual) = self.instance(def, &mut args)?;
        if id == fresh && !matches!(result, Type::Data(_)) {
            if self.keeps_errors(sig, result, bindings) {
                // `|x| Ok(x)` doesn't say that an error can have fields.
                let loose = self.loose;
                let expected = self.resolve(sig, result, None, bindings)?;
                self.loose = loose;
                self.types.unify(actual, expected)?;
            }
            self.force(id)?;
        }
        let actual = self.types.root(actual);
        if let Type::Variable(name, false) = result
            && self.valued
            && let Some(&Some(bound)) = bindings.get(usize::from(name))
            && let either = self.either_result(def, bound, actual)?
            && either != FAILED
        {
            if either != self.types.root(bound) {
                self.keep_before(sig, (own, def), result, either);
            }
            bind(bindings, name.into(), either);
            return Some((id, either));
        }
        if result != Type::Never {
            let expected = self.resolve(sig, result, Some(actual), bindings)?;
            self.types.unify(actual, expected)?;
        }
        Some((id, actual))
    }

    /// Give the functions with the type `result` before `def` the result `either`.
    fn keep_before(
        &mut self,
        sig: &Signature<'_>,
        (own, def): (&[Arg], DefId),
        result: Type,
        either: Ty,
    ) {
        let all = sig.args.iter().zip(own);
        let all = all.filter_map(|(&ty, &arg)| match (ty, arg) {
            (Type::Callback(start, n), Arg::Callback(def)) => {
                (sig.callback(start, n).1 == result).then_some(def)
            }
            _ => None,
        });
        let before = all.take_while(|&d| d != def);
        self.kept.extend(before.map(|d| (d, either)));
    }

    /// Note what a function takes. Functions that take it as well can know less.
    fn note_parameters(&mut self, def: DefId, args: &[Arg]) {
        let types = args.iter().map(|&arg| match arg {
            Arg::Data(t) => Some(self.types.root(t)).filter(|&t| !crate::check::variable(t)),
            _ => None,
        });
        if let Some(types) = types.collect::<Option<Vec<_>>>() {
            let known = self.takes.entry(def).or_insert_with(|| Some(types.clone()));
            if known.as_ref() != Some(&types) {
                *known = None;
            }
        }
    }

    /// Whether the errors of a function's result all come from the functions that it
    /// takes, as in `first! : ({} => a, {} => a) => a`.
    fn passes_errors(&self, sig: &Signature<'_>) -> bool {
        let Some(name) = error_variable(sig, sig.result).filter(|_| self.valued) else {
            return false;
        };
        let mut any = false;
        let passes = sig.args.iter().all(|&ty| match ty {
            Type::Callback(start, n) => {
                let result = sig.callback(start, n).1;
                let same = same_errors(sig, result, sig.result);
                any |= same;
                same || !sig.uses(result, name)
            }
            _ => !sig.uses(ty, name),
        });
        passes && any
    }

    /// The errors that a call can return, if they are known.
    fn errors_from(&self, id: usize) -> Option<u128> {
        let (file, d) = self.definition(self.instances[id].def);
        let declared = self.declared_errors(file, d, d.arity());
        declared.or_else(|| self.failures.get(&id).copied())
    }

    /// The type of two callbacks' results if the errors of only one have fields.
    /// `parameter_result` gives the other's a place for one. Otherwise [`FAILED`].
    fn either_result(&mut self, def: DefId, a: Ty, b: Ty) -> Option<Ty> {
        let (value, kept, named) = match (self.carried(a), self.carried(b)) {
            (Some((value, _)), None) if self.is_result(b) => {
                self.kept.insert(def, a);
                (value, a, b)
            }
            (None, Some((value, _))) if self.is_result(a) => (value, b, a),
            _ => return Some(FAILED),
        };
        if named != FAILED {
            self.types.unify(value, named)?;
        }
        Some(self.types.root(kept))
    }

    /// The result of a function that another one takes, in the way that its
    /// signature needs.
    pub(super) fn parameter_result(&mut self, def: DefId, value: Value) -> Option<Value> {
        match self.kept.get(&def) {
            Some(&t) => self.kept_as(value, t),
            None => Some(value),
        }
    }
}
