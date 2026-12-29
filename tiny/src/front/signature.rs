//! Match a declaration to one specialization and check its callbacks.
use super::{Arg, Def, DefId, EMPTY, Front, LAST, NAT, NUM, Output, Ty, Type, Val, loops, wide};
use crate::{
    index::{Bound, Index, Signature},
    ssa::{End, Host, Inst},
};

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

impl<'a> Front<'a, '_> {
    /// Match the types of arguments with a signature that names a generic type.
    pub(super) fn declared_arguments(&mut self, def: DefId, args: &mut [Arg]) -> Option<()> {
        let (file, d) = self.definition(def);
        if d.signature != 0 {
            let sig = file.signature(d)?;
            let mut bindings = Vec::new();
            for (i, &ty) in sig.args.iter().enumerate() {
                let Arg::Data(t) = *args.get(i)? else {
                    continue;
                };
                if let Some(name) = variable(ty) {
                    self.grown(&sig, args, (name, t), &mut bindings)?;
                    let bound = bindings.get(usize::from(name)).is_some_and(Option::is_some);
                    if self.types.root(t) == EMPTY && !bound {
                        self.callback_results(&sig, args, &mut bindings)?;
                    }
                }
                let u = self.resolve(&sig, ty, Some(t), &mut bindings)?;
                self.types.argument(t, u)?;
                args[i] = Arg::Data(u);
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
        if !number && start != EMPTY || bound.is_some_and(|t| t <= LAST) {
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
            Type::Variable(name, list) => {
                let i = usize::from(name);
                if i >= bindings.len() {
                    bindings.resize(i + 1, None);
                }
                if bindings[i].is_none() {
                    let t = actual?;
                    let t = if list { loops::item(t)? } else { t };
                    // The arguments of a type can't be numerals.
                    let decided = t == NUM && sig.names_types();
                    bindings[i] = Some(if decided { NAT } else { t });
                }
                let value = self.types.root(bindings[i]?);
                if list
                    && value > LAST
                    && let Some(items) = actual.and_then(loops::item)
                {
                    self.types.unify(value, items)?;
                }
                let value = self.types.root(value);
                if list {
                    loops::list_of(value)
                } else {
                    Some(value)
                }
            }
            Type::List(at) => {
                let item = actual.and_then(|t| loops::item(self.types.root(t)));
                let item = self.resolve(sig, sig.inner(at), item, bindings)?;
                self.known_list(item)
            }
            Type::Applied(start, n) => self.resolve_applied(sig, (start, n), actual, bindings),
            _ => None,
        }
    }

    fn resolve_applied(
        &mut self,
        sig: &Signature<'_>,
        (start, n): (u32, u16),
        actual: Option<Ty>,
        bindings: &mut Bindings,
    ) -> Option<Ty> {
        let (template, params) = sig.applied(start, n);
        let mut args = match actual {
            Some(t) => self.types.arguments(t, template)?,
            None => Vec::with_capacity(params.len()),
        };
        for (i, &param) in params.iter().enumerate() {
            let actual = match (args.get(i), param) {
                (Some(&t), _) => Some(t),
                (None, Type::Variable(name, false))
                    if bindings.get(usize::from(name)).is_none_or(Option::is_none) =>
                {
                    self.loose = true;
                    Some(self.types.fresh())
                }
                _ => None,
            };
            let t = self.resolve(sig, param, actual, bindings)?;
            if let Some(actual) = actual {
                self.types.unify(actual, t)?;
            }
            if let Some(slot) = args.get_mut(i) {
                *slot = t;
            } else {
                args.push(t);
            }
        }
        self.types.apply(template, args)
    }

    /// The type of a list whose items are all known to have type `item`.
    fn known_list(&mut self, mut item: Ty) -> Option<Ty> {
        if self.is_result(item) {
            item = self.types.apply(crate::check::tuple(1)?, vec![item])?;
        }
        let t = self.types.layout(item);
        (t <= LAST && !self.types.is_generic(t)).then_some(())?;
        loops::list_of(t)
    }

    fn bounds(&self, id: usize) -> Option<&[&'a str]> {
        let (file, d) = self.definition(self.instances[id].def);
        file.bounded(d)
    }

    /// Let the body of a function with a `where` clause use its type variables.
    pub(super) fn name_types(&mut self, id: usize, file: &'a Index<'a>, d: Def) -> Option<()> {
        let Some(bounds) = file.bounds(d) else {
            return Some(());
        };
        let sig = file.signature(d)?;
        let mut bindings = Bindings::new();
        let args = self.args[self.instances[id].args()].to_vec();
        let result = Arg::Data(self.instances[id].result);
        for (arg, &ty) in args
            .into_iter()
            .chain([result])
            .zip(sig.args.iter().chain([&sig.result]))
        {
            if let Arg::Data(t) = arg {
                let t = self.types.root(t);
                self.resolve(&sig, ty, Some(t), &mut bindings);
            }
        }
        for &bound in &bounds.members {
            if let Some(&Some(t)) = bindings.get(bound.variable) {
                self.require_member(t, bound)?;
            }
        }
        for (&name, t) in bounds.names.iter().zip(bindings) {
            if let Some(t) = t {
                self.locals
                    .push((name, Arg::Type(self.types.root(t)), Val::NONE));
            }
        }
        Some(())
    }

    /// A caller supplies all the members in the signature, including unused ones.
    fn require_member(&mut self, t: Ty, bound: Bound<'_>) -> Option<()> {
        use crate::check::{END_LIST, INTS, RESULT, TEXT, TEXTS};
        use crate::standard::{lookup, ty};
        let t = self.types.template(t);
        let name = bound.name;
        let arity = if let Some(id) = self.method_named(t, name) {
            Some(self.definition(id).1.arity())
        } else if let Some(d) = super::Derived::ALL.into_iter().find(|d| d.name() == name) {
            Some(usize::from(d != super::Derived::Inspect) + 1)
        } else {
            let entry = match t {
                TEXT => lookup(ty::STR, name),
                INTS..=END_LIST | TEXTS => lookup(ty::LIST, name),
                RESULT => lookup(ty::RESULT, name),
                _ if self.unknown(t) => return Some(()),
                _ => self.numeric_entry(t, name),
            };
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

    pub(super) fn constrain(&mut self, id: usize, sig: &Signature<'_>) -> Option<()> {
        let mut bindings = Bindings::new();
        let mut callbacks = false;
        let range = self.instances[id].args();
        for (p, &ty) in sig.args.iter().enumerate() {
            let at = range.start + p;
            match (self.args[at], ty) {
                (Arg::Pair(a, b), Type::Pair(x, y)) => {
                    self.types.argument(a, x.into())?;
                    self.types.argument(b, y.into())?;
                    self.args[at] = Arg::Pair(x.into(), y.into());
                }
                (Arg::Pair(crate::check::FAILED, error), Type::Applied(at, 2)) => {
                    let ty = sig.applied(at, 2).1[1];
                    let expected = self.resolve(sig, ty, Some(error), &mut bindings)?;
                    self.types.argument(error, expected)?;
                }
                (Arg::Data(t), _) => {
                    let actual = self.types.root(t);
                    let expected = self.resolve(sig, ty, Some(actual), &mut bindings)?;
                    self.types.argument(t, expected)?;
                    self.args[at] = Arg::Data(expected);
                }
                (Arg::Callback(_), Type::Callback(..)) => callbacks = true,
                _ => return self.types.fail("expected a pure callback signature"),
            }
        }
        // In (a -> b, a) -> b the last argument supplies the callback input.
        if callbacks {
            for (i, &ty) in range.zip(sig.args) {
                if let (Arg::Callback(def), Type::Callback(start, n)) = (self.args[i], ty) {
                    let (params, result) = sig.callback(start, n);
                    self.constrain_callback(sig, def, (params, result), &mut bindings)?;
                }
            }
        }
        self.constrain_result(id, sig, &mut bindings)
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
            if let Type::Variable(name, false) = sig.result
                && bindings.get(usize::from(name)).is_none_or(Option::is_none)
                && self.bounds(id).is_some()
            {
                self.loose = true;
                bind(bindings, name.into(), result);
            }
            let ty = self.resolve(sig, sig.result, None, bindings)?;
            if self.loose {
                self.varied.insert(id, self.bounds(id).is_some());
            }
            return self.types.unify(result, ty);
        }
        if let Some(call) = self.field_call(id, result) {
            self.aggregates.insert(id, call);
        } else if !crate::check::scalar(result) {
            self.aggregate(id, sig.result)?;
        }
        Some(())
    }

    #[inline(never)]
    fn aggregate(&mut self, id: usize, result: Type) -> Option<()> {
        let output = match result {
            Type::Pair(a, b) | Type::TryPair(a, b) => Output::Pair(a.into(), b.into()),
            Type::Tuple(t, n) => {
                self.types.scalar(t.into())?;
                Output::Array(loops::list_of(t.into())?, n)
            }
            Type::Data(_) => return Some(()),
            _ => return None,
        };
        self.aggregates.entry(id).or_default().output = Some(output);
        Some(())
    }

    fn constrain_callback(
        &mut self,
        sig: &Signature<'_>,
        def: DefId,
        (params, result): (&[Type], Type),
        bindings: &mut Bindings,
    ) -> Option<()> {
        let mut args = params
            .iter()
            .map(|&t| self.resolve(sig, t, None, bindings).map(Arg::Data))
            .collect::<Option<Vec<_>>>()?;
        let fresh = self.instances.len();
        self.boxes.insert(def);
        let (id, actual) = self.instance(def, &mut args)?;
        if id == fresh && !matches!(result, Type::Data(_)) {
            self.force(id)?;
        }
        let actual = self.types.root(actual);
        let expected = self.resolve(sig, result, Some(actual), bindings)?;
        self.types.unify(actual, expected)
    }

    // Specialization can give two distinct type variables the same machine
    // type. Keep their identities through parameters, list heads and calls.
    pub(super) fn check_callbacks(
        &mut self,
        id: usize,
        body: Val,
        sig: &Signature<'_>,
    ) -> Option<()> {
        let args = &self.args[self.instances[id].args()];
        let applied = |t: &Type| matches!(t, Type::Applied(..) | Type::List(_));
        if !sig.args.iter().any(|t| variable(*t).is_some()) || sig.args.iter().any(applied) {
            return Some(());
        }
        let ssa = self.ssa.ssa();
        let mut origin = vec![None; ssa.repr.len()];
        let mut slot = 0;
        for (&arg, ty) in args.iter().zip(sig.args) {
            if matches!(arg, Arg::Data(_)) {
                origin[slot] = variable(*ty);
            }
            slot += self.slots(arg);
        }
        self.trace_variables(id, sig, &mut origin)?;
        if let Type::Variable(name, false) = sig.result
            && !self.definition(self.instances[id].def).1.matched()
            && origin[body.index()] != Some(name)
        {
            return self.types.fail("wrong generic callback result");
        }
        Some(())
    }

    fn trace_variables(
        &mut self,
        id: usize,
        sig: &Signature<'_>,
        origin: &mut [Option<u16>],
    ) -> Option<()> {
        let ssa = self.ssa.ssa();
        let args = &self.args[self.instances[id].args()];
        for (i, block) in ssa.blocks.iter().enumerate() {
            for &(v, inst) in &ssa.code[block.range()] {
                let list = match inst {
                    Inst::Read(list, ..) => Some(list),
                    Inst::Host(Host::Suffix | Host::Sublist, args) => Some(ssa.args(args)[0]),
                    _ => None,
                };
                if let Some(list) = list {
                    origin[v.index()] = origin[list.index()];
                }
                if let Inst::Call(callee, values) = inst
                    && let Some(f) = self.instances.get(callee.index())
                    && let Some(p) = args.iter().position(|&a| a == Arg::Callback(f.def))
                    && let Type::Callback(start, n) = sig.args[p]
                {
                    let (params, output) = sig.callback(start, n);
                    for (x, ty) in ssa.args(values).iter().zip(params) {
                        if origin[x.index()] != variable(*ty) {
                            return self.types.fail("wrong generic callback argument");
                        }
                    }
                    origin[v.index()] = variable(output);
                }
            }
            if let End::Jump(join, args) = block.end
                && let &[value] = ssa.args(args)
            {
                let param = wide(ssa.blocks[join.index()].params.start);
                let value = value.index();
                // The second arm ends immediately before its join.
                origin[param] = if join.index() == i + 1 && origin[param] != origin[value] {
                    None
                } else {
                    origin[value]
                };
            }
        }
        Some(())
    }
}
