//! Match a declaration to one specialization and check its callbacks.
use super::{Arg, DefId, Front, LAST, PAIR, TRY_PAIR, TUPLE, Ty, Type, Val, loops, wide};
use crate::{
    index::Signature,
    ssa::{End, Inst},
};

/// What each type variable of a signature stands for, if known.
type Bindings = Vec<Option<Ty>>;

const fn variable(ty: Type) -> Option<u16> {
    match ty {
        Type::Variable(name, _) => Some(name),
        _ => None,
    }
}

impl Front<'_, '_> {
    /// Match the types of arguments with a signature that names a generic type.
    pub(super) fn declared_arguments(&mut self, def: DefId, args: &[Arg]) -> Option<Vec<Arg>> {
        let (file, d) = self.definition(def);
        let mut args = args.to_vec();
        if d.signature != 0 {
            let sig = file.signature(d)?;
            let mut bindings = Vec::new();
            let mut expected = Vec::with_capacity(args.len());
            for (&arg, &ty) in args.iter().zip(sig.args) {
                expected.push(if let Arg::Data(t) = arg {
                    let u = self.resolve(&sig, ty, Some(t), &mut bindings)?;
                    self.types.argument(t, u)?;
                    Some(u)
                } else {
                    None
                });
            }
            for (arg, t) in args.iter_mut().zip(expected) {
                *arg = t.map_or(*arg, Arg::Data);
            }
        }
        for arg in &mut args {
            if let Arg::Data(t) = arg {
                *t = self.types.fix(*t)?;
            }
        }
        Some(args)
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
                    bindings[i] = Some(if list { loops::item(t)? } else { t });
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
        let given = match actual {
            Some(t) => self.types.arguments(t, template)?,
            None => vec![],
        };
        let mut args = Vec::with_capacity(params.len());
        for (i, &param) in params.iter().enumerate() {
            let actual = match (given.get(i), param) {
                (Some(&t), _) => Some(t),
                (None, Type::Variable(name, false))
                    if bindings.get(usize::from(name)).is_none_or(Option::is_none) =>
                {
                    Some(self.types.fresh())
                }
                _ => None,
            };
            let t = self.resolve(sig, param, actual, bindings)?;
            if let Some(actual) = actual {
                self.types.unify(actual, t)?;
            }
            args.push(t);
        }
        Some(self.types.apply(template, &args))
    }

    /// The type of a list whose items are all known to have type `item`.
    fn known_list(&mut self, item: Ty) -> Option<Ty> {
        let t = self.types.layout(item);
        (t <= LAST && !self.types.is_generic(t)).then_some(())?;
        loops::list_of(t)
    }

    pub(super) fn constrain(&mut self, id: usize, sig: &Signature<'_>) -> Option<()> {
        let mut bindings = Bindings::new();
        // In (a -> b, a) -> b the second argument supplies the callback input.
        for (p, &ty) in sig.args.iter().enumerate() {
            let arg = self.args[self.instances[id].args().start + p];
            if let (Type::Variable(..) | Type::Applied(..) | Type::List(_), Arg::Data(t)) =
                (ty, arg)
            {
                let actual = self.types.root(t);
                self.resolve(sig, ty, Some(actual), &mut bindings)?;
            }
        }
        for (p, &ty) in sig.args.iter().enumerate() {
            let at = self.instances[id].args().start + p;
            match (self.args[at], ty) {
                (Arg::Pair(a, b), Type::Pair(x, y)) => {
                    self.types.argument(a, x.into())?;
                    self.types.argument(b, y.into())?;
                    self.args[at] = Arg::Pair(x.into(), y.into());
                }
                (Arg::Data(t), _) => {
                    let actual = self.types.root(t);
                    let expected = self.resolve(sig, ty, Some(actual), &mut bindings)?;
                    self.types.argument(t, expected)?;
                    self.args[at] = Arg::Data(expected);
                }
                (Arg::Callback(def), Type::Callback(start, n)) => {
                    let (params, result) = sig.callback(start, n);
                    self.constrain_callback(sig, def, (params, result), &mut bindings)?;
                }
                _ => return self.types.fail("expected a pure callback signature"),
            }
        }
        let result = self.result_type(id, sig, &mut bindings)?;
        self.types.unify(self.instances[id].result, result)
    }

    fn constrain_callback(
        &mut self,
        sig: &Signature<'_>,
        def: DefId,
        (params, result): (&[Type], Type),
        bindings: &mut Bindings,
    ) -> Option<()> {
        let args = params
            .iter()
            .map(|&t| self.resolve(sig, t, None, bindings).map(Arg::Data))
            .collect::<Option<Vec<_>>>()?;
        let fresh = self.instances.len();
        let (id, actual) = self.instance(def, &args)?;
        if id == fresh && matches!(result, Type::Variable(..)) {
            self.force(id)?;
        }
        let actual = self.types.root(actual);
        let expected = self.resolve(sig, result, Some(actual), bindings)?;
        self.types.unify(actual, expected)
    }

    fn result_type(
        &mut self,
        id: usize,
        sig: &Signature<'_>,
        bindings: &mut Bindings,
    ) -> Option<Ty> {
        let result = sig.result;
        Some(match result {
            Type::Pair(a, b) | Type::TryPair(a, b) => {
                self.results.insert(id, (a.into(), b.into()));
                if matches!(result, Type::Pair(..)) {
                    PAIR
                } else {
                    TRY_PAIR
                }
            }
            Type::Tuple(t, n) => {
                self.types.scalar(t.into())?;
                self.results
                    .insert(id, (loops::list_of(t.into())?, n.into()));
                TUPLE
            }
            ty => self.resolve(sig, ty, None, bindings)?,
        })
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
                if let Inst::Read(list, _) = inst {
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
