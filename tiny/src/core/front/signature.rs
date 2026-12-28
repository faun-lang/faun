//! Match a declaration to one specialization and check its callbacks.
use super::{Arg, Front, LAST, Output, Ty, Type, Types, Val, loops, wide};
use crate::{
    index::Signature,
    ssa::{End, Inst},
};

struct Bindings(Vec<Option<Ty>>);

impl Bindings {
    fn resolve(&mut self, types: &mut Types, ty: Type, actual: Option<Ty>) -> Option<Ty> {
        match ty {
            Type::Data(t) => Some(Ty::from(t)),
            Type::Variable(name, list) => {
                let i = usize::from(name);
                if i >= self.0.len() {
                    self.0.resize(i + 1, None);
                }
                if self.0[i].is_none() {
                    let t = actual?;
                    self.0[i] = Some(if list { loops::item(t)? } else { t });
                }
                let value = types.root(self.0[i]?);
                if list
                    && value > LAST
                    && let Some(items) = actual.and_then(loops::item)
                {
                    types.unify(value, items)?;
                }
                let value = types.root(value);
                if list {
                    loops::list_of(value)
                } else {
                    Some(value)
                }
            }
            _ => None,
        }
    }
}

const fn variable(ty: Type) -> Option<u16> {
    match ty {
        Type::Variable(name, _) => Some(name),
        _ => None,
    }
}

impl Front<'_, '_> {
    pub(super) fn constrain(&mut self, id: usize, sig: &Signature<'_>) -> Option<()> {
        let mut bindings = Bindings(Vec::new());
        let mut callbacks = false;
        let range = self.instances[id].args();
        for (p, &ty) in sig.args.iter().enumerate() {
            let arg = &mut self.args[range.start + p];
            match (*arg, ty) {
                (Arg::Pair(a, b), Type::Pair(x, y)) => {
                    self.types.argument(a, x.into())?;
                    self.types.argument(b, y.into())?;
                    *arg = Arg::Pair(x.into(), y.into());
                }
                (Arg::Data(t), _) => {
                    let actual = self.types.root(t);
                    let expected = bindings.resolve(&mut self.types, ty, Some(actual))?;
                    self.types.argument(t, expected)?;
                    *arg = Arg::Data(expected);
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
                    self.constrain_callback(def, params, result, &mut bindings)?;
                }
            }
        }
        let result = self.instances[id].result;
        if matches!(sig.result, Type::Variable(..)) || id == 0 {
            let ty = bindings.resolve(&mut self.types, sig.result, None)?;
            return self.types.unify(result, ty);
        }
        if !matches!(result, super::INT..=super::BOOL) {
            self.aggregate(id, sig.result)?;
        }
        Some(())
    }

    #[inline(never)]
    fn aggregate(&mut self, id: usize, result: Type) -> Option<()> {
        let output = match result {
            Type::Pair(a, b) | Type::TryPair(a, b) => Some(Output::Pair(a.into(), b.into())),
            Type::Tuple(t, n) => {
                self.types.scalar(t.into())?;
                Some(Output::Array(loops::list_of(t.into())?, n))
            }
            Type::Data(_) => None,
            _ => return None,
        };
        let transfer = self.transfer(id, result);
        if transfer.is_some() || output.is_some() {
            self.aggregates
                .insert(id, super::Aggregate { transfer, output });
        }
        Some(())
    }

    fn constrain_callback(
        &mut self,
        def: super::DefId,
        params: &[Type],
        result: Type,
        bindings: &mut Bindings,
    ) -> Option<()> {
        let args = params
            .iter()
            .map(|&t| bindings.resolve(&mut self.types, t, None).map(Arg::Data))
            .collect::<Option<Vec<_>>>()?;
        let fresh = self.instances.len();
        let (id, actual) = self.instance(def, &args)?;
        if id == fresh && matches!(result, Type::Variable(..)) {
            self.force(id)?;
        }
        let actual = self.types.root(actual);
        let expected = bindings.resolve(&mut self.types, result, Some(actual))?;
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
        if !sig.args.iter().any(|t| variable(*t).is_some()) {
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
            && !self.definition(self.instances[id].def).1.matched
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
