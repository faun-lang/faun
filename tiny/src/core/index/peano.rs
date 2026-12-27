use super::Data;
use crate::{facts::Op, peano::classify};
use faun_syntax::{
    Module,
    ast::{self, Arrow, Item, MethodItem as M, Type},
};

pub(crate) struct Natural<'a> {
    pub(crate) name: &'a str,
    pub(crate) zero: &'a str,
    pub(crate) succ: &'a str,
    ops: rustc_hash::FxHashMap<&'a str, Option<Op>>,
}

impl<'a> Natural<'a> {
    pub(crate) fn get(&self, name: &str) -> Option<Op> {
        self.ops.get(name).copied().flatten()
    }

    pub(crate) fn read(text: &'a str, module: &Module) -> Option<Self> {
        let mut types = module.items.iter().filter_map(|item| {
            if let Item::Data(d) = item {
                Some(*d)
            } else {
                None
            }
        });
        let mut decl = types.next()?;
        if decl.methods.is_empty() || types.next().is_some() {
            return None;
        }
        let tree = &module.tree;
        let mut methods = tree[decl.methods].iter().copied().peekable();
        decl.methods = ast::Run::empty();
        let data = Data::read(text, tree, decl).ok()?;
        let (name, zero, succ) = (data.name, data.empty, data.node);
        if data.fields != 1
            || [name, zero, succ].iter().any(|s| {
                matches!(
                    *s,
                    "Nat" | "Int" | "Bool" | "U64" | "U8" | "F64" | "List" | "Ok"
                )
            })
        {
            return None;
        }
        let mut result = Self {
            name,
            zero,
            succ,
            ops: Default::default(),
        };
        while let Some(item) = methods.next() {
            let (sig, first) = match item {
                M::Expect(_) => continue,
                M::Signature(sig) => {
                    let M::Clause(c) = methods.next()? else {
                        return None;
                    };
                    if c.name.text(text) != sig.name.text(text) {
                        return None;
                    }
                    (Some(sig), c)
                }
                M::Clause(c) => (None, c),
                M::Error(_) => return None,
            };
            let key = first.name.text(text);
            if result.ops.insert(key, None).is_some() {
                return None;
            }
            let mut clauses = vec![first];
            while let Some(M::Clause(c)) =
                methods.next_if(|m| matches!(m,M::Clause(c) if c.name.text(text)==key))
            {
                clauses.push(c);
            }
            let Some(signature) = sig else { continue };
            if !signature.constraints.is_empty() || signature.ty.arrow() != Arrow::Pure {
                continue;
            }
            let Some(op) = classify(text, tree, &clauses, zero, succ, false) else {
                continue;
            };
            let named = |id, t: &str| matches!(tree[id],Type::Named{name,arguments,..} if arguments.is_empty() && name.text(text)==t);
            let ret = signature.ty.result;
            let valid = match (op, &tree[signature.ty.parameters]) {
                (Op::ToNat, [a]) => named(*a, name) && named(ret, "Nat"),
                (Op::FromNat, [a]) => named(*a, "Nat") && named(ret, name),
                (Op::Add | Op::Sub | Op::Mul, [a, b]) => {
                    [*a, *b, ret].iter().all(|&t| named(t, name))
                }
                (Op::Times, [n, a, f]) => {
                    let Type::Function {
                        parameters,
                        result,
                        arrow: Arrow::Pure,
                        ..
                    } = tree[*f]
                    else {
                        return None;
                    };
                    let [x] = tree[parameters] else { return None };
                    let Type::Named { name: v, .. } = tree[*a] else {
                        return None;
                    };
                    let v = v.text(text);
                    v.starts_with(char::is_lowercase)
                        && named(*n, name)
                        && [*a, x, result, ret].iter().all(|&t| named(t, v))
                }
                _ => false,
            };
            if !valid {
                return None;
            }
            result.ops.insert(key, Some(op));
        }
        if result.get("add") != Some(Op::Add) {
            result.ops.retain(|_, op| *op != Some(Op::Mul));
        }
        Some(result)
    }
}
