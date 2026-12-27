//! A signature constrains the same result slot seen by recursive calls.
//! Check it before entering the body, including the known callback targets.

use super::{Arg, BOOL, DATA, File, Front, INT, Item, Result, ast};
use ast::{Arrow, SignatureDecl, Type};

impl File {
    fn scalar(&self, ty: ast::TypeId, data: Option<&str>) -> Result<usize> {
        let Type::Named {
            name, arguments, ..
        } = self.ast.tree[ty]
        else {
            return Err("expected a named type".into());
        };
        let name = name.text(&self.source);
        match (name, arguments.is_empty()) {
            ("Int" | "Nat", true) => Ok(INT),
            ("Bool", true) => Ok(BOOL),
            (n, true) if data == Some(n) => Ok(DATA),
            _ => Err(format!("unsupported type {name}")),
        }
    }

    pub(super) fn signature(&self, i: usize, sig: SignatureDecl) -> Result<()> {
        let name = sig.name.text(&self.source);
        let Some(Item::Clause(c)) = self.ast.items.get(i + 1) else {
            return Err(format!("missing definition of {name}"));
        };
        if c.name.text(&self.source) != name || sig.ty.parameters.len() != c.patterns.len() {
            return Err(format!("signature does not match definition of {name}"));
        }
        if name.ends_with('!') || !sig.constraints.is_empty() || sig.ty.arrow() != Arrow::Pure {
            return Err(format!(
                "expected a pure unconstrained signature for {name}"
            ));
        }
        Ok(())
    }
}

impl Front<'_, '_> {
    pub(super) fn constrain(&mut self, m: usize, i: usize, id: usize) -> Result<()> {
        let file = &self.files[m];
        let Some(Item::Signature(sig)) = file.ast.items[..i].last() else {
            return Ok(());
        };
        let tree = &file.ast.tree;
        let data = self.local_data(m);
        let scalar = |ty| file.scalar(ty, data.map(|d| d.name));
        self.types
            .unify(self.instances[id].result, scalar(sig.ty.result)?)?;
        for (p, &ty) in tree[sig.ty.parameters].iter().enumerate() {
            match (self.instances[id].args[p], tree[ty]) {
                (Arg::Data(t), _) => self.types.unify(t, scalar(ty)?)?,
                (
                    Arg::Callback(def),
                    Type::Function {
                        parameters,
                        result,
                        arrow: Arrow::Pure,
                        ..
                    },
                ) => {
                    let args = tree[parameters]
                        .iter()
                        .map(|&t| scalar(t).map(Arg::Data))
                        .collect::<Result<_>>()?;
                    let (_, actual) = self.instance(def, args)?;
                    self.types.unify(actual, scalar(result)?)?;
                }
                _ => return Err("expected a pure callback signature".into()),
            }
        }
        Ok(())
    }
}
