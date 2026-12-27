//! One recursive sum type with a nullary tag and a payload tag.

use super::{Arg, DATA, Expr, File, Frame, Front, INT, Item, Pattern, Result, ast};

#[derive(Clone, Copy)]
pub(super) struct Data<'a> {
    file: usize,
    pub(super) name: &'a str,
    pub(super) empty: &'a str,
    pub(super) node: &'a str,
    pub(super) mask: u8,
    pub(super) fields: u8,
}

impl<'a> Data<'a> {
    pub(super) fn read(file: &'a File, index: usize, decl: ast::DataDecl) -> Result<Self> {
        let tree = &file.ast.tree;
        let text = &file.source;
        let name = decl.name.text(text);
        let [mut empty, mut node] = tree[decl.constructors()] else {
            return Err("expected a type with two constructors".into());
        };
        if node.fields.is_empty() {
            std::mem::swap(&mut empty, &mut node);
        }
        if !decl.params.is_empty()
            || !decl.methods.is_empty()
            || !empty.fields.is_empty()
            || !(1..=3).contains(&node.fields.len())
            || matches!(name, "Bool" | "Nat" | "Int" | "List")
        {
            return Err("expected one empty constructor and one with 1 to 3 fields".into());
        }
        let mask = Self::mask(file, name, &tree[node.fields])?;
        let fields = u8::try_from(node.fields.len()).unwrap();
        let empty = empty.name.text(text);
        let node = node.name.text(text);
        if mask == 0
            || empty == node
            || [empty, node].iter().any(|s| matches!(*s, "True" | "False"))
        {
            return Err("expected distinct tags of a recursive type".into());
        }
        Ok(Self {
            file: index,
            name,
            empty,
            node,
            mask,
            fields,
        })
    }

    fn mask(file: &File, name: &str, fields: &[ast::TypeId]) -> Result<u8> {
        let mut mask = 0;
        for (i, &field) in fields.iter().enumerate() {
            let ast::Type::Named {
                name: ty,
                arguments,
                ..
            } = file.ast.tree[field]
            else {
                return Err("expected a named field type".into());
            };
            let ty = ty.text(&file.source);
            if !arguments.is_empty() || (ty != name && !matches!(ty, "Nat" | "Int")) {
                return Err(format!("unsupported field type {ty}"));
            }
            if ty == name {
                mask |= 1 << i;
            }
        }
        Ok(mask)
    }

    pub(super) const fn field(self, index: usize) -> usize {
        if self.mask & (1 << index) == 0 {
            INT
        } else {
            DATA
        }
    }
}

impl<'a> Front<'a, '_> {
    pub(super) fn local_data(&self, file: usize) -> Option<Data<'a>> {
        self.data.filter(|d| d.file == file)
    }

    pub(super) fn owned(&mut self, id: usize) -> Result<u64> {
        if self.data.is_none() {
            return Ok(0);
        }
        let mut owned = 0;
        let mut index = 0;
        for &arg in &self.instances[id].args {
            if let Arg::Data(ty) = arg {
                let ty = self.types.root(ty);
                if index >= 64 || ty > DATA {
                    return Err("expected up to 64 parameters with known types".into());
                }
                if ty == DATA {
                    owned |= 1 << index;
                }
                index += 1;
            }
        }
        Ok(owned)
    }

    fn check_match(&mut self, id: usize) -> Result<()> {
        let instance = &self.instances[id];
        let Some(&Arg::Data(ty)) = instance.args.first() else {
            return Err("expected a recursive first parameter".into());
        };
        self.types.unify(ty, DATA)?;
        for &arg in &instance.args[1..] {
            if let Arg::Data(t) = arg
                && self.types.root(t) > super::BOOL
            {
                return Err("expected scalar arguments after the case pattern".into());
            }
        }
        Ok(())
    }

    pub(super) fn clauses(
        &mut self,
        m: usize,
        i: usize,
        id: usize,
        first: ast::Clause,
    ) -> Result<(Vec<&'a str>, usize)> {
        let file = &self.files[m];
        let mut params = Vec::with_capacity(first.patterns.len());
        let name = first.name.text(&file.source);
        if let Some(Item::Clause(second)) = file.ast.items.get(i + 1)
            && second.name.text(&file.source) == name
        {
            self.check_match(id)?;
            let data = self.local_data(m).ok_or("expected one function clause")?;
            let mut arms = [None, None];
            for clause in [first, *second] {
                if clause.patterns.len() != first.patterns.len() {
                    return Err("clauses differ in arity".into());
                }
                params.clear();
                let node = data.pattern(file, clause, &mut params, &arms)?;
                let slot = &mut arms[usize::from(node)];
                if slot.is_some() {
                    return Err("repeated constructor pattern".into());
                }
                *slot = Some(self.clause(m, id, clause, &params)?);
            }
            params.truncate(first.patterns.len());
            let value = self.add(Expr::Case {
                empty: arms[0].unwrap(),
                node: arms[1].unwrap(),
                mask: data.mask,
                fields: data.fields,
            });
            return Ok((params, value));
        }
        file.parameters(&file.ast.tree[first.patterns], &mut params)?;
        let value = self.clause(m, id, first, &params)?;
        Ok((params, value))
    }

    fn clause(
        &mut self,
        m: usize,
        id: usize,
        clause: ast::Clause,
        params: &[&'a str],
    ) -> Result<usize> {
        let frame = Frame {
            file: m,
            params,
            element: None,
            instance: id,
        };
        self.body(&frame, clause.results, self.instances[id].result)
    }
}

impl<'a> Data<'a> {
    fn pattern(
        self,
        file: &'a File,
        clause: ast::Clause,
        params: &mut Vec<&'a str>,
        arms: &[Option<usize>; 2],
    ) -> Result<bool> {
        let tree = &file.ast.tree;
        let (&tag, rest) = tree[clause.patterns]
            .split_first()
            .ok_or("missing match parameter")?;
        params.push("");
        file.parameters(rest, params)?;
        // Field bindings follow the source parameters and never become arguments.
        match tree[tree.bare_pattern(tag)] {
            Pattern::Constructor {
                qualifier: None,
                name,
                fields,
                ..
            } => {
                let name = name.text(&file.source);
                if name == self.node && fields.len() == usize::from(self.fields) {
                    file.parameters(&tree[fields], params)?;
                    Ok(true)
                } else if name == self.empty && fields.is_empty() {
                    Ok(false)
                } else {
                    Err(format!("invalid pattern {name}"))
                }
            }
            Pattern::Wild(_) if *arms != [None, None] => Ok(arms[0].is_some()),
            _ => Err("expected exhaustive constructor patterns".into()),
        }
    }
}
