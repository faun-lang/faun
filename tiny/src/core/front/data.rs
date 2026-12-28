//! One recursive sum type with a nullary tag and a payload tag.

use super::{DATA, INT, NAT};
use crate::check::Ty;
use crate::standard::ty;
use faun_syntax::ast;
type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Copy)]
pub(crate) struct Data<'a> {
    pub(crate) name: &'a str,
    pub(crate) empty: &'a str,
    pub(crate) node: &'a str,
    pub(crate) mask: u8,
    naturals: u8,
    pub(crate) fields: u8,
}

impl<'a> Data<'a> {
    pub(crate) fn read(text: &'a str, tree: &ast::Tree, decl: ast::DataDecl) -> Result<Self> {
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
            || matches!(name, ty::BOOL | ty::NAT | ty::INT | ty::LIST)
        {
            return Err("expected one empty constructor and one with 1 to 3 fields".into());
        }
        let (mask, naturals) = Self::masks(text, tree, name, &tree[node.fields])?;
        let fields = u8::try_from(node.fields.len()).unwrap();
        let empty = empty.name.text(text);
        let node = node.name.text(text);
        if mask == 0
            || empty == node
            || [empty, node]
                .iter()
                .any(|s| matches!(*s, ty::TRUE | ty::FALSE))
        {
            return Err("expected distinct tags of a recursive type".into());
        }
        Ok(Self {
            name,
            empty,
            node,
            mask,
            naturals,
            fields,
        })
    }

    // The recursive fields and the naturals, as one bit each.
    fn masks(
        text: &str,
        tree: &ast::Tree,
        name: &str,
        fields: &[ast::TypeId],
    ) -> Result<(u8, u8)> {
        let (mut mask, mut naturals) = (0, 0);
        for (i, &field) in fields.iter().enumerate() {
            let ast::Type::Named {
                name: ty,
                arguments,
                ..
            } = tree[field]
            else {
                return Err("expected a named field type".into());
            };
            let ty = ty.text(text);
            if !arguments.is_empty() || (ty != name && !matches!(ty, ty::NAT | ty::INT)) {
                return Err(format!("unsupported field type {ty}"));
            }
            if ty == name {
                mask |= 1 << i;
            } else if ty == ty::NAT {
                naturals |= 1 << i;
            }
        }
        Ok((mask, naturals))
    }

    pub(crate) const fn field(self, index: usize) -> Ty {
        if self.mask >> index & 1 != 0 {
            DATA
        } else if self.naturals >> index & 1 != 0 {
            NAT
        } else {
            INT
        }
    }
}
