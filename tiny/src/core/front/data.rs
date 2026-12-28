//! One recursive sum type with a nullary tag and a payload tag.

use super::{DATA, INT};
use crate::check::Ty;
use crate::standard::ty;
use faun_syntax::ast;

#[derive(Clone, Copy)]
pub(crate) struct Data<'a> {
    pub(crate) name: &'a str,
    pub(crate) empty: &'a str,
    pub(crate) node: &'a str,
    pub(crate) mask: u8,
    pub(crate) fields: u8,
}

impl<'a> Data<'a> {
    pub(crate) fn read(text: &'a str, tree: &ast::Tree, decl: ast::DataDecl) -> Option<Self> {
        let name = decl.name.text(text);
        let [mut empty, mut node] = tree[decl.constructors()] else {
            return None;
        };
        if node.fields.is_empty() {
            std::mem::swap(&mut empty, &mut node);
        }
        let fields = &tree[node.fields];
        let node = node.name.text(text);
        if !decl.params.is_empty()
            || !empty.fields.is_empty()
            || !(1..=3).contains(&fields.len())
            || matches!(name, ty::BOOL | ty::NAT | ty::INT | ty::LIST)
        {
            return None;
        }
        let empty = empty.name.text(text);
        let mut mask = 0;
        for (i, &field) in fields.iter().enumerate() {
            let (ty, arguments) = crate::index::named(text, tree[field])?;
            arguments.is_empty().then_some(())?;
            match ty {
                t if t == name => mask |= 1 << i,
                ty::INT | ty::NAT => (),
                _ => return None,
            }
        }
        let reserved = |tag| matches!(tag, ty::TRUE | ty::FALSE);
        (mask != 0 && empty != node && !reserved(empty) && !reserved(node)).then_some(Self {
            name,
            empty,
            node,
            mask,
            fields: fields.len().try_into().ok()?,
        })
    }

    pub(crate) const fn field(self, index: usize) -> Ty {
        if self.mask & (1 << index) == 0 {
            INT
        } else {
            DATA
        }
    }
}
