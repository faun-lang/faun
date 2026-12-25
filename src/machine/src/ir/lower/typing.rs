//! Assigns a machine type to each source type that is stored as cells or
//! buffers.
//!
//! A source type stored as cells gets a type of cells. A sequence type gets a
//! type of buffers, which is identified by its element type, since two
//! sequence types with the same elements use the same buffers. Wrapper types
//! are replaced by the type they wrap.
//!
//! If a sum is held by value, one of its slots may hold objects of two types.
//! The slot then gets a slot type with both as members, because a value read
//! from it can be either.

use super::{Class, peeled};
use crate::ir::{Holds, TypeId};

#[derive(Default)]
pub(super) struct Typing {
    /// Two entries for each source type, one for cells and one for buffers of
    /// its values.
    of: Vec<Option<TypeId>>,
    pub(super) declared: Vec<Declared>,
}

#[derive(Clone)]
pub(super) enum Declared {
    Built { name: String, holds: Holds },
    Slot { members: Vec<TypeId> },
}

impl Typing {
    pub(super) fn new(program: &barb::Program) -> Self {
        Self {
            of: vec![None; program.types().len() * 2],
            declared: Vec::new(),
        }
    }

    /// Returns the type of the cells that store values of `ty`.
    pub(super) fn cells(&mut self, program: &barb::Program, ty: barb::TypeId) -> TypeId {
        let held = peeled(program, ty).unwrap_or(ty);
        self.of_source(program, held, Holds::Cells)
    }

    /// Returns the type of the buffers that store a sequence of `element`.
    pub(super) fn elements(
        &mut self,
        program: &barb::Program,
        element: barb::TypeId,
    ) -> (TypeId, crate::ir::ListForm) {
        let held = peeled(program, element).unwrap_or(element);
        let form = crate::ir::ListForm::Slice;
        (self.of_source(program, held, Holds::Elements(form)), form)
    }

    fn of_source(&mut self, program: &barb::Program, held: barb::TypeId, holds: Holds) -> TypeId {
        // Cells of a type and buffers of its values have separate types.
        let at = match holds {
            Holds::Cells => held.index() * 2,
            Holds::Elements(_) => held.index() * 2 + 1,
        };
        if let Some(ty) = self.of[at] {
            return ty;
        }
        let name = program.name(program.type_(held).name);
        let name = match holds {
            Holds::Cells => name.to_owned(),
            Holds::Elements(_) => format!("List({name})"),
        };
        let ty = TypeId::at(self.declared.len());
        self.declared.push(Declared::Built { name, holds });
        self.of[at] = Some(ty);
        ty
    }

    /// Returns the class of a slot that holds objects of the `carried`
    /// classes, which are all cells or all buffers. If they have different
    /// types, it is the class of a slot type with those types as members.
    pub(super) fn slot(&mut self, carried: &[Class]) -> Class {
        let mut members: Vec<TypeId> = Vec::new();
        for class in carried {
            let ty = class.object_type().expect("a slot carries objects");
            match &self.declared[ty.index()] {
                Declared::Slot { members: inner } => members.extend(inner),
                Declared::Built { .. } => members.push(ty),
            }
        }
        members.sort_unstable();
        members.dedup();
        let ty = match *members {
            [only] => only,
            _ => self.slot_type(members),
        };
        match carried[0] {
            Class::Cell(_) => Class::Cell(ty),
            _ => Class::Buffer(ty),
        }
    }

    fn slot_type(&mut self, members: Vec<TypeId>) -> TypeId {
        let existing = self.declared.iter().position(
            |declared| matches!(declared, Declared::Slot { members: other } if *other == members),
        );
        let at = existing.unwrap_or_else(|| {
            self.declared.push(Declared::Slot { members });
            self.declared.len() - 1
        });
        TypeId::at(at)
    }
}
