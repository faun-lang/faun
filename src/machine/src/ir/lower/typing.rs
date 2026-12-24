//! The machine type of each source type held as cells or buffers.
//!
//! A source type whose values are cells is a type of cells, and a sequence
//! type a type of buffers, named by its elements' type, since two sequences
//! of one element are one buffer. Wrappers are read through. Where one slot
//! of a sum held by value carries objects of two types, the slot has a type
//! of its own, whose members they are: a value read from the slot may be
//! either, and every other value keeps its own type.

use super::{Class, peeled};
use crate::ir::{Holds, TypeId};

#[derive(Default)]
pub(super) struct Typing {
    /// The type of each source type met, by the source type it is held as.
    of: Vec<Option<TypeId>>,
    pub(super) declared: Vec<Declared>,
}

/// A type as the machine program declares it.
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

    /// The type of the cells source type `ty` is held as.
    pub(super) fn cells(&mut self, program: &barb::Program, ty: barb::TypeId) -> TypeId {
        let held = peeled(program, ty).unwrap_or(ty);
        self.of_source(program, held, Holds::Cells)
    }

    /// The type of the buffers a sequence of `element` is held as.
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
        // A type of cells and a type of buffers of its values are two types.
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

    /// The class of a slot carrying objects of each of `carried`, all cells
    /// or all buffers: theirs where they are of one type, and otherwise of
    /// the slot type whose members their types are.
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
