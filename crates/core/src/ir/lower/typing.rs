//! The machine type of each source type held as cells or buffers.
//!
//! A source type whose values are cells is a type of cells, and a sequence
//! type a type of buffers, named by its elements' type, since two sequences
//! of one element are one buffer. Wrappers are read through. Where one slot
//! of a sum held by value carries objects of two types, the two are joined
//! into one: a value read from the slot may be either.
//!
//! Types are numbered as they are met and joined as the slots are laid out,
//! so classes written before a join name a type joined since. [`Typing::finish`]
//! numbers the joined types afresh, and says what each number became.

use super::{Class, peeled};
use crate::ir::{Holds, TypeId};

#[derive(Default)]
pub(super) struct Typing {
    /// The type of each source type met, by the source type it is held as.
    of: Vec<Option<TypeId>>,
    /// Each type is joined to its parent's; a root is its own parent.
    parent: Vec<usize>,
    declared: Vec<Declared>,
}

/// A type as the machine program declares it.
#[derive(Clone)]
pub(super) struct Declared {
    pub name: String,
    pub holds: Holds,
}

/// The types once joined: what each type numbered so far became, and the
/// types to declare, in order.
pub(super) struct Finished {
    became: Vec<TypeId>,
    pub declared: Vec<Declared>,
}

impl Finished {
    /// `class` with the type it names numbered as the program declares it.
    pub(super) fn class(&self, class: Class) -> Class {
        match class {
            Class::Cell(ty) => Class::Cell(self.became[ty.index()]),
            Class::Buffer(ty) => Class::Buffer(self.became[ty.index()]),
            class => class,
        }
    }
}

impl Typing {
    pub(super) fn new(program: &barb::Program) -> Self {
        Self {
            of: vec![None; program.types().len() * 2],
            ..Self::default()
        }
    }

    /// The type of the cells source type `ty` is held as.
    pub(super) fn cells(&mut self, program: &barb::Program, ty: barb::TypeId) -> TypeId {
        let held = peeled(program, ty).unwrap_or(ty);
        self.of_source(program, held, Holds::Cells)
    }

    /// The type of the buffers a sequence of `element` is held as.
    pub(super) fn elements(&mut self, program: &barb::Program, element: barb::TypeId) -> TypeId {
        let held = peeled(program, element).unwrap_or(element);
        self.of_source(program, held, Holds::Elements)
    }

    fn of_source(&mut self, program: &barb::Program, held: barb::TypeId, holds: Holds) -> TypeId {
        // A type of cells and a type of buffers of its values are two types.
        let at = match holds {
            Holds::Cells => held.index() * 2,
            Holds::Elements => held.index() * 2 + 1,
        };
        if let Some(ty) = self.of[at] {
            return ty;
        }
        let name = program.name(program.type_(held).name);
        let name = match holds {
            Holds::Cells => name.to_owned(),
            Holds::Elements => format!("List({name})"),
        };
        let ty = TypeId::at(self.declared.len());
        self.parent.push(ty.index());
        self.declared.push(Declared { name, holds });
        self.of[at] = Some(ty);
        ty
    }

    /// Say that a slot carries objects of both `a` and `b`'s types.
    pub(super) fn join(&mut self, a: Class, b: Class) {
        let (Some(a), Some(b)) = (a.object_type(), b.object_type()) else {
            unreachable!("only objects are joined");
        };
        let (a, b) = (self.root(a.index()), self.root(b.index()));
        if a != b {
            let (first, second) = (a.min(b), a.max(b));
            self.parent[second] = first;
        }
    }

    fn root(&mut self, mut at: usize) -> usize {
        while self.parent[at] != at {
            self.parent[at] = self.parent[self.parent[at]];
            at = self.parent[at];
        }
        at
    }

    /// Number each joined type once, in the order its first member was met,
    /// named for its members.
    pub(super) fn finish(mut self) -> Finished {
        let mut became = Vec::with_capacity(self.declared.len());
        let mut declared: Vec<Declared> = Vec::new();
        let mut numbered = vec![None; self.declared.len()];
        for at in 0..self.declared.len() {
            let root = self.root(at);
            let ty = *numbered[root].get_or_insert_with(|| {
                declared.push(self.declared[root].clone());
                TypeId::at(declared.len() - 1)
            });
            if root != at {
                let name = &mut declared[ty.index()].name;
                name.push_str(" | ");
                name.push_str(&self.declared[at].name);
            }
            became.push(ty);
        }
        Finished { became, declared }
    }
}
