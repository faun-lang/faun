//! The list operations that machine IR implements directly on a list's memory:
//! recognizing the functions that compute them, and writing those functions
//! where a program has none.

mod definition;
#[cfg(test)]
pub(crate) mod fixture;
mod read;
#[cfg(test)]
mod tests;
mod write;

pub(super) use definition::{APPEND, DROP, PREPEND, REPLACE, TAKE};
pub(super) use write::{find_or_write, find_or_write_length, write_appends};

use super::recognised::Recognised;
use super::{Atom, CtorId, FnId, Local, Program, SequenceOperation, TypeId, TypeShape, type_shape};
use definition::{Definition, Kind, Term};

/// The list operation that `id` computes. `arithmetic` has the functions that
/// compute `+`, because a function that returns a list's length may count with
/// one.
pub(super) fn recognise(
    program: &Program,
    arithmetic: &Recognised,
    id: FnId,
) -> Option<SequenceOperation> {
    if super::arithmetic::is_length(program, id, arithmetic) {
        return Some(SequenceOperation::Length);
    }
    read::find(program, id, &definition::OPERATIONS)?.operation
}

/// The type that `program` counts the elements of a list with: the result of its
/// length function, or its first type of natural numbers if it has none.
pub(super) fn count_type(
    program: &Program,
    recognised: &Recognised,
    list: TypeId,
) -> Option<TypeId> {
    let length = recognised.sequence_over(program, SequenceOperation::Length, &[list]);
    let mut types = (0..program.types().len()).map(TypeId::at);
    length
        .map(|length| program.function(length).result)
        .or_else(|| types.find(|&ty| matches!(type_shape(program, ty), TypeShape::Natural { .. })))
}

#[derive(Clone, Copy)]
pub(super) struct SequenceConstructors {
    pub(super) empty: CtorId,
    pub(super) push: CtorId,
    pub(super) recursive: usize,
}

pub(super) fn sequence(program: &Program, ty: TypeId) -> Option<SequenceConstructors> {
    match type_shape(program, ty) {
        TypeShape::Sequence {
            empty,
            push,
            recursive,
            ..
        } => Some(SequenceConstructors {
            empty,
            push,
            recursive,
        }),
        _ => None,
    }
}

/// The types that a list operation is over, and their constructors.
#[derive(Clone, Copy)]
struct Types {
    list_type: TypeId,
    list: SequenceConstructors,
    element: TypeId,
    count: Option<Count>,
}

#[derive(Clone, Copy)]
struct Count {
    ty: TypeId,
    zero: CtorId,
    succ: CtorId,
}

impl Types {
    /// The types of an operation with these parameters, if the first is a list.
    fn over(program: &Program, params: &[TypeId]) -> Option<Self> {
        let list_type = *params.first()?;
        let list = sequence(program, list_type)?;
        let count = params.get(1).and_then(|&ty| match type_shape(program, ty) {
            TypeShape::Natural {
                empty: zero,
                push: succ,
                ..
            } => Some(Count { ty, zero, succ }),
            _ => None,
        });
        Some(Self {
            list_type,
            list,
            element: program.fields(list.push)[1 - list.recursive],
            count,
        })
    }

    /// The type of each parameter of `definition`, or `None` where it takes a
    /// count and these types have none.
    fn params(self, definition: &Definition) -> impl Iterator<Item = Option<TypeId>> {
        definition.params.iter().map(move |kind| match kind {
            Kind::List => Some(self.list_type),
            Kind::Element => Some(self.element),
            Kind::Count => self.count.map(|count| count.ty),
        })
    }
}

/// Which locals the terms of a definition are, at one place in its code.
#[derive(Clone, Copy)]
struct Scope {
    /// How many locals there are.
    locals: usize,
    /// The first of the two fields of the list's first cell.
    cell: Option<usize>,
    fewer: Option<usize>,
    /// Whether the code only runs if the list is empty.
    list_is_empty: bool,
}

impl Scope {
    const fn of(params: usize) -> Self {
        Self {
            locals: params,
            cell: None,
            fewer: None,
            list_is_empty: false,
        }
    }

    const fn in_empty(self) -> Self {
        Self {
            list_is_empty: true,
            ..self
        }
    }

    const fn in_push(self) -> Self {
        Self {
            locals: self.locals + 2,
            cell: Some(self.locals),
            ..self
        }
    }

    const fn in_succ(self) -> Self {
        Self {
            locals: self.locals + 1,
            fewer: Some(self.locals),
            ..self
        }
    }

    /// The local that holds `term`, or `None` if the code has to compute it.
    fn local(self, list: SequenceConstructors, term: &Term) -> Option<Atom> {
        let at = match term {
            Term::Parameter(at) => *at,
            Term::Element => self.cell? + 1 - list.recursive,
            Term::Rest => self.cell? + list.recursive,
            Term::Fewer => self.fewer?,
            _ => return None,
        };
        Some(Atom(Local::at(at)))
    }
}
