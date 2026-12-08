//! Which list types the program replaces an element of, found once, before
//! the optimizer writes replaces of its own.
//!
//! Enter through [`mark`]. A replace is a call to a definition recognized as
//! [`SequenceOperation::Replace`], whatever it is called, so `put`, `swap`
//! once [`swaps`](super::swap::swaps) has run, and anything calling either
//! are all found. What is found is kept on each type: a copy of a type keeps
//! it, and a type made afterwards is [`Replaced::Unexamined`]. It is never
//! found again, so a pass that deletes the last replace changes nothing.

use super::SequenceOperation;
use super::index::BitSet;
use super::model::{Expr, FnId, Symbol, TypeId};
use super::program::Program;
use super::walk::within;

/// Whether the program as written replaces an element of a type.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Replaced {
    /// The type was made after the program's replaces were found.
    #[default]
    Unexamined,
    Never,
    /// `caller` is the first definition found calling `through`, a
    /// definition recognized as a replace of the type's elements.
    By {
        caller: Symbol,
        through: Symbol,
    },
}

/// Record on every type of `program` whether a definition replaces an
/// element of it.
pub(crate) fn mark(program: &mut Program) {
    program.recognised();
    let mut found = vec![Replaced::Never; program.types().len()];
    for call in replaces(program) {
        let list = &mut found[call.list.index()];
        if *list == Replaced::Never {
            *list = Replaced::By {
                caller: program.function(call.caller).name,
                through: program.function(call.through).name,
            };
        }
    }
    for (ty, replaced) in program.types.iter_mut().zip(found) {
        ty.replaced = replaced;
    }
}

/// A call to a replace, in the order the definitions and their bodies are
/// written.
pub(super) struct ReplaceCall {
    pub(super) caller: FnId,
    pub(super) through: FnId,
    pub(super) list: TypeId,
}

/// Every call to a definition recognized as a replace, but a replace's call
/// to itself.
pub(super) fn replaces(program: &Program) -> Vec<ReplaceCall> {
    let recognised = program.recognition();
    let is_replace =
        |id: FnId| recognised.sequences[id.index()] == Some(SequenceOperation::Replace);
    let mut calls = Vec::new();
    for caller in program.function_ids() {
        let Some(body) = program.function(caller).body() else {
            continue;
        };
        if is_replace(caller) {
            continue;
        }
        for expr in within(program, body) {
            if let Expr::Call(through, _) = program.expr(expr)
                && is_replace(through)
            {
                let list = program.params(through)[0];
                calls.push(ReplaceCall {
                    caller,
                    through,
                    list,
                });
            }
        }
    }
    calls
}

/// The list types laid out as one block of elements and a buffer of
/// offsets, which nothing may replace an element of.
#[derive(Clone, Debug)]
pub(crate) struct DenseLists(Option<BitSet<TypeId>>);

impl DenseLists {
    /// No list is laid out densely.
    pub(crate) const fn none() -> Self {
        Self(None)
    }

    #[cfg(test)]
    pub(crate) fn of(program: &Program, types: &[TypeId]) -> Self {
        let mut dense = BitSet::new(program.types().len());
        for &ty in types {
            dense.insert(ty);
        }
        Self(Some(dense))
    }

    pub(super) const fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    pub(super) fn contains(&self, ty: TypeId) -> bool {
        self.0.as_ref().is_some_and(|dense| dense.contains(ty))
    }
}
