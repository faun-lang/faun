//! A list of a known short length, held as its elements.
//!
//! A list whose length is one number wherever a program stores it is a
//! record of that many fields. Where every value a parameter, a result or a
//! constructor's field is given is such a list, it becomes one, a row:
//!
//! ```text
//! {data: List(Nat), ..}            {data: Row4(Nat, Nat, Nat, Nat), ..}
//! match drop(data, 1)        =>    match data
//!   nil => 0                         Row4(_, b, _, _) => b
//!   cons(b, _) => b
//! ```
//!
//! A row needs no buffer, count or bounds check, and a target may keep it
//! in registers. A walk over a row, or one that builds a row in a known
//! number of rounds, is written out, since what each round reads is known.
//!
//! [`Slots`] says which places hold rows. They are found by writing every
//! definition out as if each place held the one length seen so far, until
//! nothing changes. A place that is given lists of two lengths, or whose
//! list is read as a whole where a row would have to be built into one
//! again, keeps its list.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{CtorId, ExprId, FnId, Program, TypeId, TypeShape, type_shape};

mod write;

/// The longest list held as a row.
const LONGEST: usize = 16;

pub(crate) fn rows(program: &mut Program) {
    write::Writer::new(program).run();
}

/// Somewhere a value is stored.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Slot {
    Param(FnId, usize),
    Result(FnId),
    Field(CtorId, usize),
    /// A walk called here, written out to build a row.
    Walk(ExprId),
}

/// What a slot is given.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Held {
    /// Nothing seen so far.
    #[default]
    Nothing,
    /// Lists of this length.
    Row(usize),
    List,
}

impl Held {
    const fn or(self, other: Self) -> Self {
        match (self, other) {
            (Self::Nothing, held) | (held, Self::Nothing) => held,
            (Self::Row(a), Self::Row(b)) if a == b => self,
            _ => Self::List,
        }
    }
}

/// What each slot is given, and what it was given before each change, so
/// that what a writing learned can be taken back with it.
#[derive(Default)]
struct Slots {
    held: HashMap<Slot, Held>,
    undo: Vec<(Slot, Held)>,
}

impl Slots {
    fn get(&self, slot: Slot) -> Held {
        self.held.get(&slot).copied().unwrap_or_default()
    }

    fn give(&mut self, slot: Slot, held: Held) -> Held {
        let was = self.get(slot);
        let now = was.or(held);
        if now != was {
            self.undo.push((slot, was));
            self.held.insert(slot, now);
        }
        now
    }

    fn take_back(&mut self, to: usize) {
        for (slot, was) in self.undo.drain(to..).rev() {
            self.held.insert(slot, was);
        }
    }
}

/// A type shaped as a list whose values may be rows.
#[derive(Clone, Copy)]
struct List {
    nil: CtorId,
    cons: CtorId,
    recursive: usize,
}

impl List {
    /// `element` and `rest` as the fields of `cons`.
    const fn fields<T>(&self, element: T, rest: T) -> [T; 2] {
        if self.recursive == 0 {
            [rest, element]
        } else {
            [element, rest]
        }
    }
}

/// The lists of a program that may be rows, by type.
struct Lists(Vec<Option<List>>);

impl Lists {
    fn of(program: &Program) -> Self {
        let crossing = |&id: &FnId| program.function(id).body().is_none() || id == program.entry();
        let mut outside: Vec<TypeId> = Vec::new();
        for id in program.function_ids().filter(crossing) {
            outside.extend_from_slice(program.params(id));
            outside.push(program.function(id).result);
        }
        let outside = held_by(program, outside);
        let list = |ty| match type_shape(program, ty) {
            // A byte string is moved and written out whole.
            TypeShape::Sequence {
                empty: nil,
                push: cons,
                recursive,
                ..
            } if !outside.contains(&ty) => Some(List {
                nil,
                cons,
                recursive,
            }),
            _ => None,
        };
        Self(
            (0..program.types().len())
                .map(|at| list(TypeId::at(at)))
                .collect(),
        )
    }

    fn get(&self, ty: TypeId) -> Option<List> {
        self.0.get(ty.index()).copied().flatten()
    }

    /// The slot of `ctor`'s field `at`, where that holds a list and `ctor`
    /// makes none.
    fn field(&self, program: &Program, ctor: CtorId, at: usize) -> Option<Slot> {
        let list = self.get(program.fields(ctor)[at]).is_some();
        (list && self.get(program.ctor(ctor).owner).is_none()).then_some(Slot::Field(ctor, at))
    }

    /// The slots in values of type `ty`.
    fn slots(&self, program: &Program, ty: TypeId) -> Vec<Slot> {
        let mut slots = Vec::new();
        for ty in held_by(program, vec![ty]) {
            for tag in 0..program.ctors(ty).len() {
                let ctor = program.ctor_at(ty, u32::try_from(tag).expect("a tag fits"));
                let fields = 0..program.fields(ctor).len();
                slots.extend(fields.filter_map(|at| self.field(program, ctor, at)));
            }
        }
        slots
    }
}

/// The types of all that values of the types `waiting` hold, and those.
fn held_by(program: &Program, mut waiting: Vec<TypeId>) -> HashSet<TypeId> {
    let mut held = HashSet::default();
    while let Some(ty) = waiting.pop() {
        if held.insert(ty) {
            for ctor in program.ctors(ty) {
                waiting.extend_from_slice(program.types_of(ctor.fields));
            }
        }
    }
    held
}
