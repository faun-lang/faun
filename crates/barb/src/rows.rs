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

use std::rc::Rc;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::program::FunctionBody;
use super::{CtorId, Expr, ExprId, FnId, Program, TypeId, TypeShape, constructor, type_shape};

mod write;

/// The longest list held as a row.
const LONGEST: usize = 16;

/// The most words a row takes, so that a row in a record leaves it passed
/// by value.
const WORDS: usize = 32;

/// The words a list takes: its buffer, its start and its length.
const LIST_WORDS: usize = 3;

pub(crate) fn rows(program: &mut Program) {
    let Some(lists) = Lists::of(program) else {
        return;
    };
    let entry = program.entry();
    let reached = super::sweep::reached(program, entry).functions;
    let involved: Vec<FnId> = program
        .function_ids()
        .filter(|&id| reached[id.index()] && lists.involve(program, id))
        .collect();
    if involved.is_empty() {
        return;
    }
    let mut writer = write::Writer::new(program, lists);
    writer.enter(&reached, &involved);
    writer.settle(&involved);
    let changed = writer.finish(&involved);
    super::normalize::resimplify(program, &changed);
}

/// Somewhere a value is stored.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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
    fn or(self, other: Self) -> Self {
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
    element: TypeId,
    /// The longest row of it.
    longest: usize,
}

impl List {
    /// The field of `cons` an element is in.
    const fn at(&self) -> usize {
        1 - self.recursive
    }
}

/// The lists of a program that may be rows, and the slots each type's
/// values hold them in.
struct Lists {
    /// By type.
    lists: Vec<Option<List>>,
    /// By type: the fields holding lists that a value of it reaches.
    reaches: Vec<Rc<[Slot]>>,
}

impl Lists {
    fn of(program: &Program) -> Option<Self> {
        let count = program.types().len();
        let outside = outside(program);
        let lists: Vec<Option<List>> = (0..count)
            .map(|at| {
                let TypeShape::Sequence {
                    empty,
                    push,
                    recursive,
                    element,
                } = type_shape(program, TypeId::at(at))
                else {
                    return None;
                };
                // A byte string is moved and written out whole.
                if outside[at] {
                    return None;
                }
                let longest =
                    (WORDS / words(program, element, &mut Vec::new()).max(1)).min(LONGEST);
                (longest > 0).then_some(List {
                    nil: empty,
                    cons: push,
                    recursive,
                    element,
                    longest,
                })
            })
            .collect();
        if lists.iter().all(Option::is_none) {
            return None;
        }
        let reaches = (0..count)
            .map(|at| reaches(program, &lists, TypeId::at(at)))
            .collect();
        Some(Self { lists, reaches })
    }

    fn get(&self, ty: TypeId) -> Option<List> {
        self.lists.get(ty.index()).copied().flatten()
    }

    /// The list `ctor`'s field `at` holds, where that is not the rest of
    /// one it is an element of.
    fn field(&self, program: &Program, ctor: CtorId, at: usize) -> Option<List> {
        let ty = program.fields(ctor)[at];
        (ty != program.ctor(ctor).owner)
            .then(|| self.get(ty))
            .flatten()
    }

    /// Whether `id` stores a list that may be a row, or reads one.
    fn involve(&self, program: &Program, id: FnId) -> bool {
        let Some(body) = program.function(id).body() else {
            return false;
        };
        let signature = |id: FnId| {
            program
                .params(id)
                .iter()
                .chain([&program.function(id).result])
                .any(|&ty| self.get(ty).is_some())
        };
        let holds = |ctor: CtorId| {
            self.get(program.ctor(ctor).owner).is_some()
                || (0..program.fields(ctor).len()).any(|at| self.field(program, ctor, at).is_some())
        };
        signature(id)
            || super::walk::within(program, body).any(|expr| match program.expr(expr) {
                Expr::Atom(_) => false,
                Expr::Static(value) => {
                    let ty = program.constant(value).owner();
                    self.get(ty).is_some() || !self.reaches[ty.index()].is_empty()
                }
                Expr::Con(ctor, _) => holds(ctor),
                Expr::Call(callee, _) => signature(callee),
                Expr::Match(_, arms) => program.arms(arms).iter().any(|arm| holds(arm.ctor)),
            })
    }
}

/// The types whose values cross the program's boundary, and all they hold.
fn outside(program: &Program) -> Vec<bool> {
    let mut outside = vec![false; program.types().len()];
    let mut waiting: Vec<TypeId> = program
        .function_ids()
        .filter(|&id| program.function(id).body().is_none() || id == program.entry())
        .flat_map(|id| {
            let result = program.function(id).result;
            program.params(id).iter().copied().chain([result])
        })
        .collect();
    while let Some(ty) = waiting.pop() {
        if !std::mem::replace(&mut outside[ty.index()], true) {
            for ctor in program.ctors(ty) {
                waiting.extend_from_slice(program.types_of(ctor.fields));
            }
        }
    }
    outside
}

/// About how many words a value of `ty` takes held by value.
fn words(program: &Program, ty: TypeId, within: &mut Vec<TypeId>) -> usize {
    if within.contains(&ty) {
        return 1;
    }
    within.push(ty);
    let words = match type_shape(program, ty) {
        TypeShape::Uninhabited | TypeShape::Unit { .. } => 0,
        TypeShape::Natural { .. } | TypeShape::Enumeration | TypeShape::Spine { .. } => 1,
        TypeShape::Sequence { .. } => LIST_WORDS,
        TypeShape::Wrapper { .. } | TypeShape::Product { .. } | TypeShape::Sum => {
            let ctors = program.ctors(ty);
            let widest = ctors
                .iter()
                .map(|ctor| {
                    let fields = program.types_of(ctor.fields).iter();
                    fields.map(|&field| words(program, field, within)).sum()
                })
                .max()
                .unwrap_or(0);
            widest + usize::from(ctors.len() > 1)
        }
    };
    within.pop();
    words
}

fn reaches(program: &Program, lists: &[Option<List>], ty: TypeId) -> Rc<[Slot]> {
    let mut seen = HashSet::default();
    let mut waiting = vec![ty];
    let mut slots = Vec::new();
    while let Some(ty) = waiting.pop() {
        if !seen.insert(ty) {
            continue;
        }
        for tag in 0..program.ctors(ty).len() {
            let ctor = program.ctor_at(ty, u32::try_from(tag).expect("a tag fits"));
            for (at, &field) in program.fields(ctor).iter().enumerate() {
                if field != ty && lists[field.index()].is_some() {
                    slots.push(Slot::Field(ctor, at));
                }
                waiting.push(field);
            }
        }
    }
    slots.into()
}

/// The types of rows, each named by the list it stands for and its length.
#[derive(Default)]
struct RowTypes {
    rows: HashMap<(TypeId, usize), CtorId>,
}

impl RowTypes {
    fn ctor(&mut self, program: &mut Program, (list, of): (TypeId, List), len: usize) -> CtorId {
        *self.rows.entry((list, len)).or_insert_with(|| {
            let name = format!("{}#{len}", program.name(program.type_(list).name));
            let row = program.declare_inline_type(&name);
            program.define_type(row, &[constructor("Row", &vec![of.element; len])]);
            program.ctor_at(row, 0)
        })
    }
}
