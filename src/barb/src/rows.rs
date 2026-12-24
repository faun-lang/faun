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

use super::{CtorId, Expr, ExprId, FnId, Program, TypeId, TypeShape, constructor, type_shape};

mod write;

/// The longest list held as a row.
const LONGEST: usize = 16;

/// The most words a row takes, so that a row in a record leaves it passed
/// by value.
const WORDS: usize = 32;

pub(crate) fn rows(program: &mut Program) {
    if let Some(lists) = Lists::of(program) {
        let changed = write::Writer::new(program, lists).run();
        super::normalize::resimplify(program, &changed);
    }
}

/// The types of rows, and of records that hold one.
pub(crate) fn holding(program: &Program) -> HashSet<TypeId> {
    let mut holding: HashSet<TypeId> = program.rows.iter().copied().collect();
    let mut found = holding.len();
    while std::mem::take(&mut found) > 0 {
        let types = (0..program.types().len()).map(TypeId::at);
        for ty in types.filter(|&ty| program.ctors(ty).len() == 1) {
            if fields(program, ty).any(|field| holding.contains(&field)) {
                found += usize::from(holding.insert(ty));
            }
        }
    }
    holding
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
    ty: TypeId,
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

    /// The slot an element is in, held as a list's.
    const fn slot(&self) -> Slot {
        Slot::Field(self.cons, self.at())
    }

    /// `element` and `rest` as the fields of `cons`.
    const fn fields<T>(&self, element: T, rest: T) -> [T; 2] {
        if self.recursive == 0 {
            [rest, element]
        } else {
            [element, rest]
        }
    }
}

/// The lists of a program that may be rows.
struct Lists {
    /// By type.
    lists: Vec<Option<List>>,
    /// By type: whether it is such a list, or a value of it reaches one.
    reaching: Vec<bool>,
}

impl Lists {
    fn of(program: &Program) -> Option<Self> {
        let outside = outside(program);
        let list = |at: usize| {
            let ty = TypeId::at(at);
            let TypeShape::Sequence {
                empty: nil,
                push: cons,
                recursive,
                element,
            } = type_shape(program, ty)
            else {
                return None;
            };
            let longest = (WORDS / words(program, element, 0).max(1)).clamp(1, LONGEST);
            // A byte string is moved and written out whole.
            (!outside[at]).then_some(List {
                ty,
                nil,
                cons,
                recursive,
                element,
                longest,
            })
        };
        let lists: Vec<Option<List>> = (0..program.types().len()).map(list).collect();
        let mut reaching: Vec<bool> = lists.iter().map(Option::is_some).collect();
        if !reaching.contains(&true) {
            return None;
        }
        let mut found = true;
        while std::mem::take(&mut found) {
            for at in 0..reaching.len() {
                if !reaching[at] && fields(program, TypeId::at(at)).any(|ty| reaching[ty.index()]) {
                    reaching[at] = true;
                    found = true;
                }
            }
        }
        Some(Self { lists, reaching })
    }

    fn get(&self, ty: TypeId) -> Option<List> {
        self.lists.get(ty.index()).copied().flatten()
    }

    /// The slot of `ctor`'s field `at`, where that holds a list that is not
    /// the rest of the one it is an element of.
    fn field(&self, program: &Program, ctor: CtorId, at: usize) -> Option<Slot> {
        let ty = program.fields(ctor)[at];
        (ty != program.ctor(ctor).owner && self.get(ty).is_some()).then_some(Slot::Field(ctor, at))
    }

    /// Whether `id` is passed, stores or reads what may hold a row.
    fn involve(&self, program: &Program, id: FnId) -> bool {
        let reaching = |ty: TypeId| self.reaching.get(ty.index()) == Some(&true);
        let signature = |id: FnId| {
            let params = program.params(id).iter().copied();
            params.chain([program.function(id).result]).any(reaching)
        };
        signature(id)
            || program.function(id).body().is_some_and(|body| {
                super::walk::within(program, body).any(|expr| match program.expr(expr) {
                    Expr::Atom(_) => false,
                    Expr::Static(value) => reaching(program.constant(value).owner()),
                    Expr::Con(ctor, _) => reaching(program.ctor(ctor).owner),
                    Expr::Call(callee, _) => signature(callee),
                    Expr::Match(_, arms) => {
                        let arm = program.arms(arms).first();
                        arm.is_some_and(|arm| reaching(program.ctor(arm.ctor).owner))
                    }
                })
            })
    }

    /// The slots a value of type `ty` reaches.
    fn slots(&self, program: &Program, ty: TypeId) -> Rc<[Slot]> {
        let mut seen = HashSet::default();
        let mut waiting = vec![ty];
        let mut slots = Vec::new();
        while let Some(ty) = waiting.pop() {
            if self.reaching[ty.index()] && seen.insert(ty) {
                for tag in 0..program.ctors(ty).len() {
                    let ctor = program.ctor_at(ty, u32::try_from(tag).expect("a tag fits"));
                    let fields = 0..program.fields(ctor).len();
                    slots.extend(fields.filter_map(|at| self.field(program, ctor, at)));
                }
                waiting.extend(fields(program, ty));
            }
        }
        slots.into()
    }
}

/// The types of what `ty`'s constructors hold.
fn fields(program: &Program, ty: TypeId) -> impl Iterator<Item = TypeId> + '_ {
    let ctors = program.ctors(ty).iter();
    ctors.flat_map(|ctor| program.types_of(ctor.fields).iter().copied())
}

/// The types whose values cross the program's boundary, and all they hold.
fn outside(program: &Program) -> Vec<bool> {
    let mut outside = vec![false; program.types().len()];
    let crossing = |&id: &FnId| program.function(id).body().is_none() || id == program.entry();
    let mut waiting: Vec<TypeId> = Vec::new();
    for id in program.function_ids().filter(crossing) {
        waiting.extend_from_slice(program.params(id));
        waiting.push(program.function(id).result);
    }
    while let Some(ty) = waiting.pop() {
        if !std::mem::replace(&mut outside[ty.index()], true) {
            waiting.extend(fields(program, ty));
        }
    }
    outside
}

/// About how many words a value of `ty`, `depth` fields within another,
/// takes held by value.
fn words(program: &Program, ty: TypeId, depth: usize) -> usize {
    const DEEPEST: usize = 4;
    match type_shape(program, ty) {
        // It may be a row itself.
        TypeShape::Sequence { .. } => 8,
        TypeShape::Wrapper { .. } | TypeShape::Product { .. } | TypeShape::Sum
            if depth < DEEPEST =>
        {
            let ctors = program.ctors(ty);
            let held = ctors.iter().map(|ctor| {
                let fields = program.types_of(ctor.fields).iter();
                fields.map(|&ty| words(program, ty, depth + 1)).sum()
            });
            held.max().unwrap_or(0) + usize::from(ctors.len() > 1)
        }
        _ => 1,
    }
}

/// The types of rows, each named by the list it stands for and its length.
#[derive(Default)]
struct RowTypes {
    rows: HashMap<(TypeId, usize), CtorId>,
}

impl RowTypes {
    fn ctor(&mut self, program: &mut Program, of: List, len: usize) -> CtorId {
        *self.rows.entry((of.ty, len)).or_insert_with(|| {
            let name = format!("{}#{len}", program.name(program.type_(of.ty).name));
            let row = program.declare_inline_type(&name);
            program.rows.push(row);
            program.define_type(row, &[constructor("Row", &vec![of.element; len])]);
            program.ctor_at(row, 0)
        })
    }
}
