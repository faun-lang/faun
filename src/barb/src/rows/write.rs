//! Writing definitions out with rows in place of short lists.

use std::collections::BTreeSet;
use std::ops::Bound;
use std::rc::Rc;

use super::super::budget::{Budget, FoldLimits};
use super::super::constant::OwnedConstant;
use super::super::copy::{self, Scope};
use super::super::evaluate::Evaluator;
use super::super::facts::Recognised;
use super::super::program::FunctionBody;
use super::super::{
    Arm, Atom, Body, ConstId, ConstantView, Expr, Local, Range, SequenceOperation, constructor,
};
use super::{
    CtorId, ExprId, FnId, HashMap, HashSet, Held, LONGEST, List, Lists, Program, Slot, Slots,
    TypeId, TypeShape, type_shape,
};

/// The longest row an element of is found by counting its position down. A
/// longer one is kept as a list.
const COUNTED: usize = 4;

/// The most expressions walks are written out to in one definition.
const WRITTEN: usize = 4096;

/// The costliest definition that is not a walk to be written where it is
/// called.
const INLINED: usize = 512;

/// The most calls written out within each other.
const DEEPEST: usize = 128;

/// The longest encoding of a constant taken apart to store what it holds
/// as rows.
const TAKEN_APART: usize = 4096;

/// What evaluating one call on constants may cost.
const LIMITS: FoldLimits = FoldLimits {
    work: 4096,
    work_per_function: 4096,
    max_bytes: 1024,
    max_depth: 32,
};

/// What an expression comes to, written only where something needs it.
#[derive(Clone)]
enum Value {
    /// Read from a slot nothing has been stored in so far.
    Nothing,
    Atom(Atom),
    Known(ConstId),
    Built(Rc<Built>),
    Row(Rc<Row>),
    /// An element of a row that is written.
    Element(Rc<Element>),
    /// A row from a position on that is found when the program runs.
    From(Rc<From>),
}

struct Built {
    ctor: CtorId,
    fields: Vec<Value>,
    /// Nothing where writing it would write a row, or a list out of one.
    written: Option<Atom>,
}

#[derive(Clone)]
struct Row {
    of: List,
    elements: Vec<Value>,
    /// The row and the list it was read or built as.
    written: Option<Atom>,
    known: Option<ConstId>,
    /// The slots that hold a row only so that this need not be a list.
    sources: Vec<Slot>,
}

struct Element {
    of: List,
    row: Atom,
    len: usize,
    at: usize,
}

struct From {
    row: Rc<Row>,
    position: Atom,
    drop: FnId,
}

/// What is known of an argument that a walk may count its rounds by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Measure {
    Unknown,
    Number(usize),
    Length(usize),
    /// The rest of a list that is being read.
    Rest,
}

/// What a look at a definition alone says of a value, and whether it is a
/// list with an element that only running the program finds.
type Seen = (Measure, bool);

const UNSEEN: Seen = (Measure::Unknown, false);

pub(super) struct Writer<'a> {
    program: &'a mut Program,
    lists: Lists,
    recognised: Recognised,
    slots: Slots,
    /// The constructor of each row, by the list it stands for and its length.
    rows: HashMap<(CtorId, usize), CtorId>,
    /// The slots a constant of each type written so far reaches.
    reached: HashMap<TypeId, Rc<[Slot]>>,
    called: HashSet<FnId>,
    /// The definitions to write, again where a slot they read has changed.
    stale: BTreeSet<FnId>,
    read: HashMap<FnId, HashSet<Slot>>,
    /// The definitions that hold rows.
    holding: HashSet<FnId>,
    /// The definition being written, what it read, whether it holds rows,
    /// and how much of it is walks written out.
    current: FnId,
    reading: HashSet<Slot>,
    changed: bool,
    written: usize,
    /// What each local of the body being read comes to, and where that is
    /// written.
    locals: Vec<Value>,
    scope: Scope,
    /// The definitions being written where they are called, and what is known
    /// of what each is passed.
    entered: Vec<(FnId, Vec<Measure>)>,
    /// Set where the walk being written out is better left a loop: it is not
    /// seen to end, or comes to too much.
    given_up: bool,
}

impl<'a> Writer<'a> {
    pub(super) fn new(program: &'a mut Program) -> Self {
        let entry = program.entry();
        Self {
            recognised: program.recognised().clone(),
            lists: Lists::of(program),
            program,
            slots: Slots::default(),
            rows: HashMap::default(),
            reached: HashMap::default(),
            called: HashSet::from_iter([entry]),
            stale: BTreeSet::from([entry]),
            read: HashMap::default(),
            holding: HashSet::default(),
            current: entry,
            reading: HashSet::default(),
            changed: false,
            written: 0,
            locals: Vec::new(),
            scope: Scope::at(0),
            entered: Vec::new(),
            given_up: false,
        }
    }

    /// Hold short lists as rows.
    pub(super) fn run(mut self) {
        if !self.may_hold() {
            return;
        }
        loop {
            // In turns, as one definition may change what several others read.
            let mut last = Bound::Unbounded;
            while let Some(&id) =
                (self.stale.range((last, Bound::Unbounded)).next()).or_else(|| self.stale.first())
            {
                self.stale.remove(&id);
                self.learn(id);
                last = Bound::Excluded(id);
            }
            // What nothing was ever stored in is read only where a call never
            // returns, and what follows is kept as it is.
            let mut empty: HashSet<Slot> = self.read.values().flatten().copied().collect();
            empty.retain(|&slot| {
                self.slots.get(slot) == Held::Nothing && !matches!(slot, Slot::Walk(_))
            });
            if empty.is_empty() {
                break;
            }
            for &slot in &empty {
                self.slots.give(slot, Held::List);
            }
            self.reread(&empty);
        }
        if !self.holding.is_empty() {
            self.finish();
        }
    }

    /// Whether a look at each definition alone finds a slot given lists of one
    /// length, or a walk to write out. Most programs have neither.
    fn may_hold(&mut self) -> bool {
        while let Some(id) = self.stale.pop_first() {
            if let Some(body) = self.program.function(id).body() {
                self.current = id;
                let mut locals = vec![UNSEEN; self.program.params(id).len()];
                let result = self.look(body, &mut locals);
                self.seen(self.result(id), result);
            }
        }
        let entry = self.program.entry();
        self.called.clear();
        self.reach(entry);
        let mut held = self.slots.held.values();
        self.changed || held.any(|held| matches!(held, Held::Row(_)))
    }

    /// What `body` is seen to come to without following a call.
    fn look(&mut self, body: Body, locals: &mut Vec<Seen>) -> Seen {
        let outer = locals.len();
        let mut last = UNSEEN;
        for at in body.bindings.range().map(Some).chain([None]) {
            let expr = at.map_or(body.tail, |at| self.program.terms.binding(at));
            last = match self.program.expr(expr) {
                Expr::Atom(atom) => locals[atom.0.index()],
                Expr::Static(known) => (self.measure(&Value::Known(known)), false),
                Expr::Con(ctor, fields) => self.look_at_con(ctor, fields, locals),
                Expr::Call(callee, args) => self.look_at_call(callee, args, locals),
                Expr::Match(_, arms) => self.look_at_match(arms, locals),
            };
            locals.push(last);
        }
        locals.truncate(outer);
        last
    }

    fn look_at_con(&mut self, ctor: CtorId, fields: Range, locals: &[Seen]) -> Seen {
        for at in 0..fields.range().len() {
            let field = locals[self.program.atoms(fields)[at].0.index()];
            self.seen(self.lists.field(self.program, ctor, at), field);
        }
        let of = self.lists.get(self.program.ctor(ctor).owner);
        of.map_or(UNSEEN, |of| match self.program.atoms(fields) {
            [] => (Measure::Length(0), false),
            fields => match locals[fields[of.recursive].0.index()].0 {
                Measure::Length(len) if len < LONGEST => (Measure::Length(len + 1), true),
                _ => UNSEEN,
            },
        })
    }

    fn look_at_call(&mut self, callee: FnId, args: Range, locals: &[Seen]) -> Seen {
        self.reach(callee);
        let seen = |at: usize| locals[self.program.atoms(args)[at].0.index()];
        let arity = args.range().len();
        if self
            .lists
            .get(self.program.function(callee).result)
            .is_some()
            || (0..arity).any(|at| seen(at).1)
        {
            let known: Vec<Measure> = (0..arity).map(|at| seen(at).0).collect();
            self.changed |= self.is_worth_writing(callee, &known);
        }
        for at in 0..arity {
            let arg = locals[self.program.atoms(args)[at].0.index()];
            self.seen(self.param(callee, at), arg);
        }
        UNSEEN
    }

    fn look_at_match(&mut self, arms: Range, locals: &mut Vec<Seen>) -> Seen {
        let mut value = None;
        for at in arms.range() {
            let Arm { ctor, body } = self.program.terms.arm(at);
            let level = locals.len();
            locals.resize(level + self.program.fields(ctor).len(), UNSEEN);
            if let Some(of) = self.lists.get(self.program.ctor(ctor).owner)
                && of.cons == ctor
            {
                locals[level + of.recursive] = (Measure::Rest, false);
            }
            let found = self.look(body, locals);
            locals.truncate(level);
            let alike = value.is_none_or(|value| value == found);
            value = Some(if alike { found } else { UNSEEN });
        }
        value.unwrap_or(UNSEEN)
    }

    fn seen(&mut self, slot: Option<Slot>, (value, _): Seen) {
        let held = match value {
            Measure::Length(len @ 1..) => Held::Row(len),
            // It is not as long as what the definition was passed before.
            Measure::Rest if !matches!(slot, Some(Slot::Param(id, _)) if id == self.current) => {
                return;
            }
            Measure::Length(_) | Measure::Rest => Held::List,
            _ => return,
        };
        if let Some(slot) = slot {
            self.slots.give(slot, held);
        }
    }

    /// Write a definition for what that says of the slots.
    fn learn(&mut self, id: FnId) {
        let Some(body) = self.program.function(id).body() else {
            return;
        };
        self.slots.undo.clear();
        self.definition(id, body);
        if self.changed {
            self.holding.insert(id);
        } else {
            self.holding.remove(&id);
        }
        self.read.insert(id, std::mem::take(&mut self.reading));
        let changed: HashSet<Slot> = self.slots.undo.iter().map(|&(slot, _)| slot).collect();
        if !changed.is_empty() {
            self.reread(&changed);
        }
    }

    /// Have what read one of `slots` written again.
    fn reread(&mut self, slots: &HashSet<Slot>) {
        let readers = self.read.iter();
        let readers = readers.filter(|(_, read)| !read.is_disjoint(slots));
        self.stale.extend(readers.map(|(&id, _)| id));
    }

    fn reach(&mut self, id: FnId) {
        if self.called.insert(id) {
            self.stale.insert(id);
        }
    }

    /// Write every definition that may store or read a row, and give each slot
    /// of one its type. What nothing calls any more is left as it was, though
    /// it holds lists where rows are now.
    fn finish(mut self) {
        let mut ids: Vec<FnId> = self.called.iter().copied().collect();
        ids.sort_unstable();
        self.slots.undo.clear();
        let mut bodies = Vec::new();
        for id in ids {
            if let Some(body) = self.program.function(id).body() {
                bodies.push(FunctionBody::new(id, self.definition(id, body)));
            }
        }
        debug_assert!(self.slots.undo.is_empty(), "no slot was settled");
        self.program.replace_bodies(bodies);
        self.program.holds_rows = true;
        self.retype();
    }

    fn retype(&mut self) {
        let mut rows = Vec::new();
        for (&slot, &held) in &self.slots.held {
            if let Held::Row(len) = held {
                rows.push((slot, len));
            }
        }
        rows.sort_unstable();
        for (slot, len) in rows {
            let ty = match slot {
                Slot::Param(id, at) => self.program.params(id)[at],
                Slot::Result(id) => self.program.function(id).result,
                Slot::Field(ctor, at) => self.program.fields(ctor)[at],
                Slot::Walk(_) => continue,
            };
            let of = self.lists.get(ty).expect("a slot holding lists");
            let row = self.row_ctor(of, len);
            let row = self.program.ctor(row).owner;
            match slot {
                Slot::Param(id, at) => {
                    let mut params = self.program.params(id).to_vec();
                    params[at] = row;
                    let result = self.program.function(id).result;
                    self.program.retype_function(id, &params, result);
                }
                Slot::Result(id) => {
                    let params = self.program.params(id).to_vec();
                    self.program.retype_function(id, &params, row);
                }
                Slot::Field(ctor, at) => self.program.retype_field(ctor, at, row),
                Slot::Walk(_) => {}
            }
        }
    }

    fn row_ctor(&mut self, of: List, len: usize) -> CtorId {
        *self.rows.entry((of.cons, len)).or_insert_with(|| {
            let name = self
                .program
                .name(self.program.type_(self.program.ctor(of.cons).owner).name);
            let element = self.program.fields(of.cons)[1 - of.recursive];
            let row = self.program.declare_inline_type(&format!("{name}#{len}"));
            let fields = vec![element; len];
            self.program
                .define_type(row, &[constructor("Row", &fields)]);
            self.program.ctor_at(row, 0)
        })
    }

    /// `slot` of `id`, which is of type `ty`, where it may hold a row. What
    /// is recognised of a list keeps its body, and so takes lists.
    fn slot(&self, id: FnId, ty: TypeId, slot: Slot) -> Option<Slot> {
        self.lists.get(ty)?;
        let own = self.program.function(id).body().is_some() && id != self.program.entry();
        (own && !self.recognised.is_recognised(id)).then_some(slot)
    }

    fn param(&self, id: FnId, at: usize) -> Option<Slot> {
        self.slot(id, self.program.params(id)[at], Slot::Param(id, at))
    }

    fn result(&self, id: FnId) -> Option<Slot> {
        self.slot(id, self.program.function(id).result, Slot::Result(id))
    }

    fn definition(&mut self, id: FnId, body: Body) -> Body {
        self.current = id;
        self.reading.clear();
        self.changed = false;
        self.written = 0;
        let arity = self.program.params(id).len();
        for at in 0..arity {
            let (slot, ty) = (self.param(id, at), self.program.params(id)[at]);
            let value = self.read_slot(slot, ty, Atom(Local::at(at)));
            self.locals.push(value);
        }
        let (scope, result) = self.within(arity, |writer| {
            let value = writer.body(body);
            writer.store(writer.result(id), &value)
        });
        self.locals.clear();
        copy::close(self.program, scope, result)
    }

    /// Have `write` write into a scope of its own, whose first binding takes
    /// `level`.
    fn within<T>(&mut self, level: usize, write: impl FnOnce(&mut Self) -> T) -> (Scope, T) {
        let outer = std::mem::replace(&mut self.scope, Scope::at(level));
        let value = write(self);
        (std::mem::replace(&mut self.scope, outer), value)
    }

    fn held(&mut self, slot: Slot) -> Held {
        self.reading.insert(slot);
        self.slots.get(slot)
    }

    /// What a value of type `ty` read from `slot` as `local` is.
    fn read_slot(&mut self, slot: Option<Slot>, ty: TypeId, local: Atom) -> Value {
        match slot.map(|slot| (slot, self.held(slot))) {
            Some((_, Held::Nothing)) => Value::Nothing,
            Some((slot, Held::Row(len))) => {
                self.changed = true;
                let of = self.lists.get(ty).expect("a slot holding lists");
                held_row(of, local, len, vec![slot])
            }
            _ => Value::Atom(local),
        }
    }

    /// Write `value` for `slot`, as the row or list the slot holds.
    fn store(&mut self, slot: Option<Slot>, value: &Value) -> Atom {
        let Some(slot) = slot else {
            return self.write(value);
        };
        let row = self.row(value);
        let given = match (&row, value) {
            (_, Value::Nothing) => Held::Nothing,
            (Some(row), _) if row.fits() => Held::Row(row.elements.len()),
            _ => Held::List,
        };
        self.reading.insert(slot);
        match (self.slots.give(slot, given), row) {
            (Held::Row(_), Some(row)) => self.write_row(&row),
            _ => self.write(value),
        }
    }

    /// `value` as a row, where its elements are known.
    fn row(&mut self, value: &Value) -> Option<Rc<Row>> {
        match value {
            Value::Row(row) => Some(row.clone()),
            &Value::Known(known) => {
                let of = self.lists.get(self.program.constant(known).owner())?;
                let mut row = Row::built(of, self.elements(known, LONGEST)?, Vec::new());
                row.known = Some(known);
                Some(Rc::new(row))
            }
            _ => None,
        }
    }

    /// The elements of a constant list of at most `most`.
    fn elements(&mut self, known: ConstId, most: usize) -> Option<Vec<Value>> {
        let ConstantView::Spine(spine) = self.program.constant(known).view() else {
            return None;
        };
        if spine.length() > num_bigint::BigUint::from(most) {
            return None;
        }
        let elements = spine.elements();
        let elements: Vec<OwnedConstant> = elements.iter().map(|fields| owned(fields[0])).collect();
        Some(elements.iter().map(|element| self.known(element)).collect())
    }

    fn known(&mut self, constant: &OwnedConstant) -> Value {
        Value::Known(self.program.intern_owned(constant))
    }

    fn body(&mut self, body: Body) -> Value {
        let outer = self.locals.len();
        for binding in self.program.bindings(body.bindings).to_vec() {
            let value = self.expr(binding);
            self.locals.push(value);
        }
        let value = self.expr(body.tail);
        self.locals.truncate(outer);
        value
    }

    fn expr(&mut self, id: ExprId) -> Value {
        self.given_up |= !self.entered.is_empty() && self.written > WRITTEN;
        if self.given_up {
            return Value::Nothing;
        }
        let place = self.program.terms.place(id);
        let outer = self.program.terms.write_at(place);
        let value = match self.program.expr(id) {
            Expr::Atom(atom) => self.locals[atom.0.index()].clone(),
            Expr::Static(known) => Value::Known(known),
            Expr::Con(ctor, fields) => self.construct(ctor, self.values(fields)),
            Expr::Call(callee, args) => self.call(id, callee, &self.values(args)),
            Expr::Match(on, arms) => self.match_(&self.locals[on.0.index()].clone(), arms),
        };
        self.program.terms.resume(outer);
        value
    }

    fn values(&self, atoms: Range) -> Vec<Value> {
        let atoms = self.program.atoms(atoms).iter();
        atoms
            .map(|atom| self.locals[atom.0.index()].clone())
            .collect()
    }

    fn push(&mut self, expr: Expr) -> Atom {
        self.written += usize::from(!self.entered.is_empty());
        copy::push(self.program, &mut self.scope, expr)
    }

    fn push_call(&mut self, id: FnId, args: &[Atom]) -> Atom {
        self.reach(id);
        let args = self.program.terms.store_atoms(args.iter().copied());
        self.push(Expr::Call(id, args))
    }

    fn push_con(&mut self, ctor: CtorId, fields: &[Atom]) -> Atom {
        let fields = self.program.terms.store_atoms(fields.iter().copied());
        self.push(Expr::Con(ctor, fields))
    }

    fn construct(&mut self, ctor: CtorId, fields: Vec<Value>) -> Value {
        if let Some(of) = self.lists.get(self.program.ctor(ctor).owner) {
            if of.nil == ctor {
                return Value::Row(Rc::new(Row::built(of, Vec::new(), Vec::new())));
            }
            if matches!(fields[of.recursive], Value::Nothing) {
                return Value::Nothing;
            }
            if let Some(rest) = self.row(&fields[of.recursive])
                && rest.elements.len() < LONGEST
            {
                let mut elements = vec![fields[1 - of.recursive].clone()];
                elements.extend_from_slice(&rest.elements);
                return Value::Row(Rc::new(Row::built(of, elements, rest.sources.clone())));
            }
            // One too long to be a row is written an element at a time.
            return Value::Atom(self.write_con(ctor, &fields));
        }
        if !fields.is_empty()
            && let Some(fields) = self.constants(&fields)
            && let (types, budget) = (self.program.type_info(), &mut Budget::new(LIMITS))
            && let Ok(known) = OwnedConstant::build(types, ctor, &fields, budget)
        {
            return self.known(&known);
        }
        let written = (!fields.iter().any(holds_rows)).then(|| self.write_con(ctor, &fields));
        Value::Built(Rc::new(Built {
            ctor,
            fields,
            written,
        }))
    }

    /// `values`, where all are constants.
    fn constants(&self, values: &[Value]) -> Option<Vec<OwnedConstant>> {
        let known = values.iter().map(|value| match value {
            &Value::Known(known) => Some(owned(self.program.constant(known))),
            _ => None,
        });
        known.collect()
    }

    fn write_con(&mut self, ctor: CtorId, fields: &[Value]) -> Atom {
        let mut written = Vec::with_capacity(fields.len());
        for (at, field) in fields.iter().enumerate() {
            let slot = self.lists.field(self.program, ctor, at);
            written.push(self.store(slot, field));
        }
        self.push_con(ctor, &written)
    }

    /// Write `value` where a list is held as a list.
    fn write(&mut self, value: &Value) -> Atom {
        match value {
            Value::Nothing => Atom(Local::at(0)),
            &Value::Atom(atom) => atom,
            &Value::Known(known) => self.write_known(known),
            Value::Built(built) => {
                (built.written).unwrap_or_else(|| self.write_con(built.ctor, &built.fields))
            }
            Value::Row(row) => {
                // It is better a list from the start.
                for &source in &row.sources {
                    self.slots.give(source, Held::List);
                }
                match row.known {
                    Some(known) => self.write_known(known),
                    None => self.write_list(row.of, &row.elements),
                }
            }
            Value::Element(element) => {
                let value = self.element(element);
                self.write(&value)
            }
            Value::From(from) => {
                let list = self.write(&Value::Row(from.row.clone()));
                self.push_call(from.drop, &[list, from.position])
            }
        }
    }

    /// Write a constant, taken apart where it holds a row.
    fn write_known(&mut self, known: ConstId) -> Atom {
        let constant = self.program.constant(known);
        let (ty, len) = (constant.owner(), constant.encoded().len());
        let slots = self.reached.entry(ty);
        let slots = slots.or_insert_with(|| self.lists.slots(self.program, ty).into());
        let slots = slots.clone();
        self.reading.extend(slots.iter().copied());
        if len > TAKEN_APART {
            for &slot in &*slots {
                self.slots.give(slot, Held::List);
            }
        }
        if slots.iter().all(|&slot| self.slots.get(slot) == Held::List) {
            return self.push(Expr::Static(known));
        }
        if let Some(of) = self.lists.get(ty)
            && let Some(elements) = self.elements(known, TAKEN_APART)
        {
            return self.write_list(of, &elements);
        }
        let (ctor, fields) = self.taken_apart(known);
        self.write_con(ctor, &fields)
    }

    fn write_list(&mut self, of: List, elements: &[Value]) -> Atom {
        let mut list = self.push_con(of.nil, &[]);
        for element in elements.iter().rev() {
            let element = self.write(element);
            list = self.push_con(of.cons, &of.fields(element, list));
        }
        list
    }

    /// The constructor of a constant and what it holds.
    fn taken_apart(&mut self, known: ConstId) -> (CtorId, Vec<Value>) {
        let parts = self
            .program
            .constant(known)
            .parts(&mut Budget::unlimited())
            .expect("a constant can be taken apart");
        let fields = parts.fields.iter().map(|field| self.known(field));
        (parts.ctor, fields.collect())
    }

    fn write_row(&mut self, row: &Row) -> Atom {
        self.changed = true;
        if let Some(written) = row.written {
            return written;
        }
        let elements: Vec<Atom> = row.elements.iter().map(|it| self.write(it)).collect();
        let ctor = self.row_ctor(row.of, elements.len());
        self.push_con(ctor, &elements)
    }

    /// Read an element out of the row that holds it.
    fn element(&mut self, element: &Element) -> Value {
        let &Element { of, row, len, at } = element;
        let ctor = self.row_ctor(of, len);
        let read = Atom(Local::at(self.scope.level + at));
        let tail = self.program.terms.push(Expr::Atom(read));
        let body = self.program.terms.store_body(&[], tail);
        let arms = self.program.terms.store_arms(&[Arm { ctor, body }]);
        Value::Atom(self.push(Expr::Match(row, arms)))
    }

    fn match_(&mut self, on: &Value, arms: Range) -> Value {
        let (ctor, fields) = match on {
            Value::Nothing => return Value::Nothing,
            Value::Element(element) => {
                let on = self.element(element);
                return self.match_(&on, arms);
            }
            Value::Built(built) => (built.ctor, built.fields.clone()),
            &Value::Known(known) => self.taken_apart(known),
            Value::Row(row) => row.parts(),
            Value::From(from) => return self.found(&from.row, from.position, from.drop, arms),
            &Value::Atom(on) => return self.asked(on, arms),
        };
        self.arm(arms, ctor, fields)
    }

    /// What the arm of `ctor` comes to for `fields`.
    fn arm(&mut self, arms: Range, ctor: CtorId, fields: Vec<Value>) -> Value {
        let mut arms = self.program.arms(arms).iter();
        let arm = arms.find(|arm| arm.ctor == ctor);
        let body = arm.expect("an arm for each constructor").body;
        let outer = self.locals.len();
        self.locals.extend(fields);
        let value = self.body(body);
        self.locals.truncate(outer);
        value
    }

    /// Match on a value only running the program finds.
    fn asked(&mut self, on: Atom, arms: Range) -> Value {
        let level = self.scope.level;
        let mut ended = Vec::new();
        for Arm { ctor, .. } in self.program.arms(arms).to_vec() {
            let mut fields = Vec::new();
            for at in 0..self.program.fields(ctor).len() {
                let slot = self.lists.field(self.program, ctor, at);
                let (ty, local) = (self.program.fields(ctor)[at], Atom(Local::at(level + at)));
                fields.push(self.read_slot(slot, ty, local));
            }
            let level = level + fields.len();
            ended.push((
                ctor,
                self.within(level, |writer| writer.arm(arms, ctor, fields)),
            ));
        }
        self.joined(on, ended)
    }

    /// A match on `row` from `position` on, which is counted down.
    fn found(&mut self, row: &Row, position: Atom, drop: FnId, arms: Range) -> Value {
        let (ctor, fields) = row.parts();
        let nat = self.program.params(drop)[1];
        let TypeShape::Natural { empty, push, .. } = type_shape(self.program, nat) else {
            unreachable!("a list is dropped from by a number");
        };
        let Some(Value::Row(rest)) = fields.get(row.of.recursive).cloned() else {
            return self.arm(arms, ctor, fields);
        };
        let level = self.scope.level;
        let here = self.within(level, |writer| writer.arm(arms, ctor, fields));
        let further = self.within(level + 1, |writer| {
            writer.found(&rest, Atom(Local::at(level)), drop, arms)
        });
        let mut ended = vec![(empty, here), (push, further)];
        ended.sort_unstable_by_key(|&(answer, _)| answer);
        self.joined(position, ended)
    }

    /// A match on `on` whose arms come to what `ended` says: a row where
    /// all are rows of one length.
    fn joined(&mut self, on: Atom, ended: Vec<(CtorId, (Scope, Value))>) -> Value {
        let mut held = Held::Nothing;
        let mut row = None;
        let mut sources = Vec::new();
        for (_, (_, value)) in &ended {
            if let Some(found) = self.row(value).filter(|row| row.fits()) {
                held = held.or(Held::Row(found.elements.len()));
                sources.extend_from_slice(&found.sources);
                row = Some(found.of);
            } else if !matches!(value, Value::Nothing) {
                held = Held::List;
            }
        }
        let is_row = matches!(held, Held::Row(_));
        let unseen = held == Held::Nothing && !ended.is_empty();
        let mut arms = Vec::new();
        for (ctor, (scope, value)) in ended {
            let outer = std::mem::replace(&mut self.scope, scope);
            let result = match self.row(&value).filter(|_| is_row) {
                Some(row) => self.write_row(&row),
                None => self.write(&value),
            };
            let scope = std::mem::replace(&mut self.scope, outer);
            let body = copy::close(self.program, scope, result);
            arms.push(Arm { ctor, body });
        }
        let arms = self.program.terms.store_arms(&arms);
        let result = self.push(Expr::Match(on, arms));
        match (held, row) {
            (Held::Row(len), Some(of)) => held_row(of, result, len, sources),
            _ if unseen => Value::Nothing,
            _ => Value::Atom(result),
        }
    }

    fn call(&mut self, id: ExprId, callee: FnId, args: &[Value]) -> Value {
        if let Some(operation) = self.recognised.sequences[callee.index()]
            && let Some(value) = self.operation(operation, callee, args)
        {
            return value;
        }
        if !self.entered.is_empty()
            && let Some(args) = self.constants(args)
        {
            let evaluator = Evaluator {
                program: self.program,
                operations: &self.recognised.operations,
            };
            if let Ok(known) = evaluator.call(callee, args, &mut Budget::new(LIMITS)) {
                return self.known(&known);
            }
        }
        if let Some(value) = self.written_out(id, callee, args) {
            return value;
        }
        // What a loop runs takes the time, and each round would hold a copy.
        self.given_up |= !self.entered.is_empty()
            && !self.recognised.is_recognised(callee)
            && self.calls_itself(callee) > 0;
        let mut passed = Vec::with_capacity(args.len());
        for (at, arg) in args.iter().enumerate() {
            passed.push(self.store(self.param(callee, at), arg));
        }
        let result = self.push_call(callee, &passed);
        if args.iter().any(|arg| matches!(arg, Value::Nothing)) {
            return Value::Nothing;
        }
        let ty = self.program.function(callee).result;
        self.read_slot(self.result(callee), ty, result)
    }

    /// A list operation on rows, as another row.
    fn operation(
        &mut self,
        operation: SequenceOperation,
        callee: FnId,
        args: &[Value],
    ) -> Option<Value> {
        if args.iter().any(|arg| matches!(arg, Value::Nothing)) {
            return None;
        }
        let row = self.row(&args[0])?;
        let place = match args.get(1).map(|arg| self.measure(arg)) {
            Some(Measure::Number(place)) => Some(place),
            _ => None,
        };
        let mut found = Row::built(row.of, row.elements.clone(), row.sources.clone());
        match operation {
            SequenceOperation::Length => {
                let nat = self.program.function(callee).result;
                let len = u64::try_from(row.elements.len()).ok()?;
                return Some(Value::Known(self.program.intern_number(nat, len).ok()?));
            }
            SequenceOperation::Append => found.elements.push(args[1].clone()),
            SequenceOperation::Prepend if row.elements.is_empty() => return Some(args[1].clone()),
            SequenceOperation::Prepend => {
                let second = self.row(&args[1])?;
                found.elements.extend_from_slice(&second.elements);
                found.sources.extend_from_slice(&second.sources);
            }
            SequenceOperation::ReverseOnto => return None,
            SequenceOperation::Take => found.elements.truncate(place?),
            SequenceOperation::Drop => {
                let Some(count) = place else {
                    return self.dropped(row, callee, &args[1]);
                };
                found.elements.drain(..count.min(row.elements.len()));
            }
            SequenceOperation::Replace => {
                if let Some(element) = found.elements.get_mut(place?) {
                    *element = args[2].clone();
                }
            }
        }
        (found.elements.len() <= LONGEST).then(|| Value::Row(Rc::new(found)))
    }

    /// `row` from `position` on, which only running the program finds.
    fn dropped(&mut self, row: Rc<Row>, drop: FnId, position: &Value) -> Option<Value> {
        let counted = (1..=COUNTED).contains(&row.elements.len()) && row.known.is_none();
        counted.then(|| {
            let position = self.write(position);
            Value::From(Rc::new(From {
                row,
                position,
                drop,
            }))
        })
    }

    /// A call written out as what it comes to, where a row or a number is
    /// known to end it.
    fn written_out(&mut self, id: ExprId, callee: FnId, args: &[Value]) -> Option<Value> {
        let known: Vec<Measure> = args.iter().map(|arg| self.measure(arg)).collect();
        let mut entered = self.entered.iter().rev();
        if let Some((_, before)) = entered.find(|(id, _)| *id == callee) {
            self.given_up |= !nearer(before, &known);
            return Some(self.enter(callee, known, args));
        }
        let builds = self.lists.get(self.program.function(callee).result);
        let reads = !self.entered.is_empty() || args.iter().any(holds_unknown);
        if !self.is_worth_writing(callee, &known)
            || args.iter().any(|arg| matches!(arg, Value::Nothing))
            || !reads && builds.is_none()
        {
            return None;
        }
        if self.held(Slot::Walk(id)) == Held::List {
            return None;
        }
        let nested = !self.entered.is_empty();
        let (bindings, level) = (self.scope.bindings.len(), self.scope.level);
        let learned = self.slots.undo.len();
        let (written, changed) = (self.written, self.changed);
        let value = self.enter(callee, known, args);
        // A walk over constants that builds no row is as well left a loop.
        let builds = matches!(&value, Value::Row(row) if row.fits());
        if nested || !self.given_up && (reads || builds) {
            self.changed = true;
            return Some(built_by(id, value));
        }
        self.given_up = false;
        self.written = written;
        self.changed = changed;
        self.slots.take_back(learned);
        self.scope.bindings.truncate(bindings);
        self.scope.level = level;
        self.slots.give(Slot::Walk(id), Held::List);
        None
    }

    /// Whether knowing `known` of what `id` is passed may leave less to do
    /// where a call of it is written out.
    fn is_worth_writing(&self, id: FnId, known: &[Measure]) -> bool {
        if self.recognised.is_recognised(id) || id == self.current {
            return false;
        }
        let lists = known.iter().any(|it| matches!(it, Measure::Length(1..)));
        let empty = known.contains(&Measure::Length(0));
        let numbers = known
            .iter()
            .any(|it| matches!(it, Measure::Number(1..=LONGEST)));
        if !(lists || empty && numbers) {
            return false;
        }
        // One that calls itself twice would grow by that at each round.
        match self.calls_itself(id) {
            0 => (self.program.function(id).body())
                .is_some_and(|body| lists && crate::inline::cost(self.program, body) <= INLINED),
            1 => true,
            _ => false,
        }
    }

    /// How often `id` calls itself in its body.
    fn calls_itself(&self, id: FnId) -> usize {
        let calls = &self.program.graph().calls[id.index()];
        calls.iter().filter(|&&callee| callee == id).count()
    }

    fn enter(&mut self, id: FnId, known: Vec<Measure>, args: &[Value]) -> Value {
        self.written += 1;
        self.given_up |= self.entered.len() > DEEPEST;
        let body = self.program.function(id).body();
        self.entered.push((id, known));
        let locals = std::mem::replace(&mut self.locals, args.to_vec());
        let value = self.body(body.expect("a body"));
        self.locals = locals;
        self.entered.pop();
        value
    }

    fn measure(&self, value: &Value) -> Measure {
        let small = |number: &num_bigint::BigUint| usize::try_from(number).unwrap_or(usize::MAX);
        match value {
            Value::Row(row) => Measure::Length(row.elements.len()),
            &Value::Known(known) => match self.program.constant(known).view() {
                ConstantView::Natural(number) => Measure::Number(small(&number.to_biguint())),
                ConstantView::Spine(spine) if small(&spine.length()) <= LONGEST => {
                    Measure::Length(small(&spine.length()))
                }
                _ => Measure::Unknown,
            },
            _ => Measure::Unknown,
        }
    }
}

/// Whether a walk that was passed `before` and is now passed `now` is
/// nearer its end: it has less of a list or fewer rounds left, or is at a
/// later position of a list that it goes on with as it was.
fn nearer(before: &[Measure], now: &[Measure]) -> bool {
    let passed = || before.iter().copied().zip(now.iter().copied());
    let kept = |len| passed().any(|it| it == (Measure::Length(len), Measure::Length(len)));
    passed().any(|known| match known {
        (Measure::Length(before), Measure::Length(now)) => now < before,
        (Measure::Number(before), Measure::Number(now)) => {
            now < before && now < LONGEST || now > before && (now..=LONGEST).any(kept)
        }
        _ => false,
    })
}

/// `value`, a row only where the call at `id` is written out.
fn built_by(id: ExprId, value: Value) -> Value {
    let Value::Row(row) = value else {
        return value;
    };
    let mut row = Row::clone(&row);
    row.sources.push(Slot::Walk(id));
    Value::Row(Rc::new(row))
}

/// Whether `value` is a row with an element only running the program finds.
fn holds_unknown(value: &Value) -> bool {
    let known = |element: &Value| matches!(element, Value::Known(_));
    matches!(value, Value::Row(row) if !row.elements.iter().all(known))
}

/// Whether writing `value` would write a row, or a list out of one.
fn holds_rows(value: &Value) -> bool {
    match value {
        Value::Row(row) => !row.elements.is_empty() && row.known.is_none(),
        Value::Built(built) => built.written.is_none(),
        Value::Nothing => true,
        _ => false,
    }
}

impl Row {
    const fn built(of: List, elements: Vec<Value>, sources: Vec<Slot>) -> Self {
        Self {
            of,
            elements,
            written: None,
            known: None,
            sources,
        }
    }

    fn fits(&self) -> bool {
        (1..=LONGEST).contains(&self.elements.len())
    }

    /// The constructor of the list it stands for, and what that holds.
    fn parts(&self) -> (CtorId, Vec<Value>) {
        let Some((first, rest)) = self.elements.split_first() else {
            return (self.of.nil, Vec::new());
        };
        let rest = Self::built(self.of, rest.to_vec(), self.sources.clone());
        let fields = self.of.fields(first.clone(), Value::Row(Rc::new(rest)));
        (self.of.cons, fields.into())
    }
}

/// The row of `len` elements held in `row`.
fn held_row(of: List, row: Atom, len: usize, sources: Vec<Slot>) -> Value {
    let element = |at| Value::Element(Rc::new(Element { of, row, len, at }));
    let mut held = Row::built(of, (0..len).map(element).collect(), sources);
    held.written = Some(row);
    Value::Row(Rc::new(held))
}

fn owned(value: crate::Constant<'_>) -> OwnedConstant {
    value
        .to_owned(&mut Budget::unlimited())
        .expect("an unlimited budget")
}
