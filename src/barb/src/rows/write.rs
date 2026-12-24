//! Writing definitions out with rows in place of short lists.

use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::ops::Bound;

use super::super::budget::{Budget, FoldLimits};
use super::super::calls::Graph;
use super::super::constant::OwnedConstant;
use super::super::copy::{self, Scope};
use super::super::evaluate::Evaluator;
use super::super::facts::Recognised;
use super::super::program::FunctionBody;
use super::super::{Arm, Atom, Body, ConstId, ConstantView, Local, Operation, SequenceOperation};
use super::{
    CtorId, Expr, ExprId, FnId, HashMap, HashSet, Held, LONGEST, List, Lists, Program, Rc,
    RowTypes, Slot, Slots, TypeId,
};

/// The longest row an element of is found by comparing its position with
/// each. A longer one is kept as a list.
const COMPARED: usize = 4;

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
#[derive(Clone, Copy, PartialEq, Eq)]
enum Measure {
    Unknown,
    Number(usize),
    Length(usize),
}

/// Which definitions run loops.
struct Loops {
    graph: Rc<Graph>,
    /// Those that call themselves.
    recursive: Vec<bool>,
    /// Those and every one that calls them.
    looping: Vec<bool>,
    pure: OnceCell<Vec<bool>>,
}

pub(super) struct Writer<'a> {
    program: &'a mut Program,
    lists: Lists,
    recognised: Recognised,
    loops: Loops,
    slots: Slots,
    rows: RowTypes,
    /// The slots a constant of each type written so far reaches.
    reached: HashMap<TypeId, Rc<[Slot]>>,
    called: HashSet<FnId>,
    /// The definitions to write, again where a slot they read has changed.
    stale: BTreeSet<FnId>,
    read: HashMap<FnId, HashSet<Slot>>,
    /// The definitions that hold rows.
    holding: HashSet<FnId>,
    /// Those that hold none, but as written leave out what they called or
    /// stored. Left as they were, they would give lists to where rows are.
    folding: HashSet<FnId>,
    /// The definition being written, what it read, whether it holds rows or
    /// leaves something out, and how much of it is walks written out.
    current: FnId,
    reading: HashSet<Slot>,
    changed: bool,
    folded: bool,
    written: usize,
    /// The definitions being written where they are called, and what is known
    /// of what each is passed.
    entered: Vec<(FnId, Vec<Measure>)>,
    /// Set where the walk being written out is better left a loop: it is not
    /// seen to end, comes to too much, or runs a loop itself.
    given_up: bool,
}

impl<'a> Writer<'a> {
    pub(super) fn new(program: &'a mut Program, lists: Lists) -> Self {
        let recognised = program.recognised().clone();
        let graph = program.graph();
        let loops = Loops {
            recursive: graph.recursive(),
            looping: graph.looping(&recognised),
            pure: OnceCell::new(),
            graph,
        };
        let entry = program.entry();
        Self {
            program,
            lists,
            recognised,
            loops,
            slots: Slots::default(),
            rows: RowTypes::default(),
            reached: HashMap::default(),
            called: HashSet::from_iter([entry]),
            stale: BTreeSet::from([entry]),
            read: HashMap::default(),
            holding: HashSet::default(),
            folding: HashSet::default(),
            current: entry,
            reading: HashSet::default(),
            changed: false,
            folded: false,
            written: 0,
            entered: Vec::new(),
            given_up: false,
        }
    }

    /// Hold short lists as rows, and return the definitions that do.
    pub(super) fn run(mut self) -> Vec<FnId> {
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
            let read = self.read.values().flatten().copied();
            let empty: HashSet<Slot> = read
                .filter(|&slot| {
                    self.slots.get(slot) == Held::Nothing && !matches!(slot, Slot::Walk(_))
                })
                .collect();
            if empty.is_empty() {
                break;
            }
            for &slot in &empty {
                self.slots.give(slot, Held::List);
            }
            self.reread(&empty);
        }
        self.finish()
    }

    /// Write a definition for what that says of the slots, and drop it.
    fn learn(&mut self, id: FnId) {
        let Some(body) = self.program.function(id).body() else {
            return;
        };
        let graph = Rc::clone(&self.loops.graph);
        let calls = &graph.calls[id.index()];
        let recognised = |&id: &FnId| self.recognised.is_recognised(id);
        let keeps_lists = recognised(&id) && calls.iter().all(recognised);
        if keeps_lists || !self.lists.involve(self.program, id) {
            for &callee in calls {
                self.reach(callee);
            }
            return;
        }
        self.slots.undo.clear();
        let mark = self.program.terms.mark();
        self.definition(id, body);
        self.program.terms.rewind(mark);
        self.holding.remove(&id);
        self.folding.remove(&id);
        if self.changed {
            self.holding.insert(id);
        } else if self.folded {
            self.folding.insert(id);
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

    /// Write every definition that holds rows, and give each slot of one
    /// its type.
    fn finish(mut self) -> Vec<FnId> {
        if self.holding.is_empty() {
            return Vec::new();
        }
        self.holding.extend(self.folding.drain());
        let mut changed: Vec<FnId> = self.holding.iter().copied().collect();
        changed.sort_unstable();
        self.slots.undo.clear();
        let mut bodies = Vec::new();
        for id in self.program.function_ids() {
            let Some(body) = self.program.function(id).body() else {
                continue;
            };
            let body = if self.holding.contains(&id) {
                self.definition(id, body)
            } else if !self.called.contains(&id) && self.lists.involve(self.program, id) {
                // Nothing calls it any more, and it would hold lists where
                // rows are now. A sweep drops it.
                let args = (0..self.program.params(id).len()).map(|at| Atom(Local::at(at)));
                let args = self.program.terms.store_atoms(args);
                let again = self.program.terms.push(Expr::Call(id, args));
                self.program.terms.store_body(&[], again)
            } else {
                continue;
            };
            bodies.push(FunctionBody::new(id, body));
        }
        debug_assert!(self.slots.undo.is_empty(), "no slot was settled");
        debug_assert!(self.keeps_what_is_called(), "a call of what is dropped");
        self.program.replace_bodies(bodies);
        self.retype();
        changed
    }

    /// Whether what each definition left as it was calls is kept too.
    fn keeps_what_is_called(&self) -> bool {
        let calls = |id: &FnId| self.loops.graph.calls[id.index()].iter();
        let mut kept = self.called.difference(&self.holding);
        kept.all(|id| calls(id).all(|callee| self.called.contains(callee)))
    }

    fn retype(&mut self) {
        for id in self.program.function_ids() {
            let (was, mut params) = (self.program.function(id).result, Vec::new());
            for at in 0..self.program.params(id).len() {
                let (slot, ty) = (self.param(id, at), self.program.params(id)[at]);
                params.push(self.held_type(slot, ty));
            }
            let result = self.held_type(self.result(id), was);
            if result != was || params != self.program.params(id) {
                self.program.retype_function(id, &params, result);
            }
        }
        let slots: Vec<Slot> = self.slots.held.keys().copied().collect();
        for slot in slots {
            if let Slot::Field(ctor, at) = slot {
                let ty = self.program.fields(ctor)[at];
                let retyped = self.held_type(Some(slot), ty);
                if retyped != ty {
                    self.program.retype_field(ctor, at, retyped);
                }
            }
        }
        // A row's fields are what its list's elements are.
        for ((list, len), row) in std::mem::take(&mut self.rows.rows) {
            let of = self.lists.get(list).expect("a row of a list");
            let element = self.program.fields(of.cons)[of.at()];
            for at in 0..len {
                if self.program.fields(row)[at] != element {
                    self.program.retype_field(row, at, element);
                }
            }
        }
    }

    /// The type of what `slot`, declared to hold `ty`, holds.
    fn held_type(&mut self, slot: Option<Slot>, ty: TypeId) -> TypeId {
        let held = slot.map_or(Held::List, |slot| self.slots.get(slot));
        match (held, self.lists.get(ty)) {
            (Held::Row(len), Some(of)) => {
                let row = self.rows.ctor(self.program, of, len);
                self.program.ctor(row).owner
            }
            _ => ty,
        }
    }

    /// The slot of `id`'s parameter `at`, where it may hold a row. What is
    /// recognised of a list keeps its body, so an element it is passed is
    /// held as the list's elements are.
    fn param(&self, id: FnId, at: usize) -> Option<Slot> {
        let params = self.program.params(id);
        let ty = params[at];
        self.lists.get(ty)?;
        if self.recognised.is_recognised(id) {
            let mut lists = params.iter().filter_map(|&list| self.lists.get(list));
            return lists.find(|of| of.element == ty).map(|of| of.slot());
        }
        self.is_own(id).then_some(Slot::Param(id, at))
    }

    fn result(&self, id: FnId) -> Option<Slot> {
        self.lists.get(self.program.function(id).result)?;
        let own = self.is_own(id) && !self.recognised.is_recognised(id);
        own.then_some(Slot::Result(id))
    }

    /// Whether every call of `id` is one the program makes.
    fn is_own(&self, id: FnId) -> bool {
        self.program.function(id).body().is_some() && id != self.program.entry()
    }

    fn definition(&mut self, id: FnId, body: Body) -> Body {
        self.current = id;
        self.reading.clear();
        self.changed = false;
        self.folded = false;
        self.written = 0;
        let arity = self.program.params(id).len();
        let mut locals = Vec::with_capacity(arity);
        for at in 0..arity {
            let (slot, ty) = (self.param(id, at), self.program.params(id)[at]);
            locals.push(self.read_slot(slot, ty, Atom(Local::at(at))));
        }
        let mut scope = Scope::at(arity);
        let value = self.body(body, &mut locals, &mut scope);
        let result = self.store(self.result(id), &value, &mut scope);
        copy::close(self.program, scope, result)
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
                Value::Row(Rc::new(held_row(of, local, len, vec![slot])))
            }
            _ => Value::Atom(local),
        }
    }

    /// Write `value` for `slot`, as the row or list the slot holds.
    fn store(&mut self, slot: Option<Slot>, value: &Value, scope: &mut Scope) -> Atom {
        let Some(slot) = slot else {
            return self.write(value, scope);
        };
        let row = self.row(value);
        let given = match (&row, value) {
            (_, Value::Nothing) => Held::Nothing,
            (Some(row), _) if fits(row) => Held::Row(row.elements.len()),
            _ => Held::List,
        };
        self.reading.insert(slot);
        match (self.slots.give(slot, given), row) {
            (Held::Row(_), Some(row)) => self.write_row(&row, scope),
            _ => self.write(value, scope),
        }
    }

    /// `value` as a row, where its elements are known.
    fn row(&mut self, value: &Value) -> Option<Rc<Row>> {
        match value {
            Value::Row(row) => Some(row.clone()),
            &Value::Known(known) => {
                let of = self.lists.get(self.program.constant(known).owner())?;
                let elements = self.elements(known, of.longest)?;
                let row = built_row(of, elements, Vec::new());
                Some(Rc::new(Row {
                    known: Some(known),
                    ..row
                }))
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
        let known = |element| Value::Known(self.program.intern_owned(element));
        Some(elements.iter().map(known).collect())
    }

    fn body(&mut self, body: Body, locals: &mut Vec<Value>, scope: &mut Scope) -> Value {
        let outer = locals.len();
        for binding in self.program.bindings(body.bindings).to_vec() {
            let value = self.expr(binding, locals, scope);
            locals.push(value);
        }
        let value = self.expr(body.tail, locals, scope);
        locals.truncate(outer);
        value
    }

    fn expr(&mut self, id: ExprId, locals: &mut Vec<Value>, scope: &mut Scope) -> Value {
        self.given_up |= !self.entered.is_empty() && self.written > WRITTEN;
        if self.given_up {
            return Value::Nothing;
        }
        let place = self.program.terms.place(id);
        let outer = self.program.terms.write_at(place);
        let value = match self.program.expr(id) {
            Expr::Atom(atom) => locals[atom.0.index()].clone(),
            Expr::Static(known) => Value::Known(known),
            Expr::Con(ctor, fields) => {
                let fields = self.values(fields, locals);
                self.construct(ctor, fields, scope)
            }
            Expr::Call(callee, args) => {
                let args = self.values(args, locals);
                self.call(id, callee, &args, scope)
            }
            Expr::Match(on, arms) => {
                let on = locals[on.0.index()].clone();
                self.match_(&on, arms, locals, scope)
            }
        };
        self.program.terms.resume(outer);
        value
    }

    fn values(&self, atoms: crate::Range, locals: &[Value]) -> Vec<Value> {
        let atoms = self.program.atoms(atoms).iter();
        atoms.map(|atom| locals[atom.0.index()].clone()).collect()
    }

    fn push(&mut self, scope: &mut Scope, expr: Expr) -> Atom {
        if !self.entered.is_empty() {
            self.written += 1;
        }
        copy::push(self.program, scope, expr)
    }

    fn push_call(&mut self, scope: &mut Scope, id: FnId, args: &[Atom]) -> Atom {
        self.reach(id);
        let args = self.program.terms.store_atoms(args.iter().copied());
        self.push(scope, Expr::Call(id, args))
    }

    fn push_con(&mut self, scope: &mut Scope, ctor: CtorId, fields: &[Atom]) -> Atom {
        let fields = self.program.terms.store_atoms(fields.iter().copied());
        self.push(scope, Expr::Con(ctor, fields))
    }

    fn construct(&mut self, ctor: CtorId, fields: Vec<Value>, scope: &mut Scope) -> Value {
        if let Some(of) = self.lists.get(self.program.ctor(ctor).owner) {
            if of.nil == ctor {
                return Value::Row(Rc::new(built_row(of, Vec::new(), Vec::new())));
            }
            if matches!(fields[of.recursive], Value::Nothing) {
                return Value::Nothing;
            }
            if let Some(rest) = self.row(&fields[of.recursive])
                && rest.elements.len() < of.longest
            {
                let mut elements = vec![fields[of.at()].clone()];
                elements.extend_from_slice(&rest.elements);
                return Value::Row(Rc::new(built_row(of, elements, rest.sources.clone())));
            }
            // One too long to be a row is written an element at a time.
            return Value::Atom(self.write_con(ctor, &fields, scope));
        }
        if !fields.is_empty()
            && let Some(known) = self.folded(&fields, |evaluator, fields, budget| {
                OwnedConstant::build(evaluator.program.type_info(), ctor, &fields, budget).ok()
            })
        {
            return known;
        }
        let written =
            (!fields.iter().any(holds_rows)).then(|| self.write_con(ctor, &fields, scope));
        Value::Built(Rc::new(Built {
            ctor,
            fields,
            written,
        }))
    }

    /// What `evaluate` makes of `values`, where all are constants.
    fn folded(
        &mut self,
        values: &[Value],
        evaluate: impl FnOnce(&Evaluator<'_>, Vec<OwnedConstant>, &mut Budget) -> Option<OwnedConstant>,
    ) -> Option<Value> {
        let known = values.iter().map(|value| match value {
            &Value::Known(known) => Some(owned(self.program.constant(known))),
            _ => None,
        });
        let known: Vec<OwnedConstant> = known.collect::<Option<_>>()?;
        let evaluator = Evaluator {
            program: self.program,
            operations: &self.recognised.operations,
        };
        let value = evaluate(&evaluator, known, &mut Budget::new(LIMITS))?;
        Some(Value::Known(self.program.intern_owned(&value)))
    }

    fn write_con(&mut self, ctor: CtorId, fields: &[Value], scope: &mut Scope) -> Atom {
        let mut written = Vec::with_capacity(fields.len());
        for (at, field) in fields.iter().enumerate() {
            let slot = self.lists.field(self.program, ctor, at);
            written.push(self.store(slot, field, scope));
        }
        self.push_con(scope, ctor, &written)
    }

    /// Write `value` where a list is held as a list.
    fn write(&mut self, value: &Value, scope: &mut Scope) -> Atom {
        match value {
            Value::Nothing => Atom(Local::at(0)),
            &Value::Atom(atom) => atom,
            &Value::Known(known) => self.write_known(known, scope),
            Value::Built(built) => built
                .written
                .unwrap_or_else(|| self.write_con(built.ctor, &built.fields, scope)),
            Value::Row(row) => {
                // It is better a list from the start.
                for &source in &row.sources {
                    self.slots.give(source, Held::List);
                }
                match row.known {
                    Some(known) => self.write_known(known, scope),
                    None => self.write_list(row.of, &row.elements, scope),
                }
            }
            Value::Element(element) => {
                let value = self.element(element, scope);
                self.write(&value, scope)
            }
            Value::From(from) => {
                let list = self.write(&Value::Row(from.row.clone()), scope);
                self.push_call(scope, from.drop, &[list, from.position])
            }
        }
    }

    /// Write a constant, taken apart where it holds a row.
    fn write_known(&mut self, known: ConstId, scope: &mut Scope) -> Atom {
        let constant = self.program.constant(known);
        let (ty, len) = (constant.owner(), constant.encoded().len());
        let slots = self.reached.entry(ty);
        let slots = slots.or_insert_with(|| self.lists.slots(self.program, ty));
        let slots = slots.clone();
        self.reading.extend(slots.iter().copied());
        if len > TAKEN_APART {
            for &slot in &*slots {
                self.slots.give(slot, Held::List);
            }
        }
        if slots.iter().all(|&slot| self.slots.get(slot) == Held::List) {
            return self.push(scope, Expr::Static(known));
        }
        if let Some(of) = self.lists.get(ty)
            && let Some(elements) = self.elements(known, TAKEN_APART)
        {
            return self.write_list(of, &elements, scope);
        }
        let (ctor, fields) = self.taken_apart(known);
        self.write_con(ctor, &fields, scope)
    }

    fn write_list(&mut self, of: List, elements: &[Value], scope: &mut Scope) -> Atom {
        let mut list = self.push_con(scope, of.nil, &[]);
        for element in elements.iter().rev() {
            let element = self.store(self.element_slot(of), element, scope);
            list = self.push_con(scope, of.cons, &of.fields(element, list));
        }
        list
    }

    fn element_slot(&self, of: List) -> Option<Slot> {
        self.lists.get(of.element).map(|_| of.slot())
    }

    /// The constructor of a constant and what it holds.
    fn taken_apart(&mut self, known: ConstId) -> (CtorId, Vec<Value>) {
        let parts = self
            .program
            .constant(known)
            .parts(&mut Budget::unlimited())
            .expect("a constant can be taken apart");
        let known = |field| Value::Known(self.program.intern_owned(field));
        (parts.ctor, parts.fields.iter().map(known).collect())
    }

    fn write_row(&mut self, row: &Row, scope: &mut Scope) -> Atom {
        self.changed = true;
        if let Some(written) = row.written {
            return written;
        }
        let slot = self.element_slot(row.of);
        let mut elements = Vec::with_capacity(row.elements.len());
        for element in &row.elements {
            elements.push(self.store(slot, element, scope));
        }
        let ctor = self.rows.ctor(self.program, row.of, elements.len());
        self.push_con(scope, ctor, &elements)
    }

    /// Read an element out of the row that holds it.
    fn element(&mut self, element: &Element, scope: &mut Scope) -> Value {
        let &Element { of, row, len, at } = element;
        let ctor = self.rows.ctor(self.program, of, len);
        let arm = self.reading_arm(ctor, Atom(Local::at(scope.level + at)));
        let arms = self.program.terms.store_arms(&[arm]);
        let read = self.push(scope, Expr::Match(row, arms));
        self.read_slot(self.element_slot(of), of.element, read)
    }

    /// The arm of `ctor` that comes to `value`.
    fn reading_arm(&mut self, ctor: CtorId, value: Atom) -> Arm {
        let tail = self.program.terms.push(Expr::Atom(value));
        let body = self.program.terms.store_body(&[], tail);
        Arm { ctor, body }
    }

    fn match_(
        &mut self,
        on: &Value,
        arms: crate::Range,
        locals: &mut Vec<Value>,
        scope: &mut Scope,
    ) -> Value {
        let (ctor, fields) = match on {
            Value::Nothing => return Value::Nothing,
            Value::Element(element) => {
                let on = self.element(element, scope);
                return self.match_(&on, arms, locals, scope);
            }
            Value::Built(built) => (built.ctor, built.fields.clone()),
            &Value::Known(known) => self.taken_apart(known),
            Value::Row(row) if row.elements.is_empty() => (row.of.nil, Vec::new()),
            Value::Row(row) => {
                let rest = built_row(row.of, row.elements[1..].to_vec(), row.sources.clone());
                let rest = Value::Row(Rc::new(rest));
                let fields = row.of.fields(row.elements[0].clone(), rest);
                (row.of.cons, fields.into())
            }
            Value::From(from) => {
                if let Some(found) = self.found(from, arms, locals, scope) {
                    return found;
                }
                let on = self.write(on, scope);
                return self.asked(on, arms, locals, scope);
            }
            &Value::Atom(on) => return self.asked(on, arms, locals, scope),
        };
        // What the other arms call and store is not seen.
        self.folded |= self.program.arms(arms).len() > 1;
        self.arm(arms, ctor, fields, locals, scope)
    }

    /// What the arm of `ctor` comes to for `fields`.
    fn arm(
        &mut self,
        arms: crate::Range,
        ctor: CtorId,
        fields: Vec<Value>,
        locals: &mut Vec<Value>,
        scope: &mut Scope,
    ) -> Value {
        let mut arms = self.program.arms(arms).iter();
        let arm = arms.find(|arm| arm.ctor == ctor);
        let body = arm.expect("an arm for each constructor").body;
        let outer = locals.len();
        locals.extend(fields);
        let value = self.body(body, locals, scope);
        locals.truncate(outer);
        value
    }

    /// Match on a value only running the program finds.
    fn asked(
        &mut self,
        on: Atom,
        arms: crate::Range,
        locals: &mut Vec<Value>,
        scope: &mut Scope,
    ) -> Value {
        let mut ended = Vec::new();
        for Arm { ctor, .. } in self.program.arms(arms).to_vec() {
            let mut inner = Scope::at(scope.level);
            let mut fields = Vec::new();
            for at in 0..self.program.fields(ctor).len() {
                let slot = self.lists.field(self.program, ctor, at);
                let (ty, local) = (self.program.fields(ctor)[at], Atom(Local::at(inner.level)));
                fields.push(self.read_slot(slot, ty, local));
                inner.level += 1;
            }
            let value = self.arm(arms, ctor, fields, locals, &mut inner);
            ended.push((ctor, inner, value));
        }
        self.joined(on, ended, scope)
    }

    /// A match on `on` whose arms come to what `ended` says: a row where
    /// all are rows of one length.
    fn joined(&mut self, on: Atom, ended: Vec<(CtorId, Scope, Value)>, scope: &mut Scope) -> Value {
        let mut held = Held::Nothing;
        let mut row = None;
        let mut sources = Vec::new();
        for (_, inner, value) in &ended {
            if matches!(value, Value::Nothing) || self.never(inner, value) {
                continue;
            }
            if let Some(found) = self.row(value).filter(|row| fits(row)) {
                held = held.or(Held::Row(found.elements.len()));
                sources.extend_from_slice(&found.sources);
                row = Some(found.of);
            } else {
                held = Held::List;
            }
        }
        let nothing = |(_, _, value): &(_, _, Value)| matches!(value, Value::Nothing);
        let unseen = held == Held::Nothing && ended.iter().any(nothing);
        let is_row = matches!(held, Held::Row(_));
        let mut arms = Vec::new();
        for (ctor, mut inner, value) in ended {
            let result = match self.row(&value).filter(|_| is_row) {
                Some(row) => self.write_row(&row, &mut inner),
                None => self.write(&value, &mut inner),
            };
            let body = copy::close(self.program, inner, result);
            arms.push(Arm { ctor, body });
        }
        let arms = self.program.terms.store_arms(&arms);
        let result = self.push(scope, Expr::Match(on, arms));
        match (held, row) {
            (Held::Row(len), Some(of)) => Value::Row(Rc::new(held_row(of, result, len, sources))),
            _ if unseen => Value::Nothing,
            _ => Value::Atom(result),
        }
    }

    /// Whether `value` is a call written last in `scope` that never returns
    /// and is never left out. A pure one is left out once nothing reads the
    /// match it is in, as nothing reads a list whose length is known.
    fn never(&self, scope: &Scope, value: &Value) -> bool {
        matches!((value, scope.bindings.last()), (Value::Atom(atom), Some(&last))
            if atom.0.index() + 1 == scope.level
                && matches!(self.program.expr(last), Expr::Call(callee, _)
                    if self.program.ctors(self.program.function(callee).result).is_empty()
                        && !self.is_pure(callee)))
    }

    fn is_pure(&self, id: FnId) -> bool {
        let Loops { graph, pure, .. } = &self.loops;
        pure.get_or_init(|| graph.pure(self.program, &self.recognised))[id.index()]
    }

    /// A match on a row from a position on, as whether there is an element
    /// there and which: its first arm reads nothing after the element.
    fn found(
        &mut self,
        from: &From,
        arms: crate::Range,
        locals: &mut Vec<Value>,
        scope: &mut Scope,
    ) -> Option<Value> {
        let of = from.row.of;
        let some = self
            .program
            .arms(arms)
            .iter()
            .find(|arm| arm.ctor == of.cons)?;
        let exprs = crate::walk::within(self.program, some.body);
        if crate::walk::reads(self.program, exprs, locals.len() + of.recursive) > 0 {
            return None;
        }
        let nat = self.program.params(from.drop)[1];
        let (below, within, beyond) = self.comparison(nat, |operation| match operation {
            Operation::LessThan { yes, no } => Some((yes, no)),
            _ => None,
        })?;
        let picked = self.picked(from, nat, scope)?;
        let len = from.row.elements.len();
        let on = self.compared(below, from.position, (nat, len), scope)?;
        let mut ended = Vec::new();
        for (answer, ctor, fields) in [
            (within, of.cons, of.fields(picked, Value::Nothing).into()),
            (beyond, of.nil, Vec::new()),
        ] {
            let mut inner = Scope::at(scope.level);
            let value = self.arm(arms, ctor, fields, locals, &mut inner);
            ended.push((answer, inner, value));
        }
        ended.sort_unstable_by_key(|&(answer, ..)| answer);
        self.changed = true;
        Some(self.joined(on, ended, scope))
    }

    /// The element of a row at a position in it. Each is written before the
    /// tests of the position, which leaves them branches around nothing.
    fn picked(&mut self, from: &From, nat: TypeId, scope: &mut Scope) -> Option<Value> {
        let (equals, equal, unequal) = self.comparison(nat, |operation| match operation {
            Operation::Equals { yes, no } => Some((yes, no)),
            _ => None,
        })?;
        let of = from.row.of;
        let slot = self.element_slot(of);
        let mut elements = Vec::new();
        for element in &from.row.elements {
            elements.push(self.store(slot, element, scope));
        }
        let mut picked = elements.pop()?;
        for (at, element) in elements.into_iter().enumerate().rev() {
            let on = self.compared(equals, from.position, (nat, at), scope)?;
            let mut arms = [(equal, element), (unequal, picked)]
                .map(|(answer, value)| self.reading_arm(answer, value));
            arms.sort_unstable_by_key(|arm| arm.ctor);
            let arms = self.program.terms.store_arms(&arms);
            picked = self.push(scope, Expr::Match(on, arms));
        }
        Some(self.read_slot(slot, of.element, picked))
    }

    /// The definition recognised as the comparison of numbers of type `nat`
    /// that `which` tells, and its answers where it holds and where not.
    fn comparison(
        &self,
        nat: TypeId,
        which: fn(Operation) -> Option<(CtorId, CtorId)>,
    ) -> Option<(FnId, CtorId, CtorId)> {
        let mut operations = self.recognised.operations.iter().enumerate();
        operations.find_map(|(at, &operation)| {
            let ((yes, no), id) = (which(operation?)?, FnId::at(at));
            (self.program.params(id) == [nat, nat]).then_some((id, yes, no))
        })
    }

    fn compared(
        &mut self,
        comparison: FnId,
        position: Atom,
        (nat, with): (TypeId, usize),
        scope: &mut Scope,
    ) -> Option<Atom> {
        let with = self.number(nat, with)?;
        let with = self.push(scope, Expr::Static(with));
        Some(self.push_call(scope, comparison, &[position, with]))
    }

    fn number(&mut self, nat: TypeId, value: usize) -> Option<ConstId> {
        let value = u64::try_from(value).ok()?;
        self.program.intern_number(nat, value).ok()
    }

    fn call(&mut self, id: ExprId, callee: FnId, args: &[Value], scope: &mut Scope) -> Value {
        if let Some(operation) = self.recognised.sequences[callee.index()]
            && let Some(value) = self.operation(operation, callee, args, scope)
        {
            self.folded = true;
            return value;
        }
        if !self.entered.is_empty()
            && let Some(known) = self.folded(args, |evaluator, args, budget| {
                evaluator.call(callee, args, budget).ok()
            })
        {
            return known;
        }
        if let Some(value) = self.written_out(id, callee, args, scope) {
            return value;
        }
        // What a loop runs takes the time, and each round would hold a copy.
        self.given_up |= !self.entered.is_empty() && self.loops.looping[callee.index()];
        let mut passed = Vec::with_capacity(args.len());
        for (at, arg) in args.iter().enumerate() {
            passed.push(self.store(self.param(callee, at), arg, scope));
        }
        let result = self.push_call(scope, callee, &passed);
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
        scope: &mut Scope,
    ) -> Option<Value> {
        if args.iter().any(|arg| matches!(arg, Value::Nothing)) {
            return None;
        }
        let row = self.row(&args[0])?;
        let place = match args.get(1).map(|arg| self.measure(arg)) {
            Some(Measure::Number(place)) => Some(place),
            _ => None,
        };
        let mut found = built_row(row.of, row.elements.clone(), row.sources.clone());
        match operation {
            SequenceOperation::Length => {
                let nat = self.program.function(callee).result;
                return Some(Value::Known(self.number(nat, row.elements.len())?));
            }
            SequenceOperation::Append => found.elements.push(args[1].clone()),
            SequenceOperation::Prepend | SequenceOperation::ReverseOnto => {
                if row.elements.is_empty() {
                    return Some(args[1].clone());
                }
                if matches!(operation, SequenceOperation::ReverseOnto) {
                    found.elements.reverse();
                }
                let second = self.row(&args[1])?;
                found.elements.extend_from_slice(&second.elements);
                found.sources.extend_from_slice(&second.sources);
            }
            SequenceOperation::Take => found.elements.truncate(place?),
            SequenceOperation::Drop => {
                let Some(count) = place else {
                    return self.dropped(row, callee, &args[1], scope);
                };
                found.elements.drain(..count.min(row.elements.len()));
            }
            SequenceOperation::Replace => {
                if let Some(element) = found.elements.get_mut(place?) {
                    *element = args[2].clone();
                }
            }
        }
        (found.elements.len() <= row.of.longest).then(|| Value::Row(Rc::new(found)))
    }

    /// `row` from `position` on, which only running the program finds.
    fn dropped(
        &mut self,
        row: Rc<Row>,
        drop: FnId,
        position: &Value,
        scope: &mut Scope,
    ) -> Option<Value> {
        let compared = (1..=COMPARED).contains(&row.elements.len()) && row.known.is_none();
        compared.then(|| {
            let position = self.write(position, scope);
            Value::From(Rc::new(From {
                row,
                position,
                drop,
            }))
        })
    }

    /// A call written out as what it comes to, where that reads a row or
    /// builds one.
    fn written_out(
        &mut self,
        id: ExprId,
        callee: FnId,
        args: &[Value],
        scope: &mut Scope,
    ) -> Option<Value> {
        let known: Vec<Measure> = args.iter().map(|arg| self.measure(arg)).collect();
        let mut entered = self.entered.iter().rev();
        if let Some((_, before)) = entered.find(|(id, _)| *id == callee) {
            self.given_up |= !nearer(before, &known);
            return Some(self.enter(callee, known, args, scope));
        }
        let is_walk = self.loops.recursive[callee.index()];
        if !self.is_worth_writing(callee, &known)
            || args.iter().any(|arg| matches!(arg, Value::Nothing))
            || is_walk && self.held(Slot::Walk(id)) == Held::List
        {
            return None;
        }
        let nested = !self.entered.is_empty();
        // A walk over a constant that builds no row is as well left a loop.
        let reads = nested || args.iter().any(holds_unknown);
        let built = self.lists.get(self.program.function(callee).result);
        if !reads && built.is_none() {
            return None;
        }
        let (bindings, level) = (scope.bindings.len(), scope.level);
        let learned = self.slots.undo.len();
        let (written, changed) = (self.written, self.changed);
        let value = self.enter(callee, known, args, scope);
        if nested || !self.given_up && (reads || self.row(&value).is_some_and(|row| fits(&row))) {
            self.changed = true;
            return Some(if is_walk { built_by(id, value) } else { value });
        }
        self.given_up = false;
        self.written = written;
        self.changed = changed;
        self.slots.take_back(learned);
        scope.bindings.truncate(bindings);
        scope.level = level;
        if is_walk {
            self.slots.give(Slot::Walk(id), Held::List);
        }
        None
    }

    /// Whether knowing `known` of what `id` is passed may leave less to do
    /// where a call of it is written out.
    fn is_worth_writing(&self, id: FnId, known: &[Measure]) -> bool {
        let Some(longest) = known.iter().copied().filter_map(length).max() else {
            return false;
        };
        let Some(body) = self.program.function(id).body() else {
            return false;
        };
        if self.recognised.is_recognised(id) || id == self.current {
            return false;
        }
        let numbers = known.iter().any(|it| matches!(it, Measure::Number(_)));
        if self.loops.recursive[id.index()] {
            // One that calls itself twice would grow by that at each round.
            let calls = self.loops.graph.calls[id.index()].iter();
            return (longest > 0 || numbers) && calls.filter(|&&callee| callee == id).count() < 2;
        }
        longest > 0
            && (numbers || known.contains(&Measure::Length(0)))
            && crate::inline::cost(self.program, body) <= INLINED
    }

    fn enter(&mut self, id: FnId, known: Vec<Measure>, args: &[Value], scope: &mut Scope) -> Value {
        self.written += 1;
        self.given_up |= self.entered.len() > DEEPEST;
        let body = self.program.function(id).body();
        self.entered.push((id, known));
        let value = self.body(body.expect("a body"), &mut args.to_vec(), scope);
        self.entered.pop();
        value
    }

    fn measure(&self, value: &Value) -> Measure {
        let small = |number: &num_bigint::BigUint| usize::try_from(number).unwrap_or(usize::MAX);
        match value {
            Value::Row(row) => Measure::Length(row.elements.len()),
            &Value::Known(known) => {
                let constant = self.program.constant(known);
                match (constant.view(), self.lists.get(constant.owner())) {
                    (ConstantView::Natural(number), _) => {
                        Measure::Number(small(&number.to_biguint()))
                    }
                    (ConstantView::Spine(spine), Some(of))
                        if small(&spine.length()) <= of.longest =>
                    {
                        Measure::Length(small(&spine.length()))
                    }
                    _ => Measure::Unknown,
                }
            }
            _ => Measure::Unknown,
        }
    }
}

const fn length(known: Measure) -> Option<usize> {
    match known {
        Measure::Length(len) => Some(len),
        _ => None,
    }
}

/// Whether a walk that was passed `before` and is now passed `now` is
/// nearer its end: it has less of a list or fewer rounds left, or is at a
/// later position of a list that it goes on with as it was.
fn nearer(before: &[Measure], now: &[Measure]) -> bool {
    let passed = || before.iter().copied().zip(now.iter().copied());
    let kept = passed().filter(|(before, now)| before == now);
    let longest = kept.filter_map(|(_, now)| length(now)).max().unwrap_or(0);
    passed().any(|known| match known {
        (Measure::Length(before), Measure::Length(now)) => now < before,
        (Measure::Number(before), Measure::Number(now)) => {
            now < before && now < LONGEST || now > before && now <= longest
        }
        _ => false,
    })
}

/// Whether `value` is a row with an element only running the program finds.
fn holds_unknown(value: &Value) -> bool {
    let known = |element: &Value| matches!(element, Value::Known(_));
    matches!(value, Value::Row(row) if !row.elements.iter().all(known))
}

/// `value`, a row only where the walk called at `id` is written out.
fn built_by(id: ExprId, value: Value) -> Value {
    match value {
        Value::Row(row) => {
            let mut row = Row::clone(&row);
            row.sources.push(Slot::Walk(id));
            Value::Row(Rc::new(row))
        }
        value => value,
    }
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

fn fits(row: &Row) -> bool {
    (1..=row.of.longest).contains(&row.elements.len())
}

const fn built_row(of: List, elements: Vec<Value>, sources: Vec<Slot>) -> Row {
    Row {
        of,
        elements,
        written: None,
        known: None,
        sources,
    }
}

/// The row of `len` elements held in `row`.
fn held_row(of: List, row: Atom, len: usize, sources: Vec<Slot>) -> Row {
    let element = |at| Value::Element(Rc::new(Element { of, row, len, at }));
    Row {
        written: Some(row),
        ..built_row(of, (0..len).map(element).collect(), sources)
    }
}

fn owned(value: crate::Constant<'_>) -> OwnedConstant {
    value
        .to_owned(&mut Budget::unlimited())
        .expect("an unlimited budget")
}
