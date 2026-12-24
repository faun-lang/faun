//! Writing definitions out with rows in place of short lists.

use super::super::budget::{Budget, FoldLimits};
use super::super::constant::OwnedConstant;
use super::super::copy::{self, Scope};
use super::super::evaluate::Evaluator;
use super::super::facts::Recognised;
use super::super::{Arm, Atom, Body, ConstId, ConstantView, Local, Operation, SequenceOperation};
use super::*;

/// The longest row an element of is found by comparing its position with
/// each. A longer one is kept as a list.
const COMPARED: usize = 4;

/// The most expressions one walk is written out to.
const WRITTEN: usize = 2048;

/// The costliest definition written where it is called for the positions
/// it is passed.
const INLINED: usize = 512;

/// The most expressions all that is written out in one definition comes to.
const GROWN: usize = 4 * WRITTEN;

/// The most calls that run a loop in one walk written out.
const LOOPS: usize = 1;

/// The most expressions written out for each element that is then read or
/// replaced with no list in memory. Beyond that a walk spends its time on
/// other work, and each round of it would be written again.
const FOR_EACH: usize = 16;

/// The longest encoding of a constant taken apart to store what it holds
/// as rows.
const TAKEN_APART: usize = 4096;

/// What working out one call on constants may cost.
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
    written: Option<Atom>,
}

#[derive(Clone)]
struct Row {
    list: TypeId,
    elements: Vec<Value>,
    /// The row and the list it was read or built as.
    row: Option<Atom>,
    known: Option<ConstId>,
    /// The slots that hold a row only so that this need not be a list.
    sources: Vec<Slot>,
}

struct Element {
    list: TypeId,
    row: Atom,
    len: usize,
    at: usize,
}

struct From {
    row: Rc<Row>,
    position: Atom,
    drop: FnId,
}

/// A definition being written where it is called.
struct Entered {
    id: FnId,
    /// What is known of each argument.
    known: Vec<Option<Measure>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Measure {
    Number(ConstId),
    Length(usize),
}

pub(super) struct Writer<'a> {
    program: &'a mut Program,
    lists: Lists,
    recognised: Recognised,
    recursive: Vec<bool>,
    /// The definitions that run a loop.
    looping: Vec<bool>,
    slots: Slots,
    rows: RowTypes,
    called: HashSet<FnId>,
    entered: Vec<Entered>,
    /// Set where a walk being written out turned out not to end.
    endless: bool,
    written: usize,
    /// How many elements of rows have been read, added or replaced.
    served: usize,
    /// How many calls that run a loop have been written.
    loops: usize,
    /// How much was written out in the definition being written.
    grown: usize,
    /// What the definition being written read, and whether it holds rows.
    read: HashSet<Slot>,
    current: FnId,
    changed: bool,
}

impl<'a> Writer<'a> {
    pub(super) fn new(program: &'a mut Program, lists: Lists) -> Self {
        let recognised = program.recognised().clone();
        let graph = crate::calls::Graph::new(program);
        let (recursive, looping) = (graph.recursive(), graph.looping(&recognised));
        let current = program.entry();
        Self {
            program,
            lists,
            recognised,
            recursive,
            looping,
            slots: Slots::default(),
            rows: RowTypes::default(),
            called: HashSet::default(),
            entered: Vec::new(),
            endless: false,
            written: 0,
            served: 0,
            loops: 0,
            grown: 0,
            read: HashSet::default(),
            current,
            changed: false,
        }
    }

    /// Note the calls from definitions that store no list, which nothing
    /// here reads.
    pub(super) fn enter(&mut self, reached: &[bool], involved: &[FnId]) {
        self.called.insert(self.program.entry());
        let within: HashSet<FnId> = involved.iter().copied().collect();
        for id in self.program.function_ids() {
            if reached[id.index()]
                && !within.contains(&id)
                && let Some(body) = self.program.function(id).body()
            {
                for expr in crate::walk::within(self.program, body) {
                    if let Expr::Call(callee, _) = self.program.expr(expr) {
                        self.called.insert(callee);
                    }
                }
            }
        }
    }

    /// Write every definition until no slot changes, keeping none of what
    /// is written.
    pub(super) fn settle(&mut self, involved: &[FnId]) {
        let mut read: HashMap<FnId, HashSet<Slot>> = HashMap::default();
        let mut stale: HashSet<FnId> = involved.iter().copied().collect();
        loop {
            while self.pass(involved, &mut stale, &mut read) {}
            // What nothing was ever stored in is read only where a call never
            // returns, and what follows is kept as it is.
            let empty: HashSet<Slot> = read
                .values()
                .flatten()
                .copied()
                .filter(|&slot| {
                    self.slots.get(slot) == Held::Nothing && !matches!(slot, Slot::Walk(_))
                })
                .collect();
            if empty.is_empty() {
                return;
            }
            for &slot in &empty {
                self.slots.give(slot, Held::List);
            }
            stale.extend(readers(&read, &empty));
        }
    }

    /// Write each definition in `stale` once, and answer whether any was.
    fn pass(
        &mut self,
        involved: &[FnId],
        stale: &mut HashSet<FnId>,
        read: &mut HashMap<FnId, HashSet<Slot>>,
    ) -> bool {
        let mut wrote = false;
        for &id in involved {
            if !self.called.contains(&id) || !stale.remove(&id) {
                continue;
            }
            wrote = true;
            self.slots.undo.clear();
            let mark = self.program.terms.mark();
            self.definition(id);
            self.program.terms.rewind(mark);
            read.insert(id, std::mem::take(&mut self.read));
            let changed: HashSet<Slot> = self.slots.undo.iter().map(|&(slot, _)| slot).collect();
            if !changed.is_empty() {
                stale.extend(readers(read, &changed));
            }
        }
        wrote
    }

    /// Write every definition that holds rows, and give each slot of one
    /// its type. A definition nothing calls any more would hold lists where
    /// rows are now, so it is left calling itself for a sweep to drop.
    pub(super) fn finish(mut self, involved: &[FnId]) -> Vec<FnId> {
        let mut bodies = Vec::new();
        let mut uncalled = Vec::new();
        for &id in involved {
            if !self.called.contains(&id) {
                uncalled.push(id);
                continue;
            }
            let mark = self.program.terms.mark();
            self.changed = false;
            let body = self.definition(id);
            if self.changed {
                bodies.push(FunctionBody::new(id, body));
            } else {
                self.program.terms.rewind(mark);
            }
        }
        let changed: Vec<FnId> = bodies.iter().map(|body| body.function).collect();
        if changed.is_empty() {
            return changed;
        }
        for id in uncalled {
            let args = (0..self.program.params(id).len()).map(|at| Atom(Local::at(at)));
            let args = self.program.terms.store_atoms(args);
            let again = self.program.terms.push(Expr::Call(id, args));
            let body = self.program.terms.store_body(&[], again);
            bodies.push(FunctionBody::new(id, body));
        }
        self.program.replace_bodies(bodies);
        self.retype();
        changed
    }

    fn retype(&mut self) {
        for id in self.program.function_ids() {
            let params: Vec<TypeId> = (0..self.program.params(id).len())
                .map(|at| {
                    let ty = self.program.params(id)[at];
                    self.param(id, at)
                        .map_or(ty, |slot| self.held_type(slot, ty))
                })
                .collect();
            let result = self.program.function(id).result;
            let retyped = self
                .result(id)
                .map_or(result, |slot| self.held_type(slot, result));
            if retyped != result || params != self.program.params(id) {
                self.program.retype_function(id, &params, retyped);
            }
        }
        let fields: Vec<(CtorId, usize)> = self
            .slots
            .held
            .keys()
            .filter_map(|&slot| match slot {
                Slot::Field(ctor, at) => Some((ctor, at)),
                _ => None,
            })
            .collect();
        for (ctor, at) in fields {
            let ty = self.program.fields(ctor)[at];
            let retyped = self.held_type(Slot::Field(ctor, at), ty);
            if retyped != ty {
                self.program.retype_field(ctor, at, retyped);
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
    fn held_type(&mut self, slot: Slot, ty: TypeId) -> TypeId {
        match (self.slots.get(slot), self.lists.get(ty)) {
            (Held::Row(len), Some(of)) => {
                let row = self.rows.ctor(self.program, (ty, of), len);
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
        if self.program.function(id).body().is_none() || id == self.program.entry() {
            return None;
        }
        if self.recognised.is_recognised(id) {
            return params.iter().find_map(|&list| {
                let of = self.lists.get(list)?;
                (of.element == ty).then_some(Slot::Field(of.cons, of.at()))
            });
        }
        Some(Slot::Param(id, at))
    }

    fn result(&self, id: FnId) -> Option<Slot> {
        self.lists.get(self.program.function(id).result)?;
        let own = self.program.function(id).body().is_some()
            && id != self.program.entry()
            && !self.recognised.is_recognised(id);
        own.then_some(Slot::Result(id))
    }

    fn definition(&mut self, id: FnId) -> Body {
        self.current = id;
        self.read.clear();
        self.entered.clear();
        self.written = 0;
        self.grown = 0;
        let arity = self.program.params(id).len();
        let mut locals: Vec<Value> = (0..arity)
            .map(|at| {
                let local = Atom(Local::at(at));
                let ty = self.program.params(id)[at];
                self.read_slot(self.param(id, at), ty, local)
            })
            .collect();
        let body = self
            .program
            .function(id)
            .body()
            .expect("a definition with a body");
        let mut scope = Scope::at(arity);
        let value = self.body(body, &mut locals, &mut scope);
        let result = match self.result(id) {
            Some(slot) => self.store(slot, &value, &mut scope),
            None => self.write(&value, &mut scope),
        };
        copy::close(self.program, scope, result)
    }

    fn held(&mut self, slot: Slot) -> Held {
        self.read.insert(slot);
        self.slots.get(slot)
    }

    /// What a value of type `ty` read from `slot` as `local` is.
    fn read_slot(&mut self, slot: Option<Slot>, ty: TypeId, local: Atom) -> Value {
        let Some(slot) = slot else {
            return Value::Atom(local);
        };
        match self.held(slot) {
            Held::Nothing => Value::Nothing,
            Held::List => Value::Atom(local),
            Held::Row(len) => {
                self.changed = true;
                Value::Row(Rc::new(held_row(ty, local, len, vec![slot])))
            }
        }
    }

    /// Store `value` in `slot`, as the row or list the slot holds.
    fn store(&mut self, slot: Slot, value: &Value, scope: &mut Scope) -> Atom {
        let row = self.row(value);
        let given = match (&row, value) {
            (_, Value::Nothing) => Held::Nothing,
            (Some(row), _) if self.fits(row) => Held::Row(row.elements.len()),
            _ => Held::List,
        };
        self.read.insert(slot);
        match (self.slots.give(slot, given), row) {
            (Held::Row(_), Some(row)) => self.write_row(&row, scope),
            _ => self.write(value, scope),
        }
    }

    fn fits(&self, row: &Row) -> bool {
        let of = self.lists.get(row.list).expect("a row of a list");
        (1..=of.longest).contains(&row.elements.len())
    }

    /// `value` as a row, where its elements are known.
    fn row(&mut self, value: &Value) -> Option<Rc<Row>> {
        match value {
            Value::Row(row) => Some(row.clone()),
            &Value::Known(known) => {
                let constant = self.program.constant(known);
                let list = constant.owner();
                let of = self.lists.get(list)?;
                let ConstantView::Spine(spine) = constant.view() else {
                    return None;
                };
                if spine.length() > num_bigint::BigUint::from(of.longest) {
                    return None;
                }
                let elements: Vec<OwnedConstant> = spine
                    .elements()
                    .iter()
                    .map(|fields| owned(fields[0]))
                    .collect();
                let elements = elements
                    .iter()
                    .map(|element| Value::Known(self.program.intern_owned(element)))
                    .collect();
                Some(Rc::new(Row {
                    list,
                    elements,
                    row: None,
                    known: Some(known),
                    sources: Vec::new(),
                }))
            }
            _ => None,
        }
    }

    fn body(&mut self, body: Body, locals: &mut Vec<Value>, scope: &mut Scope) -> Value {
        let outer = locals.len();
        for binding in self.program.bindings(body.bindings).to_vec() {
            if self.endless {
                break;
            }
            let value = self.expr(binding, locals, scope);
            locals.push(value);
        }
        let value = if self.endless {
            Value::Nothing
        } else {
            self.expr(body.tail, locals, scope)
        };
        locals.truncate(outer);
        value
    }

    fn expr(&mut self, id: ExprId, locals: &mut Vec<Value>, scope: &mut Scope) -> Value {
        let line = self.program.terms.line(id);
        let outer = self.program.terms.write_at(line);
        let value = match self.program.expr(id) {
            Expr::Atom(atom) => locals[atom.0.index()].clone(),
            Expr::Static(known) => Value::Known(known),
            Expr::Con(ctor, fields) => {
                let fields = self.values(fields, locals);
                self.construct(ctor, fields, scope)
            }
            Expr::Call(callee, args) => {
                let args = self.values(args, locals);
                self.call(id, callee, args, scope)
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
        self.program
            .atoms(atoms)
            .iter()
            .map(|atom| locals[atom.0.index()].clone())
            .collect()
    }

    fn push(&mut self, scope: &mut Scope, expr: Expr) -> Atom {
        self.written += 1;
        if self.written > WRITTEN && !self.entered.is_empty() {
            self.endless = true;
        }
        copy::push(self.program, scope, expr)
    }

    fn construct(&mut self, ctor: CtorId, fields: Vec<Value>, scope: &mut Scope) -> Value {
        let list = self.program.ctor(ctor).owner;
        if let Some(of) = self.lists.get(list) {
            if of.nil == ctor {
                return Value::Row(Rc::new(built_row(list, Vec::new(), Vec::new())));
            }
            if matches!(fields[of.recursive], Value::Nothing) {
                return Value::Nothing;
            }
            if let Some(rest) = self.row(&fields[of.recursive])
                && rest.elements.len() < of.longest
            {
                self.served += 1;
                let mut elements = vec![fields[of.at()].clone()];
                elements.extend_from_slice(&rest.elements);
                return Value::Row(Rc::new(built_row(list, elements, rest.sources.clone())));
            }
        }
        if !fields.is_empty()
            && let Some(known) = self.known_con(ctor, &fields)
        {
            return Value::Known(known);
        }
        if fields.iter().any(holds_rows) {
            return Value::Built(Rc::new(Built {
                ctor,
                fields,
                written: None,
            }));
        }
        let written = Some(self.write_con(ctor, &fields, scope));
        Value::Built(Rc::new(Built {
            ctor,
            fields,
            written,
        }))
    }

    /// A constructor of constants, as a constant.
    fn known_con(&mut self, ctor: CtorId, fields: &[Value]) -> Option<ConstId> {
        let fields: Option<Vec<OwnedConstant>> =
            fields.iter().map(|field| self.known(field)).collect();
        let value = OwnedConstant::build(
            self.program.type_info(),
            ctor,
            &fields?,
            &mut Budget::new(LIMITS),
        );
        Some(self.program.intern_owned(&value.ok()?))
    }

    fn known(&self, value: &Value) -> Option<OwnedConstant> {
        match value {
            &Value::Known(known) => Some(owned(self.program.constant(known))),
            _ => None,
        }
    }

    fn write_con(&mut self, ctor: CtorId, fields: &[Value], scope: &mut Scope) -> Atom {
        let fields: Vec<Atom> = (0..fields.len())
            .map(|at| self.write_field(ctor, at, &fields[at], scope))
            .collect();
        let fields = self.program.terms.store_atoms(fields.into_iter());
        self.push(scope, Expr::Con(ctor, fields))
    }

    fn write_field(&mut self, ctor: CtorId, at: usize, value: &Value, scope: &mut Scope) -> Atom {
        if self.lists.field(self.program, ctor, at).is_some() {
            self.store(Slot::Field(ctor, at), value, scope)
        } else {
            self.write(value, scope)
        }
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
            Value::Row(row) => self.write_list(row, scope),
            Value::Element(element) => {
                let value = self.element(element, scope);
                self.write(&value, scope)
            }
            Value::From(from) => {
                let list = self.write_list(&from.row, scope);
                let args = self
                    .program
                    .terms
                    .store_atoms([list, from.position].into_iter());
                self.push(scope, Expr::Call(from.drop, args))
            }
        }
    }

    /// Write a constant, taken apart where it holds a list that may be a
    /// row.
    fn write_known(&mut self, known: ConstId, scope: &mut Scope) -> Atom {
        let constant = self.program.constant(known);
        let ty = constant.owner();
        let reached = self.lists.reaches[ty.index()].clone();
        self.read.extend(reached.iter().copied());
        if reached
            .iter()
            .all(|&slot| self.slots.get(slot) == Held::List)
        {
            return self.push(scope, Expr::Static(known));
        }
        if constant.encoded().len() > TAKEN_APART {
            for &slot in &*reached {
                self.slots.give(slot, Held::List);
            }
            return self.push(scope, Expr::Static(known));
        }
        if let TypeShape::Sequence {
            empty,
            push,
            recursive,
            ..
        } = type_shape(self.program, ty)
            && let ConstantView::Spine(spine) = constant.view()
        {
            let elements: Vec<OwnedConstant> = spine
                .elements()
                .iter()
                .map(|fields| owned(fields[0]))
                .collect();
            let none = self.program.terms.store_atoms([].into_iter());
            let mut list = self.push(scope, Expr::Con(empty, none));
            for element in elements.iter().rev() {
                let element = Value::Known(self.program.intern_owned(element));
                let element = self.write_field(push, 1 - recursive, &element, scope);
                list = self.push_cons(push, recursive, element, list, scope);
            }
            return list;
        }
        let (ctor, fields) = self.taken_apart(known);
        self.write_con(ctor, &fields, scope)
    }

    fn push_cons(
        &mut self,
        cons: CtorId,
        recursive: usize,
        element: Atom,
        rest: Atom,
        scope: &mut Scope,
    ) -> Atom {
        let fields = if recursive == 0 {
            [rest, element]
        } else {
            [element, rest]
        };
        let fields = self.program.terms.store_atoms(fields.into_iter());
        self.push(scope, Expr::Con(cons, fields))
    }

    /// The constructor of a constant and what it holds.
    fn taken_apart(&mut self, known: ConstId) -> (CtorId, Vec<Value>) {
        let parts = self
            .program
            .constant(known)
            .parts(&mut Budget::unlimited())
            .expect("a constant can be taken apart");
        let fields = parts
            .fields
            .iter()
            .map(|field| Value::Known(self.program.intern_owned(field)))
            .collect();
        (parts.ctor, fields)
    }

    fn write_row(&mut self, row: &Row, scope: &mut Scope) -> Atom {
        self.changed = true;
        if let Some(written) = row.row {
            return written;
        }
        let of = self.lists.get(row.list).expect("a row of a list");
        let elements: Vec<Atom> = row
            .elements
            .iter()
            .map(|element| self.write_field(of.cons, of.at(), element, scope))
            .collect();
        let ctor = self
            .rows
            .ctor(self.program, (row.list, of), row.elements.len());
        let elements = self.program.terms.store_atoms(elements.into_iter());
        self.push(scope, Expr::Con(ctor, elements))
    }

    /// Write a row as a list, so that what was a row to be read as one is
    /// better a list from the start.
    fn write_list(&mut self, row: &Row, scope: &mut Scope) -> Atom {
        for &source in &row.sources {
            self.slots.give(source, Held::List);
        }
        if let Some(known) = row.known {
            return self.write_known(known, scope);
        }
        let of = self.lists.get(row.list).expect("a row of a list");
        let none = self.program.terms.store_atoms([].into_iter());
        let mut list = self.push(scope, Expr::Con(of.nil, none));
        for element in row.elements.iter().rev() {
            let element = self.write_field(of.cons, of.at(), element, scope);
            list = self.push_cons(of.cons, of.recursive, element, list, scope);
        }
        list
    }

    /// Read an element out of the row that holds it.
    fn element(&mut self, element: &Element, scope: &mut Scope) -> Value {
        let &Element { list, row, len, at } = element;
        let of = self.lists.get(list).expect("a row of a list");
        let ctor = self.rows.ctor(self.program, (list, of), len);
        let read = Expr::Atom(Atom(Local::at(scope.level + at)));
        let read = self.program.terms.push(read);
        let body = self.program.terms.store_body(&[], read);
        let arms = self.program.terms.store_arms(&[Arm { ctor, body }]);
        let read = self.push(scope, Expr::Match(row, arms));
        let slot = self
            .lists
            .get(of.element)
            .map(|_| Slot::Field(of.cons, of.at()));
        self.read_slot(slot, of.element, read)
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
            Value::Row(row) => {
                let of = self.lists.get(row.list).expect("a row of a list");
                match row.elements.split_first() {
                    None => (of.nil, Vec::new()),
                    Some((first, _)) => {
                        self.served += 1;
                        let rest = Value::Row(Rc::new(slice(row, 1, row.elements.len())));
                        let mut fields = vec![first.clone(), rest];
                        if of.recursive == 0 {
                            fields.reverse();
                        }
                        (of.cons, fields)
                    }
                }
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
        let arm = *self
            .program
            .arms(arms)
            .iter()
            .find(|arm| arm.ctor == ctor)
            .expect("an arm for each constructor");
        let outer = locals.len();
        locals.extend(fields);
        let value = self.body(arm.body, locals, scope);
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
        let arms = self.program.arms(arms).to_vec();
        let mut ended = Vec::new();
        for arm in arms {
            let outer = locals.len();
            let mut inner = Scope::at(scope.level);
            for at in 0..self.program.fields(arm.ctor).len() {
                let ty = self.program.fields(arm.ctor)[at];
                let slot = self
                    .lists
                    .field(self.program, arm.ctor, at)
                    .map(|_| Slot::Field(arm.ctor, at));
                let field = self.read_slot(slot, ty, Atom(Local::at(inner.level + at)));
                locals.push(field);
            }
            inner.level += self.program.fields(arm.ctor).len();
            let value = self.body(arm.body, locals, &mut inner);
            locals.truncate(outer);
            ended.push((arm.ctor, inner, value));
        }
        self.joined(on, ended, scope)
    }

    /// A match on `on` whose arms come to what `ended` says: a row where
    /// all are rows of one length.
    fn joined(&mut self, on: Atom, ended: Vec<(CtorId, Scope, Value)>, scope: &mut Scope) -> Value {
        let mut row: Option<(TypeId, usize)> = None;
        let mut sources = Vec::new();
        let mut rows = true;
        let mut unseen = ended
            .iter()
            .any(|(_, _, value)| matches!(value, Value::Nothing));
        for (_, inner, value) in &ended {
            if matches!(value, Value::Nothing) || self.never(inner, value) {
                continue;
            }
            unseen = false;
            match self.row(value) {
                Some(found)
                    if self.fits(&found)
                        && row.is_none_or(|row| row == (found.list, found.elements.len())) =>
                {
                    row = Some((found.list, found.elements.len()));
                    sources.extend_from_slice(&found.sources);
                }
                _ => rows = false,
            }
        }
        let row = row.filter(|_| rows);
        let mut arms = Vec::new();
        for (ctor, mut inner, value) in ended {
            let result = match (row, self.row(&value)) {
                (Some(_), Some(row)) => self.write_row(&row, &mut inner),
                _ => self.write(&value, &mut inner),
            };
            let body = copy::close(self.program, inner, result);
            arms.push(Arm { ctor, body });
        }
        let arms = self.program.terms.store_arms(&arms);
        let result = self.push(scope, Expr::Match(on, arms));
        match row {
            Some((list, len)) => Value::Row(Rc::new(held_row(list, result, len, sources))),
            None if unseen => Value::Nothing,
            None => Value::Atom(result),
        }
    }

    /// Whether `value` is a call written last in `scope` that never
    /// returns.
    fn never(&self, scope: &Scope, value: &Value) -> bool {
        let Value::Atom(atom) = value else {
            return false;
        };
        let last = scope.bindings.last().copied();
        last.is_some_and(|last| {
            atom.0.index() + 1 == scope.level
                && match self.program.expr(last) {
                    Expr::Call(callee, _) => {
                        let result = self.program.function(callee).result;
                        type_shape(self.program, result) == TypeShape::Uninhabited
                    }
                    _ => false,
                }
        })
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
        let of = self.lists.get(from.row.list).expect("a row of a list");
        let arms = self.program.arms(arms).to_vec();
        let of_ctor = |ctor| arms.iter().find(|arm| arm.ctor == ctor).copied();
        let (none, some) = (of_ctor(of.nil)?, of_ctor(of.cons)?);
        let rest = locals.len() + of.recursive;
        let exprs = crate::walk::within(self.program, some.body);
        if crate::walk::reads(self.program, exprs, rest) > 0 {
            return None;
        }
        let nat = self.program.params(from.drop)[1];
        let (below, yes, no) = self.comparison(nat, |operation| match operation {
            Operation::LessThan { yes, no } => Some((yes, no)),
            _ => None,
        })?;
        let elements = from.row.elements.clone();
        let count = self.number(nat, elements.len())?;
        let count = self.push(scope, Expr::Static(count));
        let args = self
            .program
            .terms
            .store_atoms([from.position, count].into_iter());
        let is_within = self.push(scope, Expr::Call(below, args));
        let mut ended = Vec::new();
        for ctor in self.both(yes) {
            let mut inner = Scope::at(scope.level);
            let outer = locals.len();
            let body = if ctor == no {
                none.body
            } else {
                let element = self.picked(from, &elements, nat, &mut inner)?;
                let mut fields = vec![element, Value::Nothing];
                if of.recursive == 0 {
                    fields.reverse();
                }
                locals.extend(fields);
                some.body
            };
            let value = self.body(body, locals, &mut inner);
            locals.truncate(outer);
            ended.push((ctor, inner, value));
        }
        self.changed = true;
        Some(self.joined(is_within, ended, scope))
    }

    /// Both constructors of `ctor`'s type, in order.
    fn both(&self, ctor: CtorId) -> [CtorId; 2] {
        let owner = self.program.ctor(ctor).owner;
        [0, 1].map(|tag| self.program.ctor_at(owner, tag))
    }

    fn number(&mut self, nat: TypeId, value: usize) -> Option<ConstId> {
        let value = u64::try_from(value).expect("a small number");
        self.program.intern_number(nat, value).ok()
    }

    /// The definition recognised as a comparison of numbers of type `nat`
    /// that `which` picks out, and its two answers.
    fn comparison(
        &self,
        nat: TypeId,
        which: impl Fn(Operation) -> Option<(CtorId, CtorId)>,
    ) -> Option<(FnId, CtorId, CtorId)> {
        self.recognised
            .operations
            .iter()
            .enumerate()
            .find_map(|(at, &operation)| {
                let (yes, no) = which(operation?)?;
                let id = FnId::at(at);
                (self.program.params(id) == [nat, nat]).then_some((id, yes, no))
            })
    }

    /// Which of `elements` is at a position known to be one of theirs.
    fn picked(
        &mut self,
        from: &From,
        elements: &[Value],
        nat: TypeId,
        scope: &mut Scope,
    ) -> Option<Value> {
        let (last, rest) = elements.split_last().expect("a row holds something");
        let mut picked = last.clone();
        for (at, element) in rest.iter().enumerate().rev() {
            picked = self.chosen(
                from.position,
                (nat, at),
                [element, &picked],
                &from.row,
                scope,
            )?;
        }
        Some(picked)
    }

    /// `element` where `position` is `at`, and `other` where it is not.
    fn chosen(
        &mut self,
        position: Atom,
        (nat, at): (TypeId, usize),
        [element, other]: [&Value; 2],
        row: &Row,
        scope: &mut Scope,
    ) -> Option<Value> {
        let (equals, yes, no) = self.comparison(nat, |operation| match operation {
            Operation::Equals { yes, no } => Some((yes, no)),
            _ => None,
        })?;
        let of = self.lists.get(row.list).expect("a row of a list");
        let at = self.number(nat, at)?;
        let at = self.push(scope, Expr::Static(at));
        let args = self.program.terms.store_atoms([position, at].into_iter());
        let same = self.push(scope, Expr::Call(equals, args));
        // Written before the branch, a choice between two is a branch
        // around nothing.
        let [element, other] =
            [element, other].map(|value| self.write_field(of.cons, of.at(), value, scope));
        let mut arms = Vec::new();
        for ctor in self.both(no) {
            let value = if ctor == yes { element } else { other };
            let tail = self.program.terms.push(Expr::Atom(value));
            let body = self.program.terms.store_body(&[], tail);
            arms.push(Arm { ctor, body });
        }
        let arms = self.program.terms.store_arms(&arms);
        let chosen = self.push(scope, Expr::Match(same, arms));
        let slot = self
            .lists
            .get(of.element)
            .map(|_| Slot::Field(of.cons, of.at()));
        Some(self.read_slot(slot, of.element, chosen))
    }

    fn call(&mut self, id: ExprId, callee: FnId, args: Vec<Value>, scope: &mut Scope) -> Value {
        if let Some(operation) = self.recognised.sequences[callee.index()]
            && let Some(value) = self.operation(operation, callee, &args, scope)
        {
            return value;
        }
        if !self.entered.is_empty()
            && let Some(known) = self.evaluated(callee, &args)
        {
            return Value::Known(known);
        }
        if let Some(value) = self.written_out(id, callee, &args, scope) {
            return value;
        }
        self.called.insert(callee);
        let nothing = args.iter().any(|arg| matches!(arg, Value::Nothing));
        let args: Vec<Atom> = (0..args.len())
            .map(|at| match self.param(callee, at) {
                Some(slot) => self.store(slot, &args[at], scope),
                None => self.write(&args[at], scope),
            })
            .collect();
        let args = self.program.terms.store_atoms(args.into_iter());
        self.loops += usize::from(self.looping[callee.index()]);
        let result = self.push(scope, Expr::Call(callee, args));
        if nothing {
            return Value::Nothing;
        }
        let ty = self.program.function(callee).result;
        self.read_slot(self.result(callee), ty, result)
    }

    /// What a call on constants alone comes to.
    fn evaluated(&mut self, callee: FnId, args: &[Value]) -> Option<ConstId> {
        let args: Option<Vec<OwnedConstant>> = args.iter().map(|arg| self.known(arg)).collect();
        let evaluator = Evaluator {
            program: self.program,
            operations: &self.recognised.operations,
        };
        let value = evaluator
            .call(callee, args?, &mut Budget::new(LIMITS))
            .ok()?;
        Some(self.program.intern_owned(&value))
    }

    /// A list operation on rows, as another row.
    fn operation(
        &mut self,
        operation: SequenceOperation,
        callee: FnId,
        args: &[Value],
        scope: &mut Scope,
    ) -> Option<Value> {
        let row = self.row(&args[0])?;
        let of = self.lists.get(row.list).expect("a row of a list");
        let len = row.elements.len();
        let place = |writer: &Self, value: &Value| match value {
            &Value::Known(known) => writer.small(known),
            _ => None,
        };
        let joined = |first: &Row, second: &Row| {
            let elements = [&first.elements[..], &second.elements[..]].concat();
            let sources = [&first.sources[..], &second.sources[..]].concat();
            Value::Row(Rc::new(built_row(row.list, elements, sources)))
        };
        Some(match operation {
            SequenceOperation::Length => {
                let nat = self.program.function(callee).result;
                Value::Known(self.number(nat, len)?)
            }
            SequenceOperation::Append if len < of.longest => {
                self.served += 1;
                let mut elements = row.elements.clone();
                elements.push(args[1].clone());
                Value::Row(Rc::new(built_row(row.list, elements, row.sources.clone())))
            }
            SequenceOperation::Prepend | SequenceOperation::ReverseOnto => {
                if len == 0 {
                    return Some(args[1].clone());
                }
                let second = self.row(&args[1])?;
                if len + second.elements.len() > of.longest {
                    return None;
                }
                if matches!(operation, SequenceOperation::ReverseOnto) {
                    let mut reversed = Row::clone(&row);
                    reversed.elements.reverse();
                    joined(&reversed, &second)
                } else {
                    joined(&row, &second)
                }
            }
            SequenceOperation::Take => {
                let count = place(self, &args[1])?.min(len);
                Value::Row(Rc::new(slice(&row, 0, count)))
            }
            SequenceOperation::Drop => match place(self, &args[1]) {
                Some(from) => Value::Row(Rc::new(slice(&row, from.min(len), len))),
                None if (1..=COMPARED).contains(&len)
                    && !matches!(args[1], Value::Nothing)
                    && row.known.is_none() =>
                {
                    let position = self.write(&args[1], scope);
                    Value::From(Rc::new(From {
                        row,
                        position,
                        drop: callee,
                    }))
                }
                None => return None,
            },
            SequenceOperation::Replace => match place(self, &args[1]) {
                Some(at) if at < len => {
                    self.served += 1;
                    let mut elements = row.elements.clone();
                    elements[at] = args[2].clone();
                    Value::Row(Rc::new(built_row(row.list, elements, row.sources.clone())))
                }
                Some(_) => args[0].clone(),
                None if (1..=COMPARED).contains(&len) && !matches!(args[1], Value::Nothing) => {
                    let nat = self.program.params(callee)[1];
                    let position = self.write(&args[1], scope);
                    let elements: Option<Vec<Value>> = row
                        .elements
                        .iter()
                        .enumerate()
                        .map(|(at, old)| {
                            self.chosen(position, (nat, at), [&args[2], old], &row, scope)
                        })
                        .collect();
                    Value::Row(Rc::new(built_row(row.list, elements?, row.sources.clone())))
                }
                None => return None,
            },
            SequenceOperation::Append => return None,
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
        let body = self.program.function(callee).body()?;
        if self.recognised.is_recognised(callee)
            || callee == self.program.entry()
            || callee == self.current
            || args.iter().any(|arg| matches!(arg, Value::Nothing))
        {
            return None;
        }
        let known: Vec<Option<Measure>> = args.iter().map(|arg| self.measure(arg)).collect();
        let before = self
            .entered
            .iter()
            .rev()
            .find(|entered| entered.id == callee);
        if let Some(before) = before {
            if !self.nearer(&before.known, &known) {
                self.endless = true;
                return Some(Value::Nothing);
            }
            return Some(self.enter_call(callee, body, known, args, scope));
        }
        let numbers = known
            .iter()
            .any(|known| matches!(known, Some(Measure::Number(_))));
        let longest = known
            .iter()
            .filter_map(|known| match known {
                Some(Measure::Length(len)) => Some(*len),
                _ => None,
            })
            .max()?;
        let reads = !self.entered.is_empty() || args.iter().any(|arg| self.holds_unknown(arg));
        let recursive = self.recursive[callee.index()];
        let empty = known.contains(&Some(Measure::Length(0)));
        let worth = if recursive {
            longest > 0 || numbers
        } else {
            longest > 0 && (numbers || empty) && crate::inline::cost(self.program, body) <= INLINED
        };
        if !worth || self.grown > GROWN || recursive && self.held(Slot::Walk(id)) == Held::List {
            return None;
        }
        let (bindings, level) = (scope.bindings.len(), scope.level);
        let learned = self.slots.undo.len();
        if self.entered.is_empty() {
            self.written = 0;
        }
        let (written, served) = (self.written, self.served);
        let (changed, loops) = (self.changed, self.loops);
        let value = self.enter_call(callee, body, known, args, scope);
        // A walk over a constant that builds no row is as well left a loop.
        // So is one whose rounds run loops: those take the time, and each
        // would be written again.
        let few_loops = self.loops - loops <= LOOPS;
        let serves = self.written - written <= FOR_EACH * (self.served - served);
        let kept = few_loops
            && serves
            && !self.endless
            && (reads || self.row(&value).is_some_and(|row| self.fits(&row)));
        if kept {
            self.changed = true;
            if self.entered.is_empty() {
                self.grown += self.written;
            }
            return Some(match value {
                Value::Row(row) if recursive => {
                    let mut row = Row::clone(&row);
                    row.sources.push(Slot::Walk(id));
                    Value::Row(Rc::new(row))
                }
                value => value,
            });
        }
        self.endless = false;
        self.written = written;
        self.served = served;
        self.changed = changed;
        self.loops = loops;
        self.slots.take_back(learned);
        scope.bindings.truncate(bindings);
        scope.level = level;
        if recursive {
            self.slots.give(Slot::Walk(id), Held::List);
        }
        None
    }

    /// Whether `value` is a row with an element only running the program
    /// finds.
    fn holds_unknown(&mut self, value: &Value) -> bool {
        self.row(value).is_some_and(|row| {
            let known = |element: &Value| matches!(element, Value::Known(_));
            !row.elements.iter().all(known)
        })
    }

    /// Whether a walk that was passed `before` and is now passed `now` is
    /// nearer its end: it has less of a list or fewer rounds left, or is at
    /// a later position of a list it is passed.
    fn nearer(&self, before: &[Option<Measure>], now: &[Option<Measure>]) -> bool {
        let length = |known: &Option<Measure>| match known {
            Some(Measure::Length(len)) => Some(*len),
            _ => None,
        };
        let number = |known: &Option<Measure>| match known {
            &Some(Measure::Number(number)) => self.small(number),
            _ => None,
        };
        let longest = now.iter().filter_map(length).max().unwrap_or(0);
        before.iter().zip(now).any(|(before, now)| {
            let less = length(now)
                .zip(length(before))
                .is_some_and(|(now, before)| now < before);
            less || number(now)
                .zip(number(before))
                .is_some_and(|(now, before)| {
                    now < before && now < LONGEST || now > before && now <= longest
                })
        })
    }

    /// The number a constant is, where it is one a position may be.
    fn small(&self, known: ConstId) -> Option<usize> {
        match self.program.constant(known).view() {
            ConstantView::Natural(number) => Some(
                number
                    .try_u64()
                    .ok()
                    .and_then(|number| usize::try_from(number).ok())
                    .unwrap_or(usize::MAX),
            ),
            _ => None,
        }
    }

    fn enter_call(
        &mut self,
        id: FnId,
        body: Body,
        known: Vec<Option<Measure>>,
        args: &[Value],
        scope: &mut Scope,
    ) -> Value {
        self.entered.push(Entered { id, known });
        let value = self.body(body, &mut args.to_vec(), scope);
        self.entered.pop();
        value
    }

    fn measure(&mut self, value: &Value) -> Option<Measure> {
        if let Some(row) = self.row(value) {
            return Some(Measure::Length(row.elements.len()));
        }
        match value {
            &Value::Known(known) => {
                let number = matches!(
                    self.program.constant(known).view(),
                    ConstantView::Natural(_)
                );
                number.then_some(Measure::Number(known))
            }
            _ => None,
        }
    }
}

/// The definitions that read one of `slots`.
fn readers(
    read: &HashMap<FnId, HashSet<Slot>>,
    slots: &HashSet<Slot>,
) -> impl Iterator<Item = FnId> {
    read.iter()
        .filter(|(_, read)| !read.is_disjoint(slots))
        .map(|(&id, _)| id)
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

const fn built_row(list: TypeId, elements: Vec<Value>, sources: Vec<Slot>) -> Row {
    Row {
        list,
        elements,
        row: None,
        known: None,
        sources,
    }
}

/// The row of `len` elements held in `local`.
fn held_row(list: TypeId, local: Atom, len: usize, sources: Vec<Slot>) -> Row {
    let element = |at| {
        Value::Element(Rc::new(Element {
            list,
            row: local,
            len,
            at,
        }))
    };
    Row {
        row: Some(local),
        ..built_row(list, (0..len).map(element).collect(), sources)
    }
}

/// The elements of `row` from `from` up to `to`.
fn slice(row: &Row, from: usize, to: usize) -> Row {
    if (from, to) == (0, row.elements.len()) {
        return row.clone();
    }
    built_row(
        row.list,
        row.elements[from..to].to_vec(),
        row.sources.clone(),
    )
}

fn owned(value: crate::Constant<'_>) -> OwnedConstant {
    value
        .to_owned(&mut Budget::unlimited())
        .expect("an unlimited budget")
}
