//! An element written into a list, and read or written there again before
//! anything else reads the list.
//!
//! ```text
//! next = replace(list, index, task)      match task
//! match drop(next, index)           =>     Task(a, _) =>
//!   nil => next                              replace(list, index, Task(a, b))
//!   cons(Task(a, _), _) =>
//!     replace(next, index, Task(a, b))
//! ```
//!
//! A program that changes one record of many in several steps writes it
//! whole at each. Only the last write is worth making: the element is
//! known, so it is read where it was built, and each write waits until
//! something reads the list or another write takes its place. A write read
//! in several arms of a match is made in each of them, once on any path.
//!
//! The list is then given up in one place, after what was read of it, so a
//! part of the old element need not be claimed to outlive the first write.

use std::cell::Cell;
use std::rc::Rc;

use rustc_hash::FxHashSet as HashSet;

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::scoped::{self, Origin};
use super::sequence::{SequenceConstructors, sequence};
use super::walk;
use super::{
    Arm, Atom, Body, ConstId, Expr, ExprId, FnId, Local, Program, Range, SequenceOperation,
};

pub(crate) fn written(program: &mut Program) {
    if std::env::var("WRITTEN").is_ok() {
        return;
    }
    let recognised = program.recognised().clone();
    let mut bodies = Vec::new();
    for id in program.function_ids() {
        if recognised.is_recognised(id) {
            continue;
        }
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let again = again(program, &recognised, id, body);
        if again.is_empty() {
            continue;
        }
        let arity = program.params(id).len();
        let mut writing = Writing {
            program,
            recognised: &recognised,
            again,
            facts: vec![Fact::Unknown; arity],
            holds: Vec::new(),
            waiting: Vec::new(),
            made: Vec::new(),
        };
        let mut locals = (0..arity)
            .map(|at| Value::Atom(Atom(Local::at(at))))
            .collect();
        let mut scope = Scope::at(arity);
        let result = writing.body(body, &mut locals, &mut scope);
        let result = writing.atom(&result, &mut scope);
        bodies.push(FunctionBody::new(id, copy::close(program, scope, result)));
    }
    let changed: Vec<_> = bodies.iter().map(|body| body.function).collect();
    program.replace_bodies(bodies);
    super::normalize::resimplify(program, &changed);
}

/// The writes in `body` whose element is read or written again.
fn again(program: &Program, recognised: &Recognised, id: FnId, body: Body) -> HashSet<ExprId> {
    let mut found = HashSet::default();
    let place = |expr, wanted: &[SequenceOperation]| match program.expr(expr) {
        Expr::Call(callee, args)
            if recognised.sequences[callee.index()].is_some_and(|op| wanted.contains(&op)) =>
        {
            let args = program.atoms(args);
            Some((args[0], args[1]))
        }
        _ => None,
    };
    let mut origins = scoped::parameters(program, id);
    scoped::visit(program, body, &mut origins, &mut |expr, origins| {
        use SequenceOperation::{Drop, Replace};
        if let Some((list, index)) = place(expr, &[Drop, Replace])
            && let Origin::Binding(wrote) = origins[list.0.index()]
            && let Some((_, first)) = place(wrote, &[Replace])
            && scoped::same(program, origins, first, index)
        {
            found.insert(wrote);
        }
    });
    found
}

/// A write that waits, in terms of the body being written.
struct Write {
    replace: FnId,
    list: Atom,
    index: Atom,
    element: Atom,
    /// What it answered where it has been made.
    made: Cell<Option<Atom>>,
}

#[derive(Clone)]
enum Value {
    Atom(Atom),
    /// The list a write answers.
    Written(Rc<Write>),
    /// That list from the element written on, as the drop named answers it.
    From(Rc<Write>, FnId),
}

/// What is known of a local of the body being written.
#[derive(Clone, Copy)]
enum Fact {
    Unknown,
    Constant(ConstId),
    /// A list as long as another.
    AsLongAs(Atom),
    /// What a list holds from an index on.
    From(Atom, Atom),
}

struct Writing<'a> {
    program: &'a mut Program,
    recognised: &'a Recognised,
    again: HashSet<ExprId>,
    facts: Vec<Fact>,
    /// Lists and indices they have an element at.
    holds: Vec<(Atom, Atom)>,
    /// The writes in scope, and the level each was bound at.
    waiting: Vec<(usize, Rc<Write>)>,
    /// The writes made in the bodies being written.
    made: Vec<Rc<Write>>,
}

impl Writing<'_> {
    fn body(&mut self, body: Body, locals: &mut Vec<Value>, scope: &mut Scope) -> Value {
        let outer = locals.len();
        let exprs = super::vacate::exprs(self.program, body);
        for at in 1..exprs.len() {
            let binding = exprs[at - 1];
            self.make_shared(binding, &exprs[at..], scope);
            let value = self.expr(binding, locals, scope);
            locals.push(value);
        }
        let value = self.expr(body.tail, locals, scope);
        locals.truncate(outer);
        value
    }

    /// Make each write that an arm of the match `expr` reads and something
    /// after the match does too, so that it is made once.
    fn make_shared(&mut self, expr: ExprId, later: &[ExprId], scope: &mut Scope) {
        if !matches!(self.program.expr(expr), Expr::Match(..)) {
            return;
        }
        for (level, write) in self.waiting.clone() {
            let program = &*self.program;
            let reads = |exprs: &[ExprId]| {
                let exprs = walk::nested(program, exprs.iter().copied());
                walk::reads(program, exprs, level) > 0
            };
            if write.made.get().is_none() && reads(&[expr]) && reads(later) {
                self.make(&write, scope);
            }
        }
    }

    fn expr(&mut self, id: ExprId, locals: &mut Vec<Value>, scope: &mut Scope) -> Value {
        let outer = self.program.terms.write_at(self.program.terms.line(id));
        let value = match self.program.expr(id) {
            Expr::Atom(atom) => locals[atom.0.index()].clone(),
            known @ Expr::Static(value) => {
                Value::Atom(self.push(known, Fact::Constant(value), scope))
            }
            Expr::Con(ctor, fields) => {
                let fields = self.atoms(fields, locals, scope);
                Value::Atom(self.push(Expr::Con(ctor, fields), Fact::Unknown, scope))
            }
            Expr::Call(callee, args) => self.waits(id, locals, scope).unwrap_or_else(|| {
                let args = self.atoms(args, locals, scope);
                let fact = match (
                    self.recognised.sequences[callee.index()],
                    self.program.atoms(args),
                ) {
                    (Some(SequenceOperation::Drop), &[list, index]) => Fact::From(list, index),
                    (Some(SequenceOperation::Replace), &[list, ..]) => {
                        Fact::AsLongAs(self.as_long_as(list))
                    }
                    _ => Fact::Unknown,
                };
                Value::Atom(self.push(Expr::Call(callee, args), fact, scope))
            }),
            Expr::Match(on, arms) => {
                let on = locals[on.0.index()].clone();
                self.match_(&on, arms, locals, scope)
            }
        };
        self.program.terms.resume(outer);
        value
    }

    /// A write that can wait, or a read of the element one that waits
    /// writes.
    fn waits(&mut self, id: ExprId, locals: &[Value], scope: &mut Scope) -> Option<Value> {
        let Expr::Call(callee, args) = self.program.expr(id) else {
            return None;
        };
        let operation = self.recognised.sequences[callee.index()]?;
        let args = self.program.atoms(args).to_vec();
        let written = |writing: &Self| match &locals[args[0].0.index()] {
            Value::Written(write) if write.made.get().is_none() => {
                let &Value::Atom(index) = &locals[args[1].0.index()] else {
                    return None;
                };
                writing.same(write.index, index).then(|| write.clone())
            }
            _ => None,
        };
        match operation {
            SequenceOperation::Replace => {
                let written = written(self);
                if written.is_none() && !self.again.contains(&id) {
                    return None;
                }
                let index = self.atom(&locals[args[1].0.index()], scope);
                let element = self.atom(&locals[args[2].0.index()], scope);
                let list = match written {
                    Some(write) => write.list,
                    None => self.atom(&locals[args[0].0.index()], scope),
                };
                let write = Rc::new(Write {
                    replace: callee,
                    list,
                    index,
                    element,
                    made: Cell::new(None),
                });
                self.waiting.push((locals.len(), write.clone()));
                Some(Value::Written(write))
            }
            SequenceOperation::Drop => Some(Value::From(written(self)?, callee)),
            _ => None,
        }
    }

    fn match_(
        &mut self,
        on: &Value,
        arms: Range,
        locals: &mut Vec<Value>,
        scope: &mut Scope,
    ) -> Value {
        let arms = self.program.arms(arms).to_vec();
        let mut first = None;
        let on = match on {
            Value::From(write, drop) => {
                let list = sequence(self.program, self.program.params(write.replace)[0]);
                let SequenceConstructors {
                    push, recursive, ..
                } = list.expect("a list is written");
                let arm = arms.iter().find(|arm| arm.ctor == push);
                let arm = arm.expect("an arm for each constructor");
                let within = walk::within(self.program, arm.body);
                if walk::reads(self.program, within, locals.len() + recursive) > 0 {
                    self.atom(on, scope)
                } else if self.is_held(write.list, write.index) {
                    let outer = locals.len();
                    // Nothing reads what is past the element.
                    locals.extend([Value::Atom(write.element), Value::Atom(write.element)]);
                    let value = self.body(arm.body, locals, scope);
                    locals.truncate(outer);
                    return value;
                } else {
                    first = Some((push, 1 - recursive, write.element));
                    self.from(*drop, write.list, write.index, scope)
                }
            }
            on => self.atom(on, scope),
        };
        let mut rebuilt = Vec::new();
        for arm in arms {
            let fields = self.program.fields(arm.ctor).len();
            let level = scope.level;
            let outer = locals.len();
            let (holds, waiting, made) = (self.holds.len(), self.waiting.len(), self.made.len());
            if let Fact::From(list, index) = self.facts[on.0.index()]
                && fields > 0
            {
                self.holds.push((self.as_long_as(list), index));
            }
            locals.extend((0..fields).map(|at| match first {
                Some((ctor, first, element)) if (ctor, first) == (arm.ctor, at) => {
                    Value::Atom(element)
                }
                _ => Value::Atom(Atom(Local::at(level + at))),
            }));
            self.facts.extend((0..fields).map(|_| Fact::Unknown));
            let mut inner = Scope::at(level + fields);
            let result = self.body(arm.body, locals, &mut inner);
            let result = self.atom(&result, &mut inner);
            let body = copy::close(self.program, inner, result);
            rebuilt.push(Arm { body, ..arm });
            locals.truncate(outer);
            self.facts.truncate(level);
            self.holds.truncate(holds);
            self.waiting.truncate(waiting);
            for write in self.made.drain(made..) {
                write.made.set(None);
            }
        }
        let arms = self.program.terms.store_arms(&rebuilt);
        Value::Atom(self.push(Expr::Match(on, arms), Fact::Unknown, scope))
    }

    fn cons(&self, replace: FnId) -> SequenceConstructors {
        sequence(self.program, self.program.params(replace)[0]).expect("a list is written")
    }

    fn atoms(&mut self, atoms: Range, locals: &[Value], scope: &mut Scope) -> Range {
        let atoms = self.program.atoms(atoms).to_vec();
        let atoms: Vec<_> = atoms
            .iter()
            .map(|atom| self.atom(&locals[atom.0.index()], scope))
            .collect();
        self.program.terms.store_atoms(atoms.into_iter())
    }

    /// `value` as a local, its write made where it still waits.
    fn atom(&mut self, value: &Value, scope: &mut Scope) -> Atom {
        match value {
            &Value::Atom(atom) => atom,
            Value::Written(write) => self.make(write, scope),
            Value::From(write, drop) => {
                let list = self.make(write, scope);
                self.from(*drop, list, write.index, scope)
            }
        }
    }

    fn from(&mut self, drop: FnId, list: Atom, index: Atom, scope: &mut Scope) -> Atom {
        let args = self.program.terms.store_atoms([list, index].into_iter());
        self.push(Expr::Call(drop, args), Fact::From(list, index), scope)
    }

    fn make(&mut self, write: &Rc<Write>, scope: &mut Scope) -> Atom {
        if let Some(made) = write.made.get() {
            return made;
        }
        let args = [write.list, write.index, write.element].into_iter();
        let args = self.program.terms.store_atoms(args);
        let fact = Fact::AsLongAs(self.as_long_as(write.list));
        let made = self.push(Expr::Call(write.replace, args), fact, scope);
        write.made.set(Some(made));
        self.made.push(write.clone());
        made
    }

    fn push(&mut self, expr: Expr, fact: Fact, scope: &mut Scope) -> Atom {
        self.facts.push(fact);
        copy::push(self.program, scope, expr)
    }

    fn as_long_as(&self, list: Atom) -> Atom {
        match self.facts[list.0.index()] {
            Fact::AsLongAs(other) => other,
            _ => list,
        }
    }

    fn is_held(&self, list: Atom, index: Atom) -> bool {
        let list = self.as_long_as(list);
        self.holds
            .iter()
            .any(|&(held, at)| held == list && self.same(at, index))
    }

    fn same(&self, one: Atom, other: Atom) -> bool {
        let constant = |atom: Atom| match self.facts[atom.0.index()] {
            Fact::Constant(value) => Some(value),
            _ => None,
        };
        one == other || constant(one).is_some_and(|one| constant(other) == Some(one))
    }
}
