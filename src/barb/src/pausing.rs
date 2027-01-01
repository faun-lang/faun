//! Splits what waits in a task into states.
//!
//! A target declares three routines and the types they name, and this pass writes them:
//!
//! - `start_task!(value, work!)` calls `work!(value)`, which returns a `Step`, and
//!   returns the same, or `Paused(ask, task)` at the first pause in it.
//! - `pause_task!(ask, alone)` pauses the innermost task that was started, and returns
//!   what that task is resumed with. Where nothing was started it returns `alone`.
//! - `resume_task!(task, answer)` goes on from a pause, and returns as `start_task!` does.
//!
//! A function that is `where Waits(Request)` also pauses, and `start_task!` then returns
//! `Request` with its arguments and the task, and with the number of a handle in place of
//! the handle. Its body is for where nothing was started.
//!
//! Every function between a start and a pause gets a copy that takes what to do next as a
//! value, `After(T)`: one constructor for each place a waiting call is bound, whose
//! fields are the locals read later and what the caller does next. Each copy returns a
//! `Step`. Nothing is stored but data, and every call between copies is in tail position.
//!
//! The split needs two rules. A waiting call in tail position is passed the same `next`.
//! One that is bound is passed a frame of the rest.
//!
//! What a task runs may start tasks in turn, since a call that starts or resumes one
//! returns to where it is and does not wait itself.
//!
//! What was written stays, for calls outside tasks. There each pause is `alone`, so a
//! program that starts no task is what it would be without any of this.
//!
//! Tasks of different results have one type, so their results are wrapped: `wrap` and
//! `unwrap` go through a sum of every type that is wrapped. `key_of` writes a value as
//! numbers, of any type and also of a task, for a test to tell states apart.
//!
//! [`sites`] finds what waits and what each wait keeps, [`states`] writes the types and the
//! copies, [`alone`] is what is left outside tasks, [`unasked`] leaves out what a loop does
//! for requests that the program never makes, and [`wrapped`] and [`keys`] write the last
//! three.

mod alone;
mod keys;
mod sites;
mod states;
mod unasked;
mod wrapped;

use super::{Atom, Body, CtorId, Expr, ExprId, FnId, Program, Range, TypeId};
use crate::{TypeShape, type_shape};

/// What a call that pauses returns in a task.
#[derive(Clone)]
struct Request {
    /// The constructor of the step, whose last field is the rest of the task.
    ctor: CtorId,
    /// How each field before that is made of an argument.
    fields: Vec<Lent>,
}

/// An argument as a field of a request.
#[derive(Clone, Copy)]
enum Lent {
    Whole,
    /// The only field of the argument, whose type has this one constructor. A request has
    /// the number of a handle, since the task still has the handle itself.
    Field(CtorId),
}

/// What a target declares of tasks, found by what provides it.
struct Routines {
    /// The `pause_task!` that has a value for where no task runs.
    pause: Option<FnId>,
    /// What a call of each routine is in a task, `pause` too.
    requests: Vec<(FnId, Request)>,
    resume: FnId,
    /// Each call of `start_task!`, a function of its own that calls the work.
    starts: Vec<FnId>,
    /// Whether each function reaches a pause.
    waits: Vec<bool>,
    step: TypeId,
    /// The type of a paused task, which is what follows an answer.
    task: TypeId,
}

pub(crate) fn split(program: &mut Program) {
    let pause = provided(program, "pause_task!").first().copied();
    let pauses: Vec<FnId> = program
        .function_ids()
        .filter(|&id| Some(id) == pause || program.function(id).request.is_some())
        .collect();
    if pauses.is_empty() {
        return;
    }
    let starts = started(program);
    let waits = waiting(program, &pauses, &starts);
    wrapped::define(program);
    if let Some(mut routines) = Routines::of(program, pause, &pauses, starts, waits.clone()) {
        unasked::leave_out(program, &mut routines);
        let sites = sites::find(program, &routines);
        states::write(program, &routines, sites);
    }
    keys::define(program);
    if let Some(pause) = pause {
        alone::leave(program, pause, &waits);
    }
    program.redefined();
    super::sweep::sweep(program);
    leave_one_thread(program);
}

/// Where nothing starts a thread any more, as where a function meant for one is only
/// called outside a task, the program's thread is its first.
fn leave_one_thread(program: &mut Program) {
    if !provided(program, "start_thread!").is_empty() {
        return;
    }
    for worker in provided(program, "worker!") {
        let zero = program.ctor_at(program.function(worker).result, 0);
        let first = only(program, Expr::Con(zero, Range::EMPTY));
        program.replace_body(worker, first);
    }
}

/// The functions that a target declares as `name`, one for each type it is used at.
fn provided(program: &Program, name: &str) -> Vec<FnId> {
    program
        .function_ids()
        .filter(|&id| {
            let provider = program.function(id).provider();
            provider.is_some_and(|provider| program.name(provider) == name)
        })
        .collect()
}

/// The functions that start a task. Each passes what the work returned to `start_task!`,
/// in whose place it is put.
fn started(program: &mut Program) -> Vec<FnId> {
    let marks = provided(program, "start_task!");
    let calls = calls_of(program, &marks);
    for &(_, call, args) in &calls {
        let returned = program.atoms(args)[0];
        program.terms.write(call, Expr::Atom(returned));
    }
    if !calls.is_empty() {
        super::canonical(program);
    }
    calls.into_iter().map(|(function, ..)| function).collect()
}

/// Every call of one of `callees`, the function it is in and what it passes.
fn calls_of(program: &Program, callees: &[FnId]) -> Vec<(FnId, ExprId, Range)> {
    let mut found = Vec::new();
    for function in program.function_ids() {
        let Some(body) = program.function(function).body() else {
            continue;
        };
        found.extend(
            super::walk::within(program, body).filter_map(|id| match program.expr(id) {
                Expr::Call(callee, args) if callees.contains(&callee) => Some((function, id, args)),
                _ => None,
            }),
        );
    }
    found
}

impl Routines {
    /// `None` where the program starts no task.
    fn of(
        program: &Program,
        pause: Option<FnId>,
        pauses: &[FnId],
        starts: Vec<FnId>,
        waits: Vec<bool>,
    ) -> Option<Self> {
        let step = program.function(*starts.first()?).result;
        let resume = *provided(program, "resume_task!").first()?;
        let task = program.params(resume)[0];
        let requests = pauses.iter().map(|&id| {
            let request = if Some(id) == pause {
                let ask = program.params(id)[0];
                let ctor = constructors(program, step)
                    .find(|&ctor| *program.fields(ctor) == [ask, task])
                    .expect("a step that has what was asked and the rest");
                let fields = vec![Lent::Whole];
                Request { ctor, fields }
            } else {
                requested(program, step, task, id)
            };
            (id, request)
        });
        Some(Self {
            pause,
            requests: requests.collect(),
            resume,
            starts,
            waits,
            step,
            task,
        })
    }

    fn request(&self, id: FnId) -> Option<&Request> {
        let found = self.requests.iter().find(|(each, _)| *each == id);
        found.map(|(_, request)| request)
    }

    /// Whether the expression may pause the task it is in. What a start pauses is the task
    /// that it started.
    fn may_pause(&self, program: &Program, id: ExprId) -> bool {
        super::walk::nested(program, [id]).any(|expr| match program.expr(expr) {
            Expr::Call(callee, _) => self.waits[callee.index()] && !self.starts.contains(&callee),
            _ => false,
        })
    }
}

/// The request that the target names after `where Waits(…)`. Its fields are what the routine
/// is passed and the rest of the task.
///
/// # Panics
/// Panics if the step has no such constructor, which is a mistake in the target's package.
fn requested(program: &Program, step: TypeId, task: TypeId, id: FnId) -> Request {
    let function = program.function(id);
    let name = program.name(function.request.expect("a routine with a request"));
    let params = program.params(id);
    let request = constructors(program, step).find_map(|ctor| {
        let (&last, fields) = program.fields(ctor).split_last()?;
        if program.name(program.ctor(ctor).name) != name
            || last != task
            || fields.len() != params.len()
        {
            return None;
        }
        let fields = params.iter().zip(fields);
        let fields = fields.map(|(&param, &field)| lent(program, param, field));
        let fields = fields.collect::<Option<_>>()?;
        Some(Request { ctor, fields })
    });
    request.unwrap_or_else(|| panic!("{}: a step has no such {name}", program.name(function.name)))
}

fn lent(program: &Program, param: TypeId, field: TypeId) -> Option<Lent> {
    if param == field {
        return Some(Lent::Whole);
    }
    let mut ctors = constructors(program, param);
    let only = ctors.next()?;
    let is_only = ctors.next().is_none() && *program.fields(only) == [field];
    is_only.then_some(Lent::Field(only))
}

/// Which functions reach a pause.
fn waiting(program: &Program, pauses: &[FnId], starts: &[FnId]) -> Vec<bool> {
    let graph = program.graph();
    let calls = &graph.calls;
    let mut waits = vec![false; calls.len()];
    for pause in pauses {
        waits[pause.index()] = true;
    }
    loop {
        let mut changed = false;
        for (at, callees) in calls.iter().enumerate() {
            if !waits[at]
                && callees
                    .iter()
                    .any(|id| waits[id.index()] && !starts.contains(id))
            {
                waits[at] = true;
                changed = true;
            }
        }
        if !changed {
            return waits;
        }
    }
}

fn has_no_values(program: &Program, ty: TypeId) -> bool {
    type_shape(program, ty) == TypeShape::Uninhabited
}

fn constructors(program: &Program, ty: TypeId) -> impl Iterator<Item = CtorId> {
    let count = u32::try_from(program.ctors(ty).len()).expect("few");
    (0..count).map(move |tag| program.ctor_at(ty, tag))
}

fn stored(program: &mut Program, atoms: &[Atom]) -> Range {
    program.terms.store_atoms(atoms.iter().copied())
}

/// A body that is one expression.
fn only(program: &mut Program, tail: Expr) -> Body {
    let tail = program.terms.push(tail);
    program.terms.store_body(&[], tail)
}
