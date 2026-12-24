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

#![expect(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    clippy::similar_names,
    reason = "a prototype, to be split before it is more"
)]

use rustc_hash::FxHashMap as HashMap;

use super::copy::{self, Scope};
use super::{Arm, Atom, Body, ConstId, CtorId, Expr, ExprId, FnId, Local, Program, Range, TypeId};
use crate::{TypeShape, constructor, type_shape};

/// What a target declares of tasks, found by what provides it.
struct Routines {
    pause: FnId,
    resume: FnId,
    /// Each call of `start_task!`, a function of its own that calls the work.
    starts: Vec<FnId>,
    step: TypeId,
    /// `Paused`, which has what was asked and the rest of the task.
    paused: CtorId,
    /// The type of a paused task, which is what follows an answer.
    task: TypeId,
}

/// Where a waiting expression is bound: the function, and its place in the
/// pool of bindings.
type At = (FnId, usize);

/// What a value is given to: the callers of a function, or the rest of one from
/// where it binds a waiting expression. Two are one where a call in tail position
/// passes on what follows it.
#[derive(Default)]
struct Classes(Vec<usize>);

impl Classes {
    fn of(&self, mut at: usize) -> usize {
        while self.0[at] != at {
            at = self.0[at];
        }
        at
    }

    fn join(&mut self, one: usize, other: usize) {
        let (one, other) = (self.of(one), self.of(other));
        self.0[one.max(other)] = one.min(other);
    }

    fn add(&mut self) -> usize {
        self.0.push(self.0.len());
        self.0.len() - 1
    }
}

struct Site {
    rest: Body,
    function: FnId,
    ctor: Option<CtorId>,
    /// The type of each local in scope in the rest, the bound one last.
    types: Vec<TypeId>,
    /// Those that are literals, written again rather than kept.
    literals: Vec<Option<ConstId>>,
    live: Vec<usize>,
    /// The node of what the rest returns.
    outer: usize,
    /// The node of what this binds.
    node: usize,
    /// What a pause bound here never returns in a task.
    alone: Option<CtorId>,
}

/// What may follow a value of one class.
struct After {
    value: TypeId,
    id: TypeId,
    sites: Vec<At>,
    /// What gives a value to one.
    give: FnId,
    /// What follows a call that does not return, or the end of a runner.
    end: Option<CtorId>,
}

pub(crate) fn split(program: &mut Program) {
    let Some(&pause) = provided(program, "pause_task!").first() else {
        return;
    };
    let starts = started(program);
    let waits = waiting(program, pause, &starts);
    define_wrapped(program);
    if let Some(routines) = Routines::of(program, pause, starts) {
        let mut pass = Pass {
            waits: waits.clone(),
            sites: HashMap::default(),
            classes: Classes((0..program.functions().len()).collect()),
            after: HashMap::default(),
            copies: HashMap::default(),
            never: declare_never(program, program.function(pause).result, routines.step),
            routines,
        };
        pass.run(program);
    }
    define_keys(program);
    leave_alone(program, pause, &waits);
    program.redefined();
    super::sweep::sweep(program);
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
    fn of(program: &Program, pause: FnId, starts: Vec<FnId>) -> Option<Self> {
        let step = program.function(*starts.first()?).result;
        let ask = program.params(pause)[0];
        let resume = *provided(program, "resume_task!").first()?;
        let task = program.params(resume)[0];
        let paused = tags(program, step)
            .map(|tag| program.ctor_at(step, tag))
            .find(|&ctor| *program.fields(ctor) == [ask, task])
            .expect("a step that has what was asked and the rest");
        Some(Self {
            pause,
            resume,
            starts,
            step,
            paused,
            task,
        })
    }
}

/// Which functions reach a pause.
fn waiting(program: &Program, pause: FnId, starts: &[FnId]) -> Vec<bool> {
    let graph = program.graph();
    let calls = &graph.calls;
    let mut waits = vec![false; calls.len()];
    waits[pause.index()] = true;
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

/// Puts `alone` in place of each pause outside a task, and what a function that waited
/// is then known to return in place of its calls. Done before recognition, which a branch
/// on either would hide a loop from.
fn leave_alone(program: &mut Program, pause: FnId, waited: &[bool]) {
    for (_, call, args) in calls_of(program, &[pause]) {
        let alone = program.atoms(args)[1];
        program.terms.write(call, Expr::Atom(alone));
    }
    loop {
        super::canonical(program);
        let known: HashMap<FnId, ConstId> = program
            .function_ids()
            .filter(|id| waited.get(id.index()).copied().unwrap_or(false))
            .filter_map(|id| Some((id, constant_result(program, id)?)))
            .collect();
        let callees: Vec<FnId> = known.keys().copied().collect();
        let calls = calls_of(program, &callees);
        if calls.is_empty() {
            return;
        }
        for (_, call, _) in calls {
            let Expr::Call(callee, _) = program.expr(call) else {
                unreachable!("found as a call")
            };
            program.terms.write(call, Expr::Static(known[&callee]));
        }
    }
}

/// What the function returns, where it does nothing else.
fn constant_result(program: &Program, id: FnId) -> Option<ConstId> {
    let body = program.function(id).body()?;
    match (program.bindings(body.bindings), program.expr(body.tail)) {
        ([], Expr::Static(value)) => Some(value),
        (&[only], Expr::Atom(atom)) if atom.0.index() == program.params(id).len() => {
            match program.expr(only) {
                Expr::Static(value) => Some(value),
                _ => None,
            }
        }
        _ => None,
    }
}

struct Pass {
    routines: Routines,
    waits: Vec<bool>,
    sites: HashMap<At, Site>,
    classes: Classes,
    after: HashMap<usize, After>,
    copies: HashMap<FnId, FnId>,
    /// What stands where a task never comes.
    never: FnId,
}

/// The value given to what follows it, in the function that gives it.
fn given() -> Atom {
    Atom(Local::at(1))
}

/// What a copy is of: the function, the node of what its result is given to, and what a
/// pause whose answer is [`given`] never returns in a task.
#[derive(Clone, Copy)]
struct Source {
    function: FnId,
    node: usize,
    absent: Option<CtorId>,
}

impl Source {
    fn of(function: FnId) -> Self {
        Self {
            function,
            node: function.index(),
            absent: None,
        }
    }

    const fn at(self, node: usize) -> Self {
        Self { node, ..self }
    }
}

impl Pass {
    fn run(&mut self, program: &mut Program) {
        // Find the copies wanted and the sites in them.
        let mut wanted: Vec<FnId> = self.routines.starts.clone();
        let mut seen = wanted.clone();
        while let Some(id) = wanted.pop() {
            let body = program.function(id).body().expect("a waiting body");
            let types = program.params(id).to_vec();
            let literals = vec![None; types.len()];
            let mut called = Vec::new();
            self.discover(program, id, id.index(), body, types, literals, &mut called);
            for id in called {
                if !seen.contains(&id) {
                    seen.push(id);
                    wanted.push(id);
                }
            }
        }
        // Declare what follows a value of each type, then what is kept. What follows an
        // answer is a task.
        let answer = self.routines.pause.index();
        self.declare_after(
            program,
            answer,
            program.function(self.routines.pause).result,
        );
        for &id in &seen {
            self.declare_after(program, id.index(), program.function(id).result);
        }
        let mut order: Vec<At> = self.sites.keys().copied().collect();
        order.sort_unstable();
        for &at in &order {
            let bound = *self.sites[&at].types.last().expect("the bound local");
            let node = self.sites[&at].node;
            self.declare_after(program, node, bound);
            let class = self.classes.of(node);
            self.after.get_mut(&class).expect("declared").sites.push(at);
        }
        self.define_after(program);
        for &id in &seen {
            if !self.routines.starts.contains(&id) {
                let next = self.next(id.index()).id;
                let mut params = program.params(id).to_vec();
                params.push(next);
                let name = format!("{}.task", program.name(program.function(id).name));
                let copy = program.declare(&name, &params, self.routines.step);
                self.copies.insert(id, copy);
            }
        }
        for &id in &seen {
            self.define_copy(program, id);
        }
        let given: Vec<usize> = self.after.keys().copied().collect();
        for class in given {
            self.define_give(program, class);
        }
        // Resuming a task gives it the answer.
        let args = [Atom(Local::at(0)), Atom(Local::at(1))];
        let args = program.terms.store_atoms(args.into_iter());
        let tail = program.terms.push(Expr::Call(self.next(answer).give, args));
        let body = program.terms.store_body(&[], tail);
        program.replace_body(self.routines.resume, body);
    }

    /// What follows the value a node is given.
    fn next(&self, node: usize) -> &After {
        &self.after[&self.classes.of(node)]
    }

    fn expr_waits(&self, program: &Program, id: ExprId) -> bool {
        super::walk::nested(program, [id]).any(|expr| match program.expr(expr) {
            Expr::Call(callee, _) => {
                self.waits[callee.index()] && !self.routines.starts.contains(&callee)
            }
            _ => false,
        })
    }

    fn discover(
        &mut self,
        program: &Program,
        function: FnId,
        node: usize,
        body: Body,
        mut types: Vec<TypeId>,
        mut literals: Vec<Option<ConstId>>,
        called: &mut Vec<FnId>,
    ) {
        let bindings = body.bindings.range();
        for slot in bindings.clone() {
            let expr = program.terms.binding(slot);
            let waits = self.expr_waits(program, expr);
            let bound = if waits { self.classes.add() } else { 0 };
            if waits {
                self.discover_in(program, function, bound, expr, &types, &literals, called);
            }
            let ty = type_of(program, expr, &mut types);
            types.push(ty);
            literals.push(match program.expr(expr) {
                Expr::Static(value) => Some(value),
                _ => None,
            });
            if waits {
                let rest = Body {
                    bindings: Range::of(slot + 1, bindings.end - slot - 1),
                    tail: body.tail,
                };
                let mut live: Vec<usize> = super::walk::within(program, rest)
                    .flat_map(|id| super::walk::operands(program, id).collect::<Vec<_>>())
                    .map(|atom| atom.0.index())
                    .filter(|&at| at + 1 < types.len() && literals[at].is_none())
                    .collect();
                live.sort_unstable();
                live.dedup();
                let site = Site {
                    rest,
                    function,
                    ctor: None,
                    types: types.clone(),
                    literals: literals.clone(),
                    live,
                    outer: node,
                    node: bound,
                    alone: self.alone(program, expr, &literals),
                };
                assert!(
                    self.sites.insert((function, slot), site).is_none(),
                    "shared terms"
                );
                return self.discover(program, function, node, rest, types, literals, called);
            }
        }
        if self.expr_waits(program, body.tail) {
            self.discover_in(
                program, function, node, body.tail, &types, &literals, called,
            );
        }
    }

    /// What a pause returns outside a task alone, where that is a constructor by itself.
    fn alone(
        &self,
        program: &Program,
        expr: ExprId,
        literals: &[Option<ConstId>],
    ) -> Option<CtorId> {
        match program.expr(expr) {
            Expr::Call(callee, args) if callee == self.routines.pause => {
                let alone = literals[program.atoms(args)[1].0.index()]?;
                match program.constant(alone).view() {
                    crate::ConstantView::Constructor(alone) => Some(alone.constructor()),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn discover_in(
        &mut self,
        program: &Program,
        function: FnId,
        node: usize,
        expr: ExprId,
        types: &[TypeId],
        literals: &[Option<ConstId>],
        called: &mut Vec<FnId>,
    ) {
        match program.expr(expr) {
            Expr::Call(callee, _) => {
                if type_shape(program, program.function(callee).result) != TypeShape::Uninhabited {
                    self.classes.join(node, callee.index());
                }
                if callee != self.routines.pause {
                    called.push(callee);
                }
            }
            Expr::Match(_, arms) => {
                for arm in program.arms(arms).to_vec() {
                    let mut types = types.to_vec();
                    types.extend(program.fields(arm.ctor));
                    let mut literals = literals.to_vec();
                    literals.resize(types.len(), None);
                    self.discover(program, function, node, arm.body, types, literals, called);
                }
            }
            _ => unreachable!("only a call or a match waits"),
        }
    }

    fn declare_after(&mut self, program: &mut Program, node: usize, of: TypeId) {
        let class = self.classes.of(node);
        if self.after.contains_key(&class) {
            return;
        }
        let name = format!("After{class}({})", program.name(program.type_(of).name));
        let id = if class == self.classes.of(self.routines.pause.index()) {
            self.routines.task
        } else {
            program.declare_type(&name)
        };
        let give = program.declare(&format!("give {name}"), &[id, of], self.routines.step);
        self.after.insert(
            class,
            After {
                value: of,
                id,
                sites: Vec::new(),
                give,
                end: None,
            },
        );
    }

    fn define_after(&mut self, program: &mut Program) {
        let mut every: Vec<usize> = self.after.keys().copied().collect();
        every.sort_unstable();
        for class in every {
            let after = &self.after[&class];
            let ends = after.value == self.routines.step
                || type_shape(program, after.value) == TypeShape::Uninhabited
                || after.sites.is_empty();
            let mut ctors: Vec<(String, Vec<TypeId>)> = Vec::new();
            if ends {
                ctors.push(("End".to_owned(), Vec::new()));
            }
            for (at, key) in after.sites.iter().enumerate() {
                let site = &self.sites[key];
                let mut fields: Vec<TypeId> = site.live.iter().map(|&l| site.types[l]).collect();
                fields.push(self.next(site.outer).id);
                let name = program.name(program.function(site.function).name);
                ctors.push((format!("{name}.{at}"), fields));
            }
            let declared: Vec<_> = ctors
                .iter()
                .map(|(name, fields)| constructor(name.as_str(), fields.as_slice()))
                .collect();
            let id = after.id;
            if id == self.routines.task {
                program.redefine_type(id, &declared);
            } else {
                program.define_type(id, &declared);
            }
            let skip = usize::from(ends);
            let ctors: Vec<CtorId> = tags(program, id)
                .map(|tag| program.ctor_at(id, tag))
                .collect();
            let after = self.after.get_mut(&class).expect("declared");
            after.end = ends.then(|| ctors[0]);
            for (key, ctor) in after.sites.iter().zip(ctors.iter().skip(skip)) {
                self.sites.get_mut(key).expect("a site").ctor = Some(*ctor);
            }
        }
    }

    fn define_copy(&self, program: &mut Program, id: FnId) {
        let body = program.function(id).body().expect("a waiting body");
        let arity = program.params(id).len();
        let locals: Vec<Atom> = (0..arity).map(|at| Atom(Local::at(at))).collect();
        let runner = self.routines.starts.contains(&id);
        let mut scope = Scope::at(if runner { arity } else { arity + 1 });
        let next = if runner {
            let end = self.next(id.index()).end.expect("a runner's end");
            copy::push(program, &mut scope, Expr::Con(end, Range::EMPTY))
        } else {
            Atom(Local::at(arity))
        };
        let result = self.body(program, Source::of(id), body, locals, &mut scope, next);
        let body = copy::close(program, scope, result);
        program.replace_body(self.copies.get(&id).copied().unwrap_or(id), body);
    }

    /// `give(After(T), T)`: a match on what follows, each arm the rest of a
    /// function from where it waited.
    fn define_give(&self, program: &mut Program, class: usize) {
        let after = &self.after[&class];
        let mut arms = Vec::new();
        let value = given();
        if let Some(end) = after.end {
            let body = if after.value == self.routines.step {
                let tail = program.terms.push(Expr::Atom(value));
                program.terms.store_body(&[], tail)
            } else {
                // Nothing returns here.
                let tail = program.terms.push(Expr::Match(value, Range::EMPTY));
                program.terms.store_body(&[], tail)
            };
            arms.push(Arm { ctor: end, body });
        }
        for key in &after.sites {
            let site = &self.sites[key];
            let kept = site.live.len();
            let mut scope = Scope::at(2 + kept + 1);
            let next = Atom(Local::at(2 + kept));
            let mut locals = vec![Atom(Local::at(0)); site.types.len()];
            for (at, &level) in site.live.iter().enumerate() {
                locals[level] = Atom(Local::at(2 + at));
            }
            let read: Vec<usize> = super::walk::within(program, site.rest)
                .flat_map(|id| super::walk::operands(program, id).collect::<Vec<_>>())
                .map(|atom| atom.0.index())
                .collect();
            for (level, literal) in site.literals.iter().enumerate() {
                if let Some(value) = literal
                    && read.contains(&level)
                {
                    locals[level] = copy::push(program, &mut scope, Expr::Static(*value));
                }
            }
            *locals.last_mut().expect("the bound local") = value;
            let source = Source {
                function: site.function,
                node: site.outer,
                absent: site.alone,
            };
            let result = self.body(program, source, site.rest, locals, &mut scope, next);
            let body = copy::close(program, scope, result);
            arms.push(Arm {
                ctor: site.ctor.expect("declared"),
                body,
            });
        }
        let arms = program.terms.store_arms(&arms);
        let tail = program.terms.push(Expr::Match(Atom(Local::at(0)), arms));
        let body = program.terms.store_body(&[], tail);
        program.replace_body(after.give, body);
    }

    /// Writes `body` with its result given to `next`.
    fn body(
        &self,
        program: &mut Program,
        source: Source,
        body: Body,
        mut locals: Vec<Atom>,
        scope: &mut Scope,
        next: Atom,
    ) -> Atom {
        for slot in body.bindings.range() {
            let expr = program.terms.binding(slot);
            if self.expr_waits(program, expr) {
                let site = &self.sites[&(source.function, slot)];
                let kept = site.live.iter().map(|&at| locals[at]).chain([next]);
                let kept = program
                    .terms
                    .store_atoms(kept.collect::<Vec<_>>().into_iter());
                let frame = Expr::Con(site.ctor.expect("declared"), kept);
                let frame = copy::push(program, scope, frame);
                let source = source.at(site.node);
                return self.tail(program, source, expr, &locals, scope, frame);
            }
            let value = copy::expr(program, expr, &locals, scope, None);
            locals.push(value);
        }
        self.tail(program, source, body.tail, &locals, scope, next)
    }

    fn tail(
        &self,
        program: &mut Program,
        source: Source,
        expr: ExprId,
        locals: &[Atom],
        scope: &mut Scope,
        next: Atom,
    ) -> Atom {
        if !self.expr_waits(program, expr) {
            let value = copy::expr(program, expr, locals, scope, None);
            if let Expr::Call(callee, _) = program.expr(expr)
                && never_returns(program, callee)
            {
                return copy::push(program, scope, Expr::Match(value, Range::EMPTY));
            }
            let args = program.terms.store_atoms([next, value].into_iter());
            let give = self.next(source.node).give;
            return copy::push(program, scope, Expr::Call(give, args));
        }
        match program.expr(expr) {
            Expr::Call(callee, args) => {
                let mut args: Vec<Atom> = program
                    .atoms(args)
                    .iter()
                    .map(|atom| locals[atom.0.index()])
                    .collect();
                if callee == self.routines.pause {
                    let paused = program.terms.store_atoms([args[0], next].into_iter());
                    return copy::push(program, scope, Expr::Con(self.routines.paused, paused));
                }
                args.push(if never_returns(program, callee) {
                    let end = self.next(callee.index()).end;
                    let end = Expr::Con(end.expect("a call that never returns"), Range::EMPTY);
                    copy::push(program, scope, end)
                } else {
                    next
                });
                let args = program.terms.store_atoms(args.into_iter());
                copy::push(program, scope, Expr::Call(self.copies[&callee], args))
            }
            Expr::Match(on, arms) => {
                let on = locals[on.0.index()];
                let mut rebuilt = Vec::new();
                for arm in program.arms(arms).to_vec() {
                    let fields = program.fields(arm.ctor).len();
                    let mut inner = Scope::at(scope.level + fields);
                    let value = if on == given() && source.absent == Some(arm.ctor) {
                        self.never(program, on, &mut inner)
                    } else {
                        let mut within = locals.to_vec();
                        within.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
                        self.body(program, source, arm.body, within, &mut inner, next)
                    };
                    rebuilt.push(Arm {
                        ctor: arm.ctor,
                        body: copy::close(program, inner, value),
                    });
                }
                let arms = program.terms.store_arms(&rebuilt);
                copy::push(program, scope, Expr::Match(on, arms))
            }
            _ => unreachable!("only a call or a match waits"),
        }
    }

    /// Stands where a task never comes, passed the answer that it is never given.
    fn never(&self, program: &mut Program, answer: Atom, scope: &mut Scope) -> Atom {
        let answer = program.terms.store_atoms(std::iter::once(answer));
        copy::push(program, scope, Expr::Call(self.never, answer))
    }
}

/// `never(answer)`, which nothing calls as the program runs and which calls itself.
fn declare_never(program: &mut Program, answer: TypeId, step: TypeId) -> FnId {
    let id = program.declare("never", &[answer], step);
    let args = program
        .terms
        .store_atoms(std::iter::once(Atom(Local::at(0))));
    let tail = program.terms.push(Expr::Call(id, args));
    let body = program.terms.store_body(&[], tail);
    program.replace_body(id, body);
    id
}

fn never_returns(program: &Program, callee: FnId) -> bool {
    type_shape(program, program.function(callee).result) == TypeShape::Uninhabited
}

/// The type of an expression whose locals have `types`.
fn type_of(program: &Program, expr: ExprId, types: &mut Vec<TypeId>) -> TypeId {
    match program.expr(expr) {
        Expr::Atom(atom) => types[atom.0.index()],
        Expr::Static(value) => program.constant(value).owner(),
        Expr::Con(ctor, _) => program.ctor(ctor).owner,
        Expr::Call(callee, _) => program.function(callee).result,
        Expr::Match(_, arms) => {
            let mut found = None;
            for arm in program.arms(arms) {
                let outer = types.len();
                types.extend(program.fields(arm.ctor));
                for &binding in program.bindings(arm.body.bindings) {
                    let ty = type_of(program, binding, types);
                    types.push(ty);
                }
                let ty = type_of(program, arm.body.tail, types);
                types.truncate(outer);
                if type_shape(program, ty) != TypeShape::Uninhabited {
                    return ty;
                }
                found = Some(ty);
            }
            found.expect("a match with an arm")
        }
    }
}

/// Makes the type that `wrap` returns the sum of every type that is wrapped, and writes
/// `wrap` and `unwrap` of each.
fn define_wrapped(program: &mut Program) {
    let wraps = provided(program, "wrap");
    let unwraps = provided(program, "unwrap");
    let Some(wrapped) = wraps
        .first()
        .map(|&id| program.function(id).result)
        .or_else(|| unwraps.first().map(|&id| program.params(id)[0]))
    else {
        return;
    };
    let mut kept: Vec<TypeId> = Vec::new();
    let passed = wraps.iter().map(|&id| program.params(id)[0]);
    let returned = unwraps.iter().map(|&id| program.function(id).result);
    for ty in passed.chain(returned) {
        if !kept.contains(&ty) {
            kept.push(ty);
        }
    }
    let names: Vec<String> = kept
        .iter()
        .map(|&ty| format!("Wrapped({})", program.name(program.type_(ty).name)))
        .collect();
    let fields: Vec<[TypeId; 1]> = kept.iter().map(|&ty| [ty]).collect();
    let ctors: Vec<_> = names
        .iter()
        .zip(&fields)
        .map(|(name, fields)| constructor(name.as_str(), fields.as_slice()))
        .collect();
    program.redefine_type(wrapped, &ctors);
    let of = |program: &Program, ty: TypeId| {
        let at = kept.iter().position(|&each| each == ty).expect("kept");
        program.ctor_at(wrapped, u32::try_from(at).expect("few"))
    };
    for id in wraps {
        let ctor = of(program, program.params(id)[0]);
        let args = program
            .terms
            .store_atoms(std::iter::once(Atom(Local::at(0))));
        let tail = program.terms.push(Expr::Con(ctor, args));
        let body = program.terms.store_body(&[], tail);
        program.replace_body(id, body);
    }
    for id in unwraps {
        let wanted = of(program, program.function(id).result);
        let arms: Vec<Arm> = tags(program, wrapped)
            .map(|tag| {
                let ctor = program.ctor_at(wrapped, tag);
                let expr = if ctor == wanted {
                    Expr::Atom(Atom(Local::at(1)))
                } else {
                    // Never reached: what was wrapped is unwrapped as what it was.
                    let args = program
                        .terms
                        .store_atoms(std::iter::once(Atom(Local::at(0))));
                    Expr::Call(id, args)
                };
                let tail = program.terms.push(expr);
                let body = program.terms.store_body(&[], tail);
                Arm { ctor, body }
            })
            .collect();
        let arms = program.terms.store_arms(&arms);
        let tail = program.terms.push(Expr::Match(Atom(Local::at(0)), arms));
        let body = program.terms.store_body(&[], tail);
        program.replace_body(id, body);
    }
}

/// Writes `key_of(value, rest)`, which puts before `rest` the place of the value's
/// constructor, where it has others, and then its fields. The type of `rest` is a chain of
/// numbers.
fn define_keys(program: &mut Program) {
    let mut known: HashMap<TypeId, FnId> = provided(program, "key_of")
        .into_iter()
        .map(|id| (program.params(id)[0], id))
        .collect();
    let mut waiting: Vec<TypeId> = known.keys().copied().collect();
    waiting.sort_unstable();
    let Some(chain) = waiting.first().map(|ty| program.function(known[ty]).result) else {
        return;
    };
    let link = tags(program, chain)
        .map(|tag| program.ctor_at(chain, tag))
        .find(|&ctor| program.fields(ctor).len() == 2)
        .expect("a chain has a link");
    let number = program.fields(link)[0];
    let (value, rest) = (Atom(Local::at(0)), Atom(Local::at(1)));
    while let Some(ty) = waiting.pop() {
        let id = known[&ty];
        if matches!(type_shape(program, ty), TypeShape::Natural { .. }) {
            assert!(ty == number, "one type of numbers");
            let args = program.terms.store_atoms([value, rest].into_iter());
            let tail = program.terms.push(Expr::Con(link, args));
            let body = program.terms.store_body(&[], tail);
            program.replace_body(id, body);
            continue;
        }
        // The error of what cannot fail has no value, so nothing calls this.
        if type_shape(program, ty) == TypeShape::Uninhabited {
            let tail = program.terms.push(Expr::Atom(rest));
            let body = program.terms.store_body(&[], tail);
            program.replace_body(id, body);
            continue;
        }
        let mut arms = Vec::new();
        let is_choice = program.ctors(ty).len() > 1;
        for tag in tags(program, ty) {
            let ctor = program.ctor_at(ty, tag);
            let fields = program.fields(ctor).to_vec();
            let mut scope = Scope::at(2 + fields.len());
            let mut key = rest;
            for (at, &field) in fields.iter().enumerate().rev() {
                let callee = *known.entry(field).or_insert_with(|| {
                    waiting.push(field);
                    let name = format!("key of {}", program.name(program.type_(field).name));
                    program.declare(&name, &[field, chain], chain)
                });
                let args = [Atom(Local::at(2 + at)), key];
                let args = program.terms.store_atoms(args.into_iter());
                key = copy::push(program, &mut scope, Expr::Call(callee, args));
            }
            if is_choice {
                let tag = program
                    .intern_number(number, u64::from(tag))
                    .expect("a number");
                let tag = copy::push(program, &mut scope, Expr::Static(tag));
                let args = program.terms.store_atoms([tag, key].into_iter());
                key = copy::push(program, &mut scope, Expr::Con(link, args));
            }
            arms.push(Arm {
                ctor,
                body: copy::close(program, scope, key),
            });
        }
        let arms = program.terms.store_arms(&arms);
        let tail = program.terms.push(Expr::Match(value, arms));
        let body = program.terms.store_body(&[], tail);
        program.replace_body(id, body);
    }
}

fn tags(program: &Program, ty: TypeId) -> std::ops::Range<u32> {
    0..u32::try_from(program.ctors(ty).len()).expect("few")
}
