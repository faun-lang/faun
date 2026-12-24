//! Splitting what waits in a task into states. A prototype: it knows by name the
//! functions of a target's `tasks` module that it completes.
//!
//! `task_start!(value, work)` runs `work` until it calls `task_pause!(ask)`, and returns
//! `Paused(ask, task)`. `task_resume!(task, answer)` goes on from there. Every function
//! between the two that reaches a pause gets a copy that takes what to do next as a
//! value, `After(T)`: one constructor for each place a waiting call is bound, whose
//! fields are the locals read later and what the caller does next. Each copy returns a
//! `Step`. Nothing is stored but data, and every call between copies is in tail position.
//!
//! The split needs two rules. A waiting call in tail position is passed the same `next`.
//! One that is bound is passed a frame of the rest.
//!
//! What a task runs may start tasks in turn, since a call of `task_start!` or
//! `task_resume!` returns to where it is and does not wait itself.
//!
//! Beside these it gives bodies to `task_is_running!`, `True` in a copy and `False`
//! elsewhere; `tasks_are_used!` and `orders_are_tried!`, whether it has a
//! task and a call of `task_encode!`; `task_pack!` and `task_unpack!`, through a sum of every
//! type that is packed, so that tasks of different results have one type; and
//! `task_encode!`, which writes a paused task as a list of numbers for a test to compare.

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

struct Names {
    /// `Paused`, and the one constructor of `Task`.
    paused: CtorId,
    task: CtorId,
    step: TypeId,
    runners: Vec<FnId>,
    resume: FnId,
    pause: FnId,
    /// `task_is_running!`, which is `True` in a copy and `False` elsewhere.
    in_task: Option<FnId>,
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
    let is_used = has_tasks(program);
    let is_tried = is_used && !all_called(program, "task_encode!").is_empty();
    let used = answer(program, "tasks_are_used!", is_used);
    let tried = answer(program, "orders_are_tried!", is_tried);
    if used || tried {
        super::canonical(program);
        super::sweep::sweep(program);
    }
    let Some(names) = names(program).filter(|_| is_used) else {
        return;
    };
    define_any(program);
    let waits = waiting(program, &names);
    let mut pass = Pass {
        waits,
        sites: HashMap::default(),
        classes: Classes((0..program.functions().len()).collect()),
        after: HashMap::default(),
        copies: HashMap::default(),
        names,
    };
    pass.run(program);
    define_encoding(program);
    program.redefined();
    super::sweep::sweep(program);
}

fn names(program: &Program) -> Option<Names> {
    let called = |name: &str| -> Vec<FnId> {
        program
            .function_ids()
            .filter(|&id| program.name(program.function(id).name) == name)
            .collect()
    };
    let runners = called("task_start!");
    let &resume = called("task_resume!").first()?;
    let &pause = called("task_pause!").first()?;
    let step = program.function(resume).result;
    let paused = program.ctor_at(step, 1);
    let task_type = *program.fields(paused).last()?;
    Some(Names {
        paused,
        task: program.ctor_at(task_type, 0),
        step,
        runners,
        resume,
        pause,
        in_task: called("task_is_running!").first().copied(),
    })
}

/// Which functions reach a pause.
fn waiting(program: &Program, names: &Names) -> Vec<bool> {
    let graph = program.graph();
    let calls = &graph.calls;
    let mut waits = vec![false; calls.len()];
    waits[names.pause.index()] = true;
    loop {
        let mut changed = false;
        for (at, callees) in calls.iter().enumerate() {
            if !waits[at]
                && callees.iter().any(|id| {
                    waits[id.index()] && !names.runners.contains(id) && *id != names.resume
                })
            {
                waits[at] = true;
                changed = true;
            }
        }
        if !changed {
            // What a runner calls returns to it, so nothing above one waits.
            waits[names.resume.index()] = false;
            return waits;
        }
    }
}

struct Pass {
    names: Names,
    waits: Vec<bool>,
    sites: HashMap<At, Site>,
    classes: Classes,
    after: HashMap<usize, After>,
    copies: HashMap<FnId, FnId>,
}

impl Pass {
    fn run(&mut self, program: &mut Program) {
        // Find the copies wanted and the sites in them.
        let mut wanted: Vec<FnId> = self.names.runners.clone();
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
        // Declare what follows a value of each type, then what is kept.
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
        let answer = self.names.pause.index();
        self.declare_after(program, answer, program.function(self.names.pause).result);
        self.define_after(program);
        let after_answer = self.next(answer).id;
        program.retype_field(self.names.task, 0, after_answer);
        for &id in &seen {
            if !self.names.runners.contains(&id) {
                let next = self.next(id.index()).id;
                let mut params = program.params(id).to_vec();
                params.push(next);
                let name = format!("{}.task", program.name(program.function(id).name));
                let copy = program.declare(&name, &params, self.names.step);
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
        // `task_resume!(Task(next), answer)` gives the answer to `next`.
        let arity = program.params(self.names.resume).len();
        let mut scope = Scope::at(arity + 1);
        let args = program
            .terms
            .store_atoms([Atom(Local::at(arity)), Atom(Local::at(1))].into_iter());
        let give = self.next(answer).give;
        let call = copy::push(program, &mut scope, Expr::Call(give, args));
        let body = copy::close(program, scope, call);
        let arms = program.terms.store_arms(&[Arm {
            ctor: self.names.task,
            body,
        }]);
        let tail = program.terms.push(Expr::Match(Atom(Local::at(0)), arms));
        let body = program.terms.store_body(&[], tail);
        program.replace_body(self.names.resume, body);
    }

    /// Copies an expression that does not wait. In it a task is running.
    fn plain(
        &self,
        program: &mut Program,
        expr: ExprId,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        let Some(in_task) = self.names.in_task else {
            return copy::expr(program, expr, locals, scope, None);
        };
        let truth = program.ctor_at(program.function(in_task).result, 1);
        copy::expr(
            program,
            expr,
            locals,
            scope,
            Some(&mut |program, _, _, expr| match expr {
                Expr::Call(callee, _) if callee == in_task => {
                    let none = program.terms.store_atoms(Vec::<Atom>::new().into_iter());
                    Expr::Con(truth, none)
                }
                other => other,
            }),
        )
    }

    /// What follows the value a node is given.
    fn next(&self, node: usize) -> &After {
        &self.after[&self.classes.of(node)]
    }

    fn expr_waits(&self, program: &Program, id: ExprId) -> bool {
        super::walk::nested(program, [id]).any(|expr| match program.expr(expr) {
            Expr::Call(callee, _) => {
                self.waits[callee.index()] && !self.names.runners.contains(&callee)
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
                if callee != self.names.pause {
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
        let id = program.declare_type(&name);
        let give = program.declare(&format!("give {name}"), &[id, of], self.names.step);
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
            let ends = after.value == self.names.step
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
            program.define_type(id, &declared);
            let skip = usize::from(ends);
            let ctors: Vec<CtorId> = (0..u32::try_from(declared.len()).expect("few"))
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
        let runner = self.names.runners.contains(&id);
        let mut scope = Scope::at(if runner { arity } else { arity + 1 });
        let next = if runner {
            let end = self.next(id.index()).end.expect("a runner's end");
            let none = program
                .terms
                .store_atoms(std::iter::empty::<Atom>().collect::<Vec<_>>().into_iter());
            copy::push(program, &mut scope, Expr::Con(end, none))
        } else {
            Atom(Local::at(arity))
        };
        let result = self.body(program, id, id.index(), body, locals, &mut scope, next);
        let body = copy::close(program, scope, result);
        program.replace_body(self.copies.get(&id).copied().unwrap_or(id), body);
    }

    /// `give(After(T), T)`: a match on what follows, each arm the rest of a
    /// function from where it waited.
    fn define_give(&self, program: &mut Program, class: usize) {
        let after = &self.after[&class];
        let mut arms = Vec::new();
        let value = Atom(Local::at(1));
        if let Some(end) = after.end {
            let body = if after.value == self.names.step {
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
            let result = self.body(
                program,
                site.function,
                site.outer,
                site.rest,
                locals,
                &mut scope,
                next,
            );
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
    #[allow(clippy::too_many_arguments, reason = "a proof of concept")]
    fn body(
        &self,
        program: &mut Program,
        function: FnId,
        node: usize,
        body: Body,
        mut locals: Vec<Atom>,
        scope: &mut Scope,
        next: Atom,
    ) -> Atom {
        for slot in body.bindings.range() {
            let expr = program.terms.binding(slot);
            if self.expr_waits(program, expr) {
                let site = &self.sites[&(function, slot)];
                let mut kept: Vec<Atom> = site.live.iter().map(|&at| locals[at]).collect();
                kept.push(next);
                let kept = program.terms.store_atoms(kept.iter().copied());
                let frame = copy::push(
                    program,
                    scope,
                    Expr::Con(site.ctor.expect("declared"), kept),
                );
                return self.tail(program, function, site.node, expr, &locals, scope, frame);
            }
            let value = self.plain(program, expr, &locals, scope);
            locals.push(value);
        }
        self.tail(program, function, node, body.tail, &locals, scope, next)
    }

    #[allow(clippy::too_many_arguments, reason = "a proof of concept")]
    fn tail(
        &self,
        program: &mut Program,
        function: FnId,
        node: usize,
        expr: ExprId,
        locals: &[Atom],
        scope: &mut Scope,
        next: Atom,
    ) -> Atom {
        if !self.expr_waits(program, expr) {
            let value = self.plain(program, expr, locals, scope);
            if let Expr::Call(callee, _) = program.expr(expr)
                && type_shape(program, program.function(callee).result) == TypeShape::Uninhabited
            {
                return copy::push(program, scope, Expr::Match(value, Range::EMPTY));
            }
            let args = program.terms.store_atoms([next, value].into_iter());
            let give = self.next(node).give;
            return copy::push(program, scope, Expr::Call(give, args));
        }
        match program.expr(expr) {
            Expr::Call(callee, args) => {
                let mut args: Vec<Atom> = program
                    .atoms(args)
                    .iter()
                    .map(|atom| locals[atom.0.index()])
                    .collect();
                if callee == self.names.pause {
                    let next = program.terms.store_atoms(std::iter::once(next));
                    let task = copy::push(program, scope, Expr::Con(self.names.task, next));
                    // The rest is what the placeholder needs to be an effect.
                    args.truncate(program.fields(self.names.paused).len() - 1);
                    args.push(task);
                    let args = program.terms.store_atoms(args.into_iter());
                    return copy::push(program, scope, Expr::Con(self.names.paused, args));
                }
                let returned = program.function(callee).result;
                let next = if type_shape(program, returned) == TypeShape::Uninhabited {
                    let end = self
                        .next(callee.index())
                        .end
                        .expect("a call that never returns");
                    let none = program.terms.store_atoms(Vec::<Atom>::new().into_iter());
                    copy::push(program, scope, Expr::Con(end, none))
                } else {
                    next
                };
                args.push(next);
                let args = program.terms.store_atoms(args.into_iter());
                copy::push(program, scope, Expr::Call(self.copies[&callee], args))
            }
            Expr::Match(on, arms) => {
                let mut rebuilt = Vec::new();
                for arm in program.arms(arms).to_vec() {
                    let fields = program.fields(arm.ctor).len();
                    let mut inner = Scope::at(scope.level + fields);
                    let mut within = locals.to_vec();
                    within.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
                    let value =
                        self.body(program, function, node, arm.body, within, &mut inner, next);
                    rebuilt.push(Arm {
                        ctor: arm.ctor,
                        body: copy::close(program, inner, value),
                    });
                }
                let arms = program.terms.store_arms(&rebuilt);
                copy::push(program, scope, Expr::Match(locals[on.0.index()], arms))
            }
            _ => unreachable!("only a call or a match waits"),
        }
    }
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

/// Every function of a name.
fn all_called(program: &Program, name: &str) -> Vec<FnId> {
    program
        .function_ids()
        .filter(|&id| program.name(program.function(id).name) == name)
        .collect()
}

/// Whether the program starts a task. What waits reaches the loop that runs tasks, so the
/// question is whether one is left where every wait is told that there is none.
fn has_tasks(program: &Program) -> bool {
    let starts = |program: &Program| !all_called(program, "task_start!").is_empty();
    if !starts(program) {
        return false;
    }
    let mut without = program.clone();
    if !answer(&mut without, "tasks_are_used!", false) {
        return true;
    }
    super::canonical(&mut without);
    super::sweep::sweep(&mut without);
    starts(&without)
}

/// Puts what a function returns in place of each call of it, and returns whether there
/// was one. Done before recognition, which a branch on the call would hide a loop from.
fn answer(program: &mut Program, name: &str, truth: bool) -> bool {
    let questions = all_called(program, name);
    let asked: Vec<(ExprId, FnId)> = program
        .functions()
        .iter()
        .filter_map(super::model::Function::body)
        .flat_map(|body| super::walk::within(program, body))
        .filter_map(|id| match program.expr(id) {
            Expr::Call(callee, _) if questions.contains(&callee) => Some((id, callee)),
            _ => None,
        })
        .collect();
    for &(id, callee) in &asked {
        let answer = program.ctor_at(program.function(callee).result, u32::from(truth));
        let none = program.terms.store_atoms(Vec::<Atom>::new().into_iter());
        program.terms.write(id, Expr::Con(answer, none));
    }
    !asked.is_empty()
}

/// Makes `Any` the sum of every type that `task_pack!` is passed, and defines `task_pack!`
/// and `task_unpack!` of each.
fn define_any(program: &mut Program) {
    let packs = all_called(program, "task_pack!");
    let unpacks = all_called(program, "task_unpack!");
    let Some(any) = packs
        .first()
        .map(|&id| program.function(id).result)
        .or_else(|| unpacks.first().map(|&id| program.params(id)[0]))
    else {
        return;
    };
    let mut kept: Vec<TypeId> = Vec::new();
    for ty in packs
        .iter()
        .map(|&id| program.params(id)[0])
        .chain(unpacks.iter().map(|&id| program.function(id).result))
    {
        if !kept.contains(&ty) {
            kept.push(ty);
        }
    }
    for &id in &unpacks {
        let ty = program.function(id).result;
        if !packs.iter().any(|&pack| program.params(pack)[0] == ty) {
            eprintln!("never packed: {}", program.name(program.type_(ty).name));
        }
    }
    let names: Vec<String> = kept
        .iter()
        .map(|&ty| format!("Any({})", program.name(program.type_(ty).name)))
        .collect();
    let fields: Vec<[TypeId; 1]> = kept.iter().map(|&ty| [ty]).collect();
    let ctors: Vec<_> = names
        .iter()
        .zip(&fields)
        .map(|(name, fields)| constructor(name.as_str(), fields.as_slice()))
        .collect();
    program.redefine_type(any, &ctors);
    let at =
        |ty: TypeId| u32::try_from(kept.iter().position(|&k| k == ty).expect("kept")).expect("few");
    for id in packs {
        let ctor = program.ctor_at(any, at(program.params(id)[0]));
        let args = program
            .terms
            .store_atoms(std::iter::once(Atom(Local::at(0))));
        let tail = program.terms.push(Expr::Con(ctor, args));
        let body = program.terms.store_body(&[], tail);
        program.replace_body(id, body);
    }
    for id in unpacks {
        let wanted = at(program.function(id).result);
        let mut arms = Vec::new();
        for tag in 0..u32::try_from(kept.len()).expect("few") {
            let expr = if tag == wanted {
                Expr::Atom(Atom(Local::at(1)))
            } else {
                // Never reached: what was packed is unpacked as what it was.
                let args = program
                    .terms
                    .store_atoms(std::iter::once(Atom(Local::at(0))));
                Expr::Call(id, args)
            };
            let tail = program.terms.push(expr);
            arms.push(Arm {
                ctor: program.ctor_at(any, tag),
                body: program.terms.store_body(&[], tail),
            });
        }
        let arms = program.terms.store_arms(&arms);
        let tail = program.terms.push(Expr::Match(Atom(Local::at(0)), arms));
        let body = program.terms.store_body(&[], tail);
        program.replace_body(id, body);
    }
}

/// `task_encode!(out, value)` appends the value to a list of numbers: each constructor's
/// place and then its fields, with `task_note!` for a number.
fn define_encoding(program: &mut Program) {
    let encoders = all_called(program, "task_encode!");
    let Some(&note) = all_called(program, "task_note!").first() else {
        return;
    };
    let mut known: HashMap<TypeId, FnId> = HashMap::default();
    let mut waiting = Vec::new();
    for id in encoders {
        let ty = program.params(id)[1];
        known.insert(ty, id);
        waiting.push(ty);
    }
    let out = program.params(note)[0];
    let number = program.params(note)[1];
    while let Some(ty) = waiting.pop() {
        let id = known[&ty];
        let (list, value) = (Atom(Local::at(0)), Atom(Local::at(1)));
        let mut scope = Scope::at(2);
        if matches!(type_shape(program, ty), TypeShape::Natural { .. }) {
            assert!(ty == number, "one type of numbers");
            let args = program.terms.store_atoms([list, value].into_iter());
            let done = copy::push(program, &mut scope, Expr::Call(note, args));
            let body = copy::close(program, scope, done);
            program.replace_body(id, body);
            continue;
        }
        let count = u32::try_from(program.ctors(ty).len()).expect("few");
        let mut arms = Vec::new();
        for tag in 0..count {
            let ctor = program.ctor_at(ty, tag);
            let fields = program.fields(ctor).to_vec();
            let mut inner = Scope::at(2 + fields.len());
            let mut list = list;
            if count > 1 {
                let tag = program
                    .intern_number(number, u64::from(tag))
                    .expect("a number");
                let tag = copy::push(program, &mut inner, Expr::Static(tag));
                let args = program.terms.store_atoms([list, tag].into_iter());
                list = copy::push(program, &mut inner, Expr::Call(note, args));
            }
            for (at, &field) in fields.iter().enumerate() {
                let callee = *known.entry(field).or_insert_with(|| {
                    waiting.push(field);
                    let name = format!("encode {}", program.name(program.type_(field).name));
                    program.declare(&name, &[out, field], out)
                });
                let args = program
                    .terms
                    .store_atoms([list, Atom(Local::at(2 + at))].into_iter());
                list = copy::push(program, &mut inner, Expr::Call(callee, args));
            }
            arms.push(Arm {
                ctor,
                body: copy::close(program, inner, list),
            });
        }
        let arms = program.terms.store_arms(&arms);
        let tail = program.terms.push(Expr::Match(value, arms));
        let body = program.terms.store_body(&[], tail);
        program.replace_body(id, body);
    }
}
