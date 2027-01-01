//! What is left to do as values, and the functions that take one.
//!
//! What may follow a value of one class is a type, with a constructor for each place that
//! waits for such a value. `give` does the rest of whichever it is passed.

use rustc_hash::FxHashMap as HashMap;

use super::sites::{At, Site, Sites};
use super::{Lent, Routines, constructors, has_no_values, only, stored};
use crate::constructor;
use crate::walk;
use crate::{Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Program, Range, TypeId};
use crate::{Scope, copy};

/// What may follow a value of one class.
struct After {
    value: TypeId,
    id: TypeId,
    /// Each place that waits for one, and its constructor.
    sites: Vec<(At, CtorId)>,
    /// What gives a value to one.
    give: FnId,
    /// What follows a call that does not return, or the end of a runner.
    end: Option<CtorId>,
}

struct States<'a> {
    routines: &'a Routines,
    sites: Sites,
    after: HashMap<usize, After>,
    copies: HashMap<FnId, FnId>,
    /// The type that a target declares for what follows an answer, by its class.
    rests: HashMap<usize, TypeId>,
    /// What stands where a task never comes, if a pause has a value for no task.
    never: Option<FnId>,
}

/// The value given to what follows it, in the function that gives it.
fn given() -> Atom {
    Atom::at(1)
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
    const fn at(self, node: usize) -> Self {
        Self { node, ..self }
    }
}

/// Writes the types and the copies, and what starts and resumes a task.
pub(super) fn write(program: &mut Program, routines: &Routines, sites: Sites) {
    let answer = routines.pause.map(|pause| program.function(pause).result);
    let rests = routines.requests.iter().map(|(id, request)| {
        let class = sites.classes.of(id.index());
        (class, Routines::rest_of(program, request))
    });
    let rests = rests.collect();
    let functions = sites.functions.clone();
    let mut states = States {
        routines,
        sites,
        after: HashMap::default(),
        copies: HashMap::default(),
        rests,
        never: answer.map(|answer| declare_never(program, answer, routines.step)),
    };
    states.declare_types(program);
    states.define_types(program);
    for &id in &functions {
        states.declare_copy(program, id);
    }
    for &id in &functions {
        states.define_copy(program, id);
    }
    for after in states.after.values() {
        states.define_give(program, after);
    }
    // Resuming a task gives it the answer. One that nothing asks for never comes.
    for &resume in &routines.resumes {
        let rest = program.params(resume)[0];
        let give = states.after.values().find(|after| after.id == rest);
        let give = give.map_or(resume, |after| after.give);
        let args = stored(program, &[Atom::at(0), Atom::at(1)]);
        let body = only(program, Expr::Call(give, args));
        program.replace_body(resume, body);
    }
}

impl States<'_> {
    /// What follows the value a node is given.
    fn next(&self, node: usize) -> &After {
        &self.after[&self.sites.classes.of(node)]
    }

    /// The waiting places in the order of the program.
    fn in_order(&self) -> Vec<At> {
        let mut order: Vec<At> = self.sites.all.keys().copied().collect();
        order.sort_unstable();
        order
    }

    /// One type for what follows an answer, which is a task, one for each function's result
    /// and one for each bound value.
    fn declare_types(&mut self, program: &mut Program) {
        for (id, _) in &self.routines.requests {
            self.declare_type(program, id.index(), program.function(*id).result);
        }
        for id in self.sites.functions.clone() {
            self.declare_type(program, id.index(), program.function(id).result);
        }
        for at in self.in_order() {
            let site = &self.sites.all[&at];
            let bound = *site.locals.types.last().expect("the bound local");
            self.declare_type(program, site.node, bound);
        }
    }

    fn declare_type(&mut self, program: &mut Program, node: usize, value: TypeId) {
        let class = self.sites.classes.of(node);
        if self.after.contains_key(&class) {
            return;
        }
        let name = format!("After{class}({})", program.name(program.type_(value).name));
        let id = match self.rests.get(&class) {
            Some(&rest) => rest,
            None => program.declare_type(&name),
        };
        let give = program.declare(&format!("give {name}"), &[id, value], self.routines.step);
        let after = After {
            value,
            id,
            sites: Vec::new(),
            give,
            end: None,
        };
        self.after.insert(class, after);
    }

    fn define_types(&mut self, program: &mut Program) {
        let mut waiting: HashMap<usize, Vec<At>> = HashMap::default();
        for at in self.in_order() {
            let class = self.sites.classes.of(self.sites.all[&at].node);
            waiting.entry(class).or_default().push(at);
        }
        let mut classes: Vec<usize> = self.after.keys().copied().collect();
        classes.sort_unstable();
        for class in classes {
            let places = waiting.remove(&class).unwrap_or_default();
            let after = &self.after[&class];
            let ends = after.value == self.routines.step
                || has_no_values(program, after.value)
                || places.is_empty();
            let mut declared: Vec<(String, Vec<TypeId>)> = Vec::new();
            if ends {
                declared.push(("End".to_owned(), Vec::new()));
            }
            for (at, place) in places.iter().enumerate() {
                let name = program.name(program.function(place.0).name);
                declared.push((format!("{name}.{at}"), self.kept(&self.sites.all[place])));
            }
            let declared: Vec<_> = declared
                .iter()
                .map(|(name, fields)| constructor(name.as_str(), fields.as_slice()))
                .collect();
            let id = after.id;
            if self.rests.contains_key(&class) {
                program.redefine_type(id, &declared);
            } else {
                program.define_type(id, &declared);
            }
            let mut ctors = constructors(program, id);
            let after = self.after.get_mut(&class).expect("declared");
            after.end = if ends { ctors.next() } else { None };
            after.sites = places.into_iter().zip(ctors).collect();
        }
    }

    /// What a place keeps: the locals it reads later, and what its caller does next.
    fn kept(&self, site: &Site) -> Vec<TypeId> {
        let live = site.live.iter().map(|&at| site.locals.types[at]);
        live.chain([self.next(site.outer).id]).collect()
    }

    /// A copy takes what to do next after the rest. One that starts a task needs none.
    fn declare_copy(&mut self, program: &mut Program, id: FnId) {
        if self.routines.starts.contains(&id) {
            return;
        }
        let mut params = program.params(id).to_vec();
        params.push(self.next(id.index()).id);
        let name = format!("{}.task", program.name(program.function(id).name));
        let copy = program.declare(&name, &params, self.routines.step);
        self.copies.insert(id, copy);
    }

    fn define_copy(&self, program: &mut Program, id: FnId) {
        let body = program.function(id).body().expect("a waiting body");
        let arity = program.params(id).len();
        let locals: Vec<Atom> = (0..arity).map(Atom::at).collect();
        let copy = self.copies.get(&id).copied();
        let mut scope = Scope::at(arity + usize::from(copy.is_some()));
        let next = if copy.is_some() {
            Atom::at(arity)
        } else {
            let end = self.next(id.index()).end.expect("a runner's end");
            scope.push(program, Expr::Con(end, Range::EMPTY))
        };
        let source = Source {
            function: id,
            node: id.index(),
            absent: None,
        };
        let result = self.body(program, source, body, locals, &mut scope, next);
        let body = scope.close(program, result);
        program.replace_body(copy.unwrap_or(id), body);
    }

    /// `give(After(T), T)`: a match on what follows, each arm the rest of a
    /// function from where it waited.
    fn define_give(&self, program: &mut Program, after: &After) {
        let mut arms = Vec::new();
        if let Some(ctor) = after.end {
            let ends = after.value == self.routines.step;
            // Nothing returns to any other end, so that arm calls the function again.
            let result = if ends {
                Expr::Atom(given())
            } else {
                let args = stored(program, &[Atom::at(0), given()]);
                Expr::Call(after.give, args)
            };
            let body = only(program, result);
            arms.push(Arm { ctor, body });
        }
        for &(at, ctor) in &after.sites {
            let body = self.rest(program, &self.sites.all[&at]);
            arms.push(Arm { ctor, body });
        }
        let arms = program.terms.store_arms(&arms);
        let body = only(program, Expr::Match(Atom::at(0), arms));
        program.replace_body(after.give, body);
    }

    /// The rest of a function from where it waited, whose first fields are what was kept.
    fn rest(&self, program: &mut Program, site: &Site) -> Body {
        let next = 2 + site.live.len();
        let mut scope = Scope::at(next + 1);
        let mut locals = vec![Atom::at(0); site.locals.types.len()];
        for (at, &level) in site.live.iter().enumerate() {
            locals[level] = Atom::at(2 + at);
        }
        let read: Vec<usize> = walk::within(program, site.rest)
            .flat_map(|id| walk::operands(program, id).collect::<Vec<_>>())
            .map(|atom| atom.0.index())
            .collect();
        for (level, literal) in site.locals.literals.iter().enumerate() {
            if let Some(value) = literal
                && read.contains(&level)
            {
                locals[level] = scope.push(program, Expr::Static(*value));
            }
        }
        *locals.last_mut().expect("the bound local") = given();
        let source = Source {
            function: site.function,
            node: site.outer,
            absent: site.alone,
        };
        let result = self.body(
            program,
            source,
            site.rest,
            locals,
            &mut scope,
            Atom::at(next),
        );
        scope.close(program, result)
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
            if self.routines.may_pause(program, expr) {
                let at = (source.function, slot);
                let site = &self.sites.all[&at];
                let mut kept: Vec<Atom> = site.live.iter().map(|&at| locals[at]).collect();
                kept.push(next);
                let kept = stored(program, &kept);
                let place = Expr::Con(self.constructor(at, site), kept);
                let next = scope.push(program, place);
                return self.tail(program, source.at(site.node), expr, &locals, scope, next);
            }
            let value = copy::expr(program, expr, &locals, scope, None);
            locals.push(value);
        }
        self.tail(program, source, body.tail, &locals, scope, next)
    }

    fn constructor(&self, at: At, site: &Site) -> CtorId {
        let places = &self.next(site.node).sites;
        let place = places.iter().find(|place| place.0 == at);
        place.expect("a place with a constructor").1
    }

    /// Writes an expression whose value is given to `next`.
    fn tail(
        &self,
        program: &mut Program,
        source: Source,
        expr: ExprId,
        locals: &[Atom],
        scope: &mut Scope,
        next: Atom,
    ) -> Atom {
        if !self.routines.may_pause(program, expr) {
            let value = copy::expr(program, expr, locals, scope, None);
            if let Expr::Call(callee, _) = program.expr(expr)
                && never_returns(program, callee)
            {
                return value;
            }
            let args = stored(program, &[next, value]);
            let give = self.next(source.node).give;
            return scope.push(program, Expr::Call(give, args));
        }
        match program.expr(expr) {
            Expr::Call(callee, args) => {
                let args = program.atoms(args).iter();
                let args = args.map(|atom| locals[atom.0.index()]).collect();
                self.call(program, callee, args, scope, next)
            }
            Expr::Match(on, arms) => {
                let on = locals[on.0.index()];
                let mut rebuilt = program.arms(arms).to_vec();
                for arm in &mut rebuilt {
                    let level = scope.level();
                    let ctor = arm.ctor;
                    arm.body = if on == given() && source.absent == Some(ctor) {
                        let answer = stored(program, &[on]);
                        only(
                            program,
                            Expr::Call(self.never.expect("a value for no task"), answer),
                        )
                    } else {
                        self.arm(program, source, *arm, locals.to_vec(), level, next)
                    };
                }
                scope.match_(program, on, &rebuilt)
            }
            _ => unreachable!("only a call or a match waits"),
        }
    }

    fn arm(
        &self,
        program: &mut Program,
        source: Source,
        arm: Arm,
        mut locals: Vec<Atom>,
        level: usize,
        next: Atom,
    ) -> Body {
        let fields = program.fields(arm.ctor).len();
        locals.extend((0..fields).map(|at| Atom::at(level + at)));
        let mut scope = Scope::at(level + fields);
        let result = self.body(program, source, arm.body, locals, &mut scope, next);
        scope.close(program, result)
    }

    /// A pause returns with what is next. Any other call that waits is of the copy.
    fn call(
        &self,
        program: &mut Program,
        callee: FnId,
        mut args: Vec<Atom>,
        scope: &mut Scope,
        next: Atom,
    ) -> Atom {
        if let Some(request) = self.routines.request(callee) {
            let fields = request.fields.iter().zip(args);
            let mut paused: Vec<Atom> = fields
                .map(|(lent, arg)| match *lent {
                    Lent::Whole => arg,
                    Lent::Field(ctor) => {
                        let field = Atom::at(scope.level());
                        let body = only(program, Expr::Atom(field));
                        scope.match_(program, arg, &[Arm { ctor, body }])
                    }
                })
                .collect();
            paused.push(next);
            let paused = stored(program, &paused);
            return scope.push(program, Expr::Con(request.ctor, paused));
        }
        args.push(if never_returns(program, callee) {
            let end = self.next(callee.index()).end;
            let end = Expr::Con(end.expect("a call that never returns"), Range::EMPTY);
            scope.push(program, end)
        } else {
            next
        });
        let args = stored(program, &args);
        scope.push(program, Expr::Call(self.copies[&callee], args))
    }
}

/// `never(answer)`, which nothing calls as the program runs and which calls itself.
fn declare_never(program: &mut Program, answer: TypeId, step: TypeId) -> FnId {
    let id = program.declare("never", &[answer], step);
    let args = stored(program, &[Atom::at(0)]);
    let body = only(program, Expr::Call(id, args));
    program.replace_body(id, body);
    id
}

fn never_returns(program: &Program, callee: FnId) -> bool {
    has_no_values(program, program.function(callee).result)
}
