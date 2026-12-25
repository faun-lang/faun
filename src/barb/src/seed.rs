//! Builds a list directly after another one, instead of building it separately
//! and joining the two.
//!
//! A definition builds onto a parameter, called its seed, if it only appends to
//! that list and returns it. Then `f(.., seed) = seed ++ f(.., [])` for every
//! seed. If a call passes an empty seed and its result is only joined after
//! another list, or pushed after one element, the call can take that list or
//! element as its seed:
//!
//! ```text
//! built = f(.., [])              built = f(.., out)
//! prepend(out, built)       =>   built
//!
//! built = f(.., [])              built = f(.., [x])
//! [x, *built]               =>   built
//! ```
//!
//! This saves copying the list that `f` built. The call stays where it was, so
//! the other list or element must be evaluated before it.
//!
//! A parameter is a seed if every read of it appends to it, joins it before
//! another list, passes it to another seed, or returns it.

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::{Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, SequenceOperation};

/// Rewrites calls that build a list from an empty seed to start from the list
/// or element that the result is put after.
pub(crate) fn seed(program: &mut Program) {
    let recognised = program.recognised().clone();
    let builders = Builders::of(program, &recognised);
    if !builders.any() {
        return;
    }
    let mut bodies = Vec::new();
    for id in program.function_ids() {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let calls_builder = super::walk::within(program, body).any(|expr| {
            matches!(program.expr(expr), Expr::Call(callee, _) if builders.seed(callee).is_some())
        });
        if !calls_builder {
            continue;
        }
        let arity = program.params(id).len();
        let mut seeding = Seeding {
            program,
            recognised: &recognised,
            builders: &builders,
            written: vec![None; arity],
            changed: false,
        };
        let mut locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
        let rewritten = seeding.body(body, &mut locals, arity);
        if seeding.changed {
            bodies.push(FunctionBody::new(id, rewritten));
        }
    }
    program.replace_bodies(bodies);
}

/// The seed parameter of each definition, if it has one.
struct Builders {
    seeds: Vec<Option<usize>>,
}

impl Builders {
    fn of(program: &Program, recognised: &Recognised) -> Self {
        let mut candidates: Vec<Vec<usize>> = program
            .function_ids()
            .map(|id| candidates(program, recognised, id))
            .collect();
        // Assume that every candidate is a seed, drop those that fail the
        // check, and repeat until all the rest pass.
        loop {
            let builders = Self {
                seeds: candidates.iter().map(|of| of.first().copied()).collect(),
            };
            let mut dropped = false;
            for id in program.function_ids() {
                let Some(seed) = builders.seed(id) else {
                    continue;
                };
                let check = Check {
                    program,
                    recognised,
                    builders: &builders,
                };
                if !check.builds_onto(id, seed) {
                    candidates[id.index()].remove(0);
                    dropped = true;
                }
            }
            if !dropped {
                return builders;
            }
        }
    }

    fn seed(&self, id: FnId) -> Option<usize> {
        self.seeds[id.index()]
    }

    fn any(&self) -> bool {
        self.seeds.iter().any(Option::is_some)
    }
}

/// Returns the parameters of `id` with the type of its result, if that type is
/// a sequence.
fn candidates(program: &Program, recognised: &Recognised, id: FnId) -> Vec<usize> {
    let function = program.function(id);
    if function.body().is_none()
        || recognised.is_recognised(id)
        || super::sequence::sequence(program, function.result).is_none()
    {
        return Vec::new();
    }
    let params = program.params(id);
    (0..params.len())
        .filter(|&at| params[at] == function.result)
        .collect()
}

#[derive(PartialEq, Eq)]
enum Reading {
    Unread,
    /// Returns one of the lists, possibly with more elements after it.
    Extended,
    Otherwise,
}

struct Check<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    builders: &'a Builders,
}

impl Check<'_> {
    fn builds_onto(&self, id: FnId, seed: usize) -> bool {
        let body = self.program.function(id).body().expect("a candidate");
        let arity = self.program.params(id).len();
        self.returns_built(body, arity, &mut vec![seed])
    }

    /// Returns whether `body` returns one of the lists in `built`, extended at
    /// its end, and uses them in no other way. The first binding of `body` is
    /// at level `base`.
    fn returns_built(&self, body: Body, base: usize, built: &mut Vec<usize>) -> bool {
        let outer = built.len();
        let bindings = self.program.bindings(body.bindings);
        let mut holds = true;
        for (at, &binding) in bindings.iter().enumerate() {
            match self.reading(binding, built) {
                Reading::Unread => {}
                Reading::Extended => built.push(base + at),
                Reading::Otherwise => {
                    holds = false;
                    break;
                }
            }
        }
        holds = holds
            && match self.program.expr(body.tail) {
                Expr::Match(on, arms) if !built.contains(&on.0.index()) => {
                    let level = base + bindings.len();
                    self.program.arms(arms).iter().all(|arm| {
                        let fields = self.program.fields(arm.ctor).len();
                        self.returns_built(arm.body, level + fields, built)
                    })
                }
                _ => self.reading(body.tail, built) == Reading::Extended,
            };
        built.truncate(outer);
        holds
    }

    fn reading(&self, expr: ExprId, built: &[usize]) -> Reading {
        let is_built = |atom: &Atom| built.contains(&atom.0.index());
        match self.program.expr(expr) {
            Expr::Atom(atom) if is_built(&atom) => Reading::Extended,
            Expr::Call(callee, args) => {
                let args = self.program.atoms(args);
                let read = args.iter().filter(|atom| is_built(atom)).count();
                let onto = extended(self.recognised, self.builders, callee);
                match (read, onto) {
                    (0, _) => Reading::Unread,
                    (1, Some(onto)) if is_built(&args[onto]) => Reading::Extended,
                    _ => Reading::Otherwise,
                }
            }
            Expr::Atom(_) | Expr::Static(_) | Expr::Con(..) | Expr::Match(..) => {
                let read = super::walk::nested(self.program, [expr])
                    .flat_map(|inner| super::walk::operands(self.program, inner))
                    .any(|atom| is_built(&atom));
                if read {
                    Reading::Otherwise
                } else {
                    Reading::Unread
                }
            }
        }
    }
}

/// Returns the parameter that the result of `callee` starts with.
fn extended(recognised: &Recognised, builders: &Builders, callee: FnId) -> Option<usize> {
    match recognised.sequences[callee.index()] {
        Some(SequenceOperation::Append | SequenceOperation::Prepend) => Some(0),
        _ => builders.seed(callee),
    }
}

/// The seed that replaces an empty one.
#[derive(Clone, Copy)]
enum Before {
    List(Atom),
    Element(Atom),
}

/// The changes to one body: the calls that get a new seed, the bindings that
/// become aliases, and the joins to move into a match.
struct Plan {
    seeded: Vec<Option<Before>>,
    aliased: Vec<Option<Atom>>,
    joins: Vec<Option<(FnId, Atom)>>,
}

struct Seeding<'a> {
    program: &'a mut Program,
    recognised: &'a Recognised,
    builders: &'a Builders,
    /// The expression that bound each local in scope. Parameters and match
    /// fields have none.
    written: Vec<Option<ExprId>>,
    changed: bool,
}

impl Seeding<'_> {
    fn body(&mut self, body: Body, locals: &mut Vec<Atom>, level: usize) -> Body {
        let base = self.written.len();
        let bindings = self.program.bindings(body.bindings).to_vec();
        let plan = self.plan(&bindings, body.tail, base);
        let mut scope = Scope::at(level);
        for (at, &binding) in bindings.iter().chain([&body.tail]).enumerate() {
            let value = if let Some(alias) = plan.aliased[at] {
                self.changed = true;
                locals[alias.0.index()]
            } else if let Some(before) = plan.seeded[at] {
                self.seeded_call(binding, before, locals, &mut scope)
            } else {
                self.expr(binding, locals, &mut scope, plan.joins[at])
            };
            locals.push(value);
            self.written.push(Some(binding));
        }
        self.written.truncate(base);
        let result = locals.pop().expect("the tail");
        copy::close(self.program, scope, result)
    }

    fn expr(
        &mut self,
        expr: ExprId,
        locals: &mut Vec<Atom>,
        scope: &mut Scope,
        join: Option<(FnId, Atom)>,
    ) -> Atom {
        let Expr::Match(on, arms) = self.program.expr(expr) else {
            return copy::expr(self.program, expr, locals, scope, None);
        };
        let mut rebuilt = Vec::new();
        for arm in self.program.arms(arms).to_vec() {
            let fields = self.program.fields(arm.ctor).len();
            let outer = self.written.len();
            self.written.resize(outer + fields, None);
            let body = match join {
                Some((callee, prefix)) => self.join_arm(arm.body, callee, prefix),
                None => arm.body,
            };
            let body = copy::within_arm(locals, scope.level, fields, |locals| {
                self.body(body, locals, scope.level + fields)
            });
            self.written.truncate(outer);
            rebuilt.push(Arm {
                ctor: arm.ctor,
                body,
            });
        }
        let arms = self.program.terms.store_arms(&rebuilt);
        copy::push(self.program, scope, Expr::Match(locals[on.0.index()], arms))
    }

    // Moves a join after a match into one of its arms. The arm is then planned
    // like any other body, so a builder call in it can get a seed. An arm
    // without one keeps the join.
    fn join_arm(&mut self, body: Body, join: FnId, prefix: Atom) -> Body {
        let mut bindings = self.program.bindings(body.bindings).to_vec();
        let result = Atom(Local::at(self.written.len() + bindings.len()));
        bindings.push(body.tail);
        let args = self.program.terms.store_atoms([prefix, result].into_iter());
        let tail = self.program.terms.push(Expr::Call(join, args));
        self.program.terms.store_body(&bindings, tail)
    }

    fn branch_join(
        &self,
        expr: ExprId,
        reader: ExprId,
        before: Before,
        base: usize,
    ) -> Option<(FnId, Atom)> {
        let (Expr::Match(_, arms), Expr::Call(join, _), Before::List(prefix)) =
            (self.program.expr(expr), self.program.expr(reader), before)
        else {
            return None;
        };
        let builds = self.program.arms(arms).iter().any(|arm| {
            let level = base + self.program.fields(arm.ctor).len();
            let bindings = self.program.bindings(arm.body.bindings);
            self.builds_from_nothing(bindings, level, arm.body.tail)
        });
        builds.then_some((join, prefix))
    }

    /// Writes `call` with `before` as its seed.
    fn seeded_call(
        &mut self,
        call: ExprId,
        before: Before,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        let Expr::Call(callee, args) = self.program.expr(call) else {
            unreachable!("a seeded binding is a call");
        };
        let seed = self.builders.seed(callee).expect("a builder");
        let mut args: Vec<Atom> = self
            .program
            .atoms(args)
            .iter()
            .map(|atom| locals[atom.0.index()])
            .collect();
        args[seed] = match before {
            Before::List(list) => locals[list.0.index()],
            Before::Element(element) => {
                let list = self.program.params(callee)[seed];
                let shape = super::sequence::sequence(self.program, list).expect("a sequence");
                let element = locals[element.0.index()];
                let fields = if shape.recursive == 0 {
                    [args[seed], element]
                } else {
                    [element, args[seed]]
                };
                let fields = self.program.terms.store_atoms(fields.into_iter());
                copy::push(self.program, scope, Expr::Con(shape.push, fields))
            }
        };
        let args = self.program.terms.store_atoms(args.into_iter());
        copy::push(self.program, scope, Expr::Call(callee, args))
    }

    /// Finds the builder calls that can get a seed, and the joins and pushes
    /// that then only return the result of such a call. The first of `bindings`
    /// is at level `base`.
    fn plan(&self, bindings: &[ExprId], tail: ExprId, base: usize) -> Plan {
        let count = bindings.len() + 1;
        let mut plan = Plan {
            seeded: vec![None; count],
            aliased: vec![None; count],
            joins: vec![None; count],
        };
        for (at, &reader) in bindings.iter().chain([&tail]).enumerate() {
            let Some((before, built)) = self.put_after(reader) else {
                continue;
            };
            let Some(call) = built.0.index().checked_sub(base) else {
                continue;
            };
            let (Before::List(earlier) | Before::Element(earlier)) = before;
            let read_once = || self.read_once(bindings, tail, call, built);
            if earlier.0.index() >= built.0.index() {
                continue;
            }
            if call + 1 == at
                && let Some(join) = self.branch_join(bindings[call], reader, before, base + call)
                && read_once()
            {
                plan.joins[call] = Some(join);
                plan.aliased[at] = Some(built);
                continue;
            }
            if call < at
                && plan.seeded[call].is_none()
                && self.builds_from_nothing(bindings, base, bindings[call])
                && read_once()
            {
                plan.seeded[call] = Some(before);
                plan.aliased[at] = Some(built);
            }
        }
        plan
    }

    /// This reads the rest of the body, so callers test it last.
    fn read_once(&self, bindings: &[ExprId], tail: ExprId, call: usize, built: Atom) -> bool {
        let rest = bindings[call + 1..].iter().copied().chain([tail]);
        super::walk::reads(
            self.program,
            super::walk::nested(self.program, rest),
            built.0.index(),
        ) == 1
    }

    /// If `expr` is a join or a push, returns its first part and the list after
    /// it.
    fn put_after(&self, expr: ExprId) -> Option<(Before, Atom)> {
        match self.program.expr(expr) {
            Expr::Call(callee, args)
                if self.recognised.sequences[callee.index()]
                    == Some(SequenceOperation::Prepend) =>
            {
                let &[first, second] = self.program.atoms(args) else {
                    return None;
                };
                Some((Before::List(first), second))
            }
            Expr::Con(ctor, fields) => {
                let owner = self.program.ctor(ctor).owner;
                let shape = super::sequence::sequence(self.program, owner)?;
                let &[a, b] = self.program.atoms(fields) else {
                    return None;
                };
                let (element, rest) = if shape.recursive == 0 { (b, a) } else { (a, b) };
                (ctor == shape.push).then_some((Before::Element(element), rest))
            }
            _ => None,
        }
    }

    /// Returns whether `call` calls a builder with an empty seed. The first of
    /// `bindings` is at level `base`.
    fn builds_from_nothing(&self, bindings: &[ExprId], base: usize, call: ExprId) -> bool {
        let Expr::Call(callee, args) = self.program.expr(call) else {
            return false;
        };
        let Some(seed) = self.builders.seed(callee) else {
            return false;
        };
        let definition = |atom: Atom| {
            let level = atom.0.index();
            level
                .checked_sub(base)
                .map_or_else(
                    || self.written.get(level).copied().flatten(),
                    |at| Some(bindings[at]),
                )
                .map(|id| self.program.expr(id))
        };
        let args = self.program.atoms(args);
        self.is_empty_list(self.program.params(callee)[seed], definition(args[seed]))
    }

    fn is_empty_list(&self, list: super::TypeId, value: Option<Expr>) -> bool {
        let Some(shape) = super::sequence::sequence(self.program, list) else {
            return false;
        };
        match value {
            Some(Expr::Con(ctor, _)) => ctor == shape.empty,
            Some(Expr::Static(id)) => self.program.constant(id).constructor() == shape.empty,
            _ => false,
        }
    }
}
