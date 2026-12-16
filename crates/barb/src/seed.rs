//! A list built from nothing and then put after another, built at that
//! other's end.
//!
//! A definition builds onto a parameter where it only appends to that list
//! and returns it, so that `f(.., seed) = seed ++ f(.., [])` whatever the
//! seed. A call passing it an empty list, whose result is read only by a
//! join after another list or a push after one element, is passed that list
//! or that element in place of the empty one:
//!
//! ```text
//! built = f(.., [])              built = f(.., out)
//! prepend(out, built)       =>   built
//!
//! built = f(.., [])              built = f(.., [x])
//! [x, *built]               =>   built
//! ```
//!
//! No list is built only to be copied. The call stays where it was, so the
//! list or element passed must be evaluated before it. Nothing is
//! recognized by name: a parameter is one built onto where every read of it
//! is an append, a join it comes first in, a pass to another such parameter
//! or the result.

mod joins;
use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::{Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, SequenceOperation};
use rustc_hash::FxHashMap as Map;

/// Pass each list or element a newly built list is put after to the call
/// building it.
pub(crate) fn seed(program: &mut Program) {
    let recognised = program.recognised().clone();
    let builders = Builders::of(program, &recognised, ResultKind::List);
    apply(program, &recognised, &builders, &Map::default());
}

/// Seed wrapped builders before fusion hides a join's first step.
pub(crate) fn prefixes(program: &mut Program) {
    let recognised = program.recognised().clone();
    let joins: Map<_, _> = program
        .function_ids()
        .filter_map(|id| joins::Join::of(program, &recognised, id).map(|j| (id, j)))
        .collect();
    let mut builders = Builders::of(program, &recognised, ResultKind::Wrapped);
    // Only direct callers can use a join's seeded variant. It cannot
    // justify a builder proof about an unchanged call in another body.
    for (&id, join) in &joins {
        builders.seeds[id.index()] = Some(join.acc);
    }
    apply(program, &recognised, &builders, &joins);
}

fn apply(
    program: &mut Program,
    recognised: &Recognised,
    builders: &Builders,
    joins: &Map<FnId, joins::Join>,
) {
    let mut variants = Map::default();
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
            recognised,
            builders,
            joins,
            variants: &mut variants,
            written: vec![None; arity],
            changed: false,
        };
        let locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
        let rewritten = seeding.body(body, locals, arity);
        if seeding.changed {
            bodies.push(FunctionBody::new(id, rewritten));
        }
    }
    program.replace_bodies(bodies);
}

/// Which parameter each definition builds onto, if any.
struct Builders {
    seeds: Vec<Option<usize>>,
}

#[derive(Clone, Copy)]
enum ResultKind {
    List,
    Wrapped,
}

impl Builders {
    fn of(program: &Program, recognised: &Recognised, kind: ResultKind) -> Self {
        let mut candidates: Vec<Vec<usize>> = program
            .function_ids()
            .map(|id| candidates(program, recognised, id, kind))
            .collect();
        // A definition is checked assuming every candidate left builds onto
        // its parameter, and one that does not is dropped, until all hold.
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

/// The parameters of `id` holding a sequence of the type it returns.
fn candidates(
    program: &Program,
    recognised: &Recognised,
    id: FnId,
    kind: ResultKind,
) -> Vec<usize> {
    let function = program.function(id);
    let list = match kind {
        ResultKind::List => function.result,
        ResultKind::Wrapped => {
            let Some(wrapper) = super::single_field(program, function.result) else {
                return Vec::new();
            };
            wrapper.field
        }
    };
    if function.body().is_none()
        || recognised.is_recognised(id)
        || super::sequence::sequence(program, list).is_none()
    {
        return Vec::new();
    }
    let params = program.params(id);
    (0..params.len())
        .filter(|&at| params[at] == function.result)
        .collect()
}

/// How an expression reads the lists built onto a seed.
#[derive(PartialEq, Eq)]
enum Reading {
    Unread,
    /// Its value is one of them with more after it.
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

    /// Whether `body`, whose first binding takes `base`, returns one of
    /// `built` with more after it and reads them no other way.
    fn returns_built(&self, body: Body, base: usize, built: &mut Vec<usize>) -> bool {
        let outer = built.len();
        let bindings = self.program.bindings(body.bindings);
        let mut holds = true;
        for (at, &binding) in bindings.iter().enumerate() {
            match self.reading(binding, built, base + at) {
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
                _ => self.reading(body.tail, built, base + bindings.len()) == Reading::Extended,
            };
        built.truncate(outer);
        holds
    }

    fn reading(&self, expr: ExprId, built: &[usize], level: usize) -> Reading {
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
            Expr::Match(on, _) if is_built(&on) => {
                match joins::extension(self.program, self.recognised, expr, level) {
                    Some([_, right]) if !built.contains(&right) => Reading::Extended,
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

/// The parameter of `callee` its result is, with more after it.
fn extended(recognised: &Recognised, builders: &Builders, callee: FnId) -> Option<usize> {
    match recognised.sequences[callee.index()] {
        Some(SequenceOperation::Append | SequenceOperation::Prepend) => Some(0),
        _ => builders.seed(callee),
    }
}

/// What a call building a list is passed in place of an empty one.
#[derive(Clone, Copy)]
enum Before {
    Wrapped(Atom, super::CtorId),
    List(Atom),
    Element(Atom),
}

/// One body's calls to seed and the joins and pushes they make aliases.
struct Plan {
    seeded: Vec<Option<Before>>,
    aliased: Vec<Option<Atom>>,
    joins: Vec<Option<(FnId, Atom)>>,
}

struct Seeding<'a> {
    joins: &'a Map<FnId, joins::Join>,
    variants: &'a mut Map<FnId, FnId>,
    program: &'a mut Program,
    recognised: &'a Recognised,
    builders: &'a Builders,
    /// What wrote each local in scope, where a binding did.
    written: Vec<Option<ExprId>>,
    changed: bool,
}

impl Seeding<'_> {
    fn body(&mut self, body: Body, mut locals: Vec<Atom>, level: usize) -> Body {
        let base = self.written.len();
        let bindings = self.program.bindings(body.bindings).to_vec();
        let plan = self.plan(&bindings, body.tail, base);
        let mut scope = Scope::at(level);
        for (at, &binding) in bindings.iter().chain([&body.tail]).enumerate() {
            let value = if let Some(alias) = plan.aliased[at] {
                self.changed = true;
                locals[alias.0.index()]
            } else if let Some(before) = plan.seeded[at] {
                self.seeded_call(&bindings[at..], before, &locals, &mut scope)
            } else {
                self.expr(binding, &locals, &mut scope, plan.joins[at])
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
        locals: &[Atom],
        scope: &mut Scope,
        join: Option<(FnId, Atom)>,
    ) -> Atom {
        let Expr::Match(on, arms) = self.program.expr(expr) else {
            return copy::expr(self.program, expr, locals, scope, None);
        };
        let mut rebuilt = Vec::new();
        for arm in self.program.arms(arms).to_vec() {
            let fields = self.program.fields(arm.ctor).len();
            let mut inner = locals.to_vec();
            inner.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
            let outer = self.written.len();
            self.written.resize(outer + fields, None);
            let body = match join {
                Some((callee, prefix)) => self.join_arm(arm.body, callee, prefix),
                None => arm.body,
            };
            let body = self.body(body, inner, scope.level + fields);
            self.written.truncate(outer);
            rebuilt.push(Arm {
                ctor: arm.ctor,
                body,
            });
        }
        let arms = self.program.terms.store_arms(&rebuilt);
        copy::push(self.program, scope, Expr::Match(locals[on.0.index()], arms))
    }

    // Move an adjacent join into the chosen arm. Planning the resulting
    // body normally seeds builders and leaves other arms with the join.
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
            self.builds_from_nothing(bindings, level, arm.body.tail, before)
        });
        builds.then_some((join, prefix))
    }

    fn wrap(
        &mut self,
        prefix: Atom,
        ctor: super::CtorId,
        locals: &[Atom],
        remaining: &[ExprId],
        scope: &mut Scope,
    ) -> Atom {
        let index = prefix.0.index();
        let value = locals.get(index).copied().unwrap_or_else(|| {
            let literal = self.program.expr(remaining[index - locals.len()]);
            copy::push(self.program, scope, literal)
        });
        let fields = self.program.terms.store_atoms(std::iter::once(value));
        copy::push(self.program, scope, Expr::Con(ctor, fields))
    }

    /// The first call in `remaining` with `before` where its empty seed was.
    fn seeded_call(
        &mut self,
        remaining: &[ExprId],
        before: Before,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        let Expr::Call(callee, args) = self.program.expr(remaining[0]) else {
            unreachable!("a seeded binding is a call");
        };
        let seed = self.builders.seed(callee).expect("a builder");
        let mut args: Vec<Atom> = self
            .program
            .atoms(args)
            .iter()
            .map(|atom| locals[atom.0.index()])
            .collect();
        let mut target = callee;
        args[seed] = match before {
            Before::Wrapped(prefix, ctor) => {
                if let Some(join) = self.joins.get(&callee) {
                    target = *self
                        .variants
                        .entry(callee)
                        .or_insert_with(|| join.variant(self.program, callee));
                }
                self.wrap(prefix, ctor, locals, remaining, scope)
            }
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
        copy::push(self.program, scope, Expr::Call(target, args))
    }

    /// Which of `bindings` and `tail`, the first at level `base`, are
    /// builder calls to seed and which only pass on what those return.
    fn plan(&self, bindings: &[ExprId], tail: ExprId, base: usize) -> Plan {
        let count = bindings.len() + 1;
        let mut plan = Plan {
            seeded: vec![None; count],
            aliased: vec![None; count],
            joins: vec![None; count],
        };
        for (at, &reader) in bindings.iter().chain([&tail]).enumerate() {
            let Some((before, built)) = self.put_after(reader, base + at) else {
                continue;
            };
            let Some(call) = built.0.index().checked_sub(base) else {
                continue;
            };
            let (Before::List(earlier) | Before::Element(earlier) | Before::Wrapped(earlier, _)) =
                before;
            let read_once = || self.read_once(bindings, tail, call, built);
            if call + 1 == at
                && earlier.0.index() < built.0.index()
                && let Some(join) = self.branch_join(bindings[call], reader, before, base + call)
                && read_once()
            {
                plan.joins[call] = Some(join);
                plan.aliased[at] = Some(built);
                continue;
            }
            if call < at
                && plan.seeded[call].is_none()
                // A named join may precede its literal prefix. Only constants
                // can be copied here without moving any computation.
                && (earlier.0.index() < built.0.index()
                    || matches!(before, Before::Wrapped(..))
                    && matches!(self.program.expr(bindings[earlier.0.index()-base]), Expr::Static(_)))
                && self.builds_from_nothing(bindings, base, bindings[call], before)
                && read_once()
            {
                plan.seeded[call] = Some(before);
                plan.aliased[at] = Some(built);
            }
        }
        plan
    }

    /// Ask last since counting reads walks the rest of the body.
    fn read_once(&self, bindings: &[ExprId], tail: ExprId, call: usize, built: Atom) -> bool {
        let rest = bindings[call + 1..].iter().copied().chain([tail]);
        super::walk::reads(
            self.program,
            super::walk::nested(self.program, rest),
            built.0.index(),
        ) == 1
    }

    /// What `expr` puts before a list, and that list, where it is a join or
    /// a push.
    fn put_after(&self, expr: ExprId, level: usize) -> Option<(Before, Atom)> {
        if matches!(self.program.expr(expr), Expr::Match(..)) {
            return joins::prefix(self.program, self.recognised, expr, level);
        }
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

    /// Whether `call` in a body whose first binding is at level `base`
    /// calls a builder with an empty list to build onto.
    fn builds_from_nothing(
        &self,
        bindings: &[ExprId],
        base: usize,
        call: ExprId,
        before: Before,
    ) -> bool {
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
        let mut list = self.program.params(callee)[seed];
        let mut value = definition(args[seed]);
        if let Before::Wrapped(_, ctor) = before {
            if let Some(join) = self.joins.get(&callee) {
                // A split view can pass through a join unchanged.
                let input = definition(args[join.input]);
                let flag = definition(args[join.flag]);
                if !matches!(input, Some(Expr::Call(..)))
                    || join.wrapper != ctor
                    || !matches!(flag, Some(Expr::Con(c, _)) if c == join.first)
                {
                    return false;
                }
            }
            let Some(Expr::Con(wrapper, fields)) = value else {
                return false;
            };
            if wrapper != ctor {
                return false;
            }
            list = self.program.fields(ctor)[0];
            value = definition(self.program.atoms(fields)[0]);
        }
        self.is_empty_list(list, value)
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
