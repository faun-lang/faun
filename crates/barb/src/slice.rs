//! A list built from consecutive elements of another, read as a part of it.
//!
//! A walk that pushes each element it reads onto an accumulator, and now
//! and then starts the accumulator again from nothing, copies a run of its
//! source an element at a time, backwards, and reverses each run where it
//! ends: a tokenizer written the functional way. Values never change, so
//! the reversed run is the elements of the source from where the run began:
//!
//! ```text
//! f([x, *rest], acc) = f(rest, [x, *acc])     f'(rest, start, taken + 1)
//! f(after, [])                                f'(after, after, 0)
//! reverse(acc)                                take(start, taken)
//! ```
//!
//! A sequence is a buffer and a part of one shares it, so nothing is copied.
//! Enter through [`slices`]. Nothing is recognized by name.

use rustc_hash::FxHashMap as HashMap;

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::scoped::{self, Origin, Started, is_empty};
use super::sequence::SequenceConstructors;
use super::{
    Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program, Range, SequenceOperation, TypeId,
    TypeShape,
};

/// Rewrite every walk that copies runs of a list onto an accumulator to
/// count each run instead, where every caller starts it with an empty
/// accumulator.
pub(crate) fn slices(program: &mut Program) -> Slices {
    let recognised = program.recognised().clone();
    let walks: Vec<Walk> = program
        .function_ids()
        .filter(|&id| !recognised.is_recognised(id))
        .filter_map(|id| Walk::of(program, &recognised, id))
        .filter(|walk| {
            let started = Started {
                function: walk.id,
                parameter: walk.accumulator,
            };
            started.always_empty(program, &recognised)
        })
        .collect();
    let mut slices = Slices::Unchanged;
    for walk in walks {
        let Some(counted) = Counted::for_walk(program, &recognised, &walk) else {
            continue;
        };
        slices = Slices::Written;
        let written = counted.walk_body(program, &walk);
        program.replace_body(counted.function, written);
        let callers: Vec<FunctionBody> = program
            .function_ids()
            .filter(|&caller| caller != walk.id && caller != counted.function)
            .filter_map(|caller| {
                let body = program.function(caller).body()?;
                super::walk::calls(program, body, walk.id)
                    .then(|| FunctionBody::new(caller, counted.caller_body(program, &walk, caller)))
            })
            .collect();
        program.replace_bodies(callers);
    }
    slices
}

/// Whether [`slices`] rewrote a walk, leaving the original for a sweep.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Slices {
    Unchanged,
    Written,
}

/// What the rewritten walk has in place of one expression of the original.
#[derive(Clone, Copy)]
enum Change {
    /// The accumulator with one more element is one more counted.
    Count,
    /// A call of itself passing that accumulator passes the count.
    Step,
    /// A call of itself passing an empty accumulator starts a run at the
    /// list it passes as the source.
    Restart,
    /// The accumulator reversed is the run.
    Run,
    /// A match on the accumulator that reads no field matches the run.
    Emptiness,
}

/// A walk this rewrites: which parameters are the source and the
/// accumulator, and what changes in its body.
struct Walk {
    id: FnId,
    source: usize,
    accumulator: usize,
    list: TypeId,
    changes: HashMap<ExprId, Change>,
}

impl Walk {
    fn of(program: &Program, recognised: &Recognised, id: FnId) -> Option<Self> {
        let body = program.function(id).body()?;
        if !super::walk::calls(program, body, id) {
            return None;
        }
        let params = program.params(id);
        let pairs = (0..params.len()).flat_map(|a| (0..params.len()).map(move |b| (a, b)));
        pairs
            .filter(|&(source, accumulator)| {
                source != accumulator && params[source] == params[accumulator]
            })
            .find_map(|(source, accumulator)| {
                let shape = super::sequence::sequence(program, params[source])?;
                let mut reader = Reader {
                    program,
                    recognised,
                    id,
                    source,
                    accumulator,
                    shape,
                    changes: HashMap::default(),
                    holds: true,
                };
                scoped::visit(
                    program,
                    body,
                    &mut scoped::parameters(program, id),
                    &mut |expr, origins| reader.read(expr, origins),
                );
                let has = |wanted: fn(&Change) -> bool| reader.changes.values().any(wanted);
                (reader.holds
                    && has(|change| matches!(change, Change::Step))
                    && has(|change| matches!(change, Change::Run)))
                .then_some(Self {
                    id,
                    source,
                    accumulator,
                    list: params[source],
                    changes: reader.changes,
                })
            })
    }
}

struct Reader<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    id: FnId,
    source: usize,
    accumulator: usize,
    shape: SequenceConstructors,
    changes: HashMap<ExprId, Change>,
    holds: bool,
}

impl Reader<'_> {
    fn read(&mut self, expr: ExprId, origins: &[Origin]) {
        let change = self.change(expr, origins);
        let reads_accumulator = super::walk::operands(self.program, expr)
            .any(|atom| atom.0.index() == self.accumulator || self.pushed(atom, origins).is_some());
        if let Some(change) = change {
            self.changes.insert(expr, change);
        } else {
            let calls_itself =
                matches!(self.program.expr(expr), Expr::Call(callee, _) if callee == self.id);
            self.holds &= !reads_accumulator && !calls_itself;
        }
    }

    /// The local holding the rest of the source, where `atom` is the
    /// accumulator with the element before that rest pushed onto it.
    fn pushed(&self, atom: Atom, origins: &[Origin]) -> Option<usize> {
        let Origin::Binding(wrote) = origins[atom.0.index()] else {
            return None;
        };
        let Expr::Con(ctor, fields) = self.program.expr(wrote) else {
            return None;
        };
        let &[a, b] = self.program.atoms(fields) else {
            return None;
        };
        let recursive = self.shape.recursive;
        let (element, onto) = if recursive == 0 { (b, a) } else { (a, b) };
        let Origin::Field {
            matched,
            ctor: taken,
            at,
        } = origins[element.0.index()]
        else {
            return None;
        };
        let Expr::Match(on, _) = self.program.expr(matched) else {
            return None;
        };
        let pushes_head = ctor == self.shape.push
            && taken == self.shape.push
            && at == 1 - recursive
            && on.0.index() == self.source
            && onto.0.index() == self.accumulator;
        // The fields of one match are consecutive locals.
        pushes_head.then(|| element.0.index() - at + recursive)
    }

    /// What `expr` becomes, where it reads the accumulator in a way the
    /// count can stand for.
    fn change(&self, expr: ExprId, origins: &[Origin]) -> Option<Change> {
        let is_accumulator = |atom: Atom| atom.0.index() == self.accumulator;
        match self.program.expr(expr) {
            Expr::Con(..) => self
                .pushed(Atom(Local::at(origins.len())), &with(origins, expr))
                .map(|_| Change::Count),
            Expr::Call(callee, args) if callee == self.id => {
                let args = self.program.atoms(args);
                let passed = args[self.accumulator];
                let elsewhere = args.iter().enumerate().any(|(at, &atom)| {
                    at != self.accumulator
                        && (is_accumulator(atom) || self.pushed(atom, origins).is_some())
                });
                if elsewhere {
                    None
                } else if let Some(rest) = self.pushed(passed, origins) {
                    (args[self.source].0.index() == rest).then_some(Change::Step)
                } else {
                    is_empty(self.program, origins, passed).then_some(Change::Restart)
                }
            }
            Expr::Call(callee, args) => {
                let reverses = self.recognised.sequences[callee.index()]
                    == Some(SequenceOperation::ReverseOnto);
                let &[from, onto] = self.program.atoms(args) else {
                    return None;
                };
                (reverses && is_accumulator(from) && is_empty(self.program, origins, onto))
                    .then_some(Change::Run)
            }
            Expr::Match(on, arms) if is_accumulator(on) => {
                (!scoped::reads_field(self.program, arms, origins.len()))
                    .then_some(Change::Emptiness)
            }
            Expr::Atom(_) | Expr::Static(_) | Expr::Match(..) => None,
        }
    }
}

fn with(origins: &[Origin], binding: ExprId) -> Vec<Origin> {
    let mut origins = origins.to_vec();
    origins.push(Origin::Binding(binding));
    origins
}

/// A match being copied: what it matches where it is copied to, and its
/// arms where it is copied from.
#[derive(Clone, Copy)]
struct Matched {
    on: Atom,
    arms: Range,
}

/// The walk counting its runs, and what it counts with.
struct Counted {
    function: FnId,
    take: FnId,
    zero: CtorId,
    succ: CtorId,
}

impl Counted {
    /// Declares the counting walk: the walk with where the run starts in
    /// place of the accumulator, and how many elements it has after them.
    fn for_walk(program: &mut Program, recognised: &Recognised, walk: &Walk) -> Option<Self> {
        let list = walk.list;
        let lengths = recognised.sequence_over(program, SequenceOperation::Length, &[list]);
        let count = match lengths {
            Some(length) => program.function(length).result,
            None => (0..program.types().len())
                .map(TypeId::at)
                .find(|&ty| matches!(super::type_shape(program, ty), TypeShape::Natural { .. }))?,
        };
        let TypeShape::Natural {
            empty: zero,
            push: succ,
            ..
        } = super::type_shape(program, count)
        else {
            return None;
        };
        let take = recognised
            .sequence_over(program, SequenceOperation::Take, &[list, count])
            .or_else(|| {
                let reverse = recognised.sequence_over(
                    program,
                    SequenceOperation::ReverseOnto,
                    &[list, list],
                )?;
                Some(super::sequence::write_take(program, list, count, reverse))
            })?;
        let function = program.declare_variant(walk.id, "counted_runs", |params| {
            params.push(crate::parameter("taken".to_owned(), count));
        });
        Some(Self {
            function,
            take,
            zero,
            succ,
        })
    }

    fn walk_body(&self, program: &mut Program, walk: &Walk) -> Body {
        let arity = program.params(walk.id).len();
        let body = program.function(walk.id).body().expect("a walk has a body");
        let locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
        self.body(program, walk, body, locals, arity + 1)
    }

    /// Copies `body` of the walk as a body whose first binding takes
    /// `level`, each expression changed as the walk says.
    fn body(
        &self,
        program: &mut Program,
        walk: &Walk,
        body: Body,
        mut locals: Vec<Atom>,
        level: usize,
    ) -> Body {
        let mut scope = Scope::at(level);
        let bindings = program.bindings(body.bindings).to_vec();
        for expr in bindings.into_iter().chain([body.tail]) {
            let value = self.expr(program, walk, expr, &locals, &mut scope);
            locals.push(value);
        }
        let result = locals.pop().expect("the tail");
        copy::close(program, scope, result)
    }

    fn expr(
        &self,
        program: &mut Program,
        walk: &Walk,
        expr: ExprId,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        let arity = program.params(walk.id).len();
        let start = Atom(Local::at(walk.accumulator));
        let taken = Atom(Local::at(arity));
        if let Expr::Match(on, arms) = program.expr(expr) {
            let on = if matches!(walk.changes.get(&expr), Some(Change::Emptiness)) {
                let run = self.run(program, start, taken);
                copy::push(program, scope, run)
            } else {
                locals[on.0.index()]
            };
            return self.matched(program, walk, Matched { on, arms }, locals, scope);
        }
        let mut edit = |program: &mut Program, scope: &mut Scope, id: ExprId, copied: Expr| match (
            walk.changes.get(&id),
            copied,
        ) {
            (Some(Change::Count), _) => {
                Expr::Con(self.succ, program.terms.store_atoms(std::iter::once(taken)))
            }
            (Some(Change::Step), Expr::Call(_, args)) => {
                let mut args = program.atoms(args).to_vec();
                let count = std::mem::replace(&mut args[walk.accumulator], start);
                args.push(count);
                Expr::Call(self.function, program.terms.store_atoms(args.into_iter()))
            }
            (Some(Change::Restart), Expr::Call(_, args)) => {
                self.started(program, scope, walk, program.atoms(args).to_vec())
            }
            (Some(Change::Run), _) => self.run(program, start, taken),
            (_, copied) => copied,
        };
        copy::expr(program, expr, locals, scope, Some(&mut edit))
    }

    fn caller_body(&self, program: &mut Program, walk: &Walk, caller: FnId) -> Body {
        let arity = program.params(caller).len();
        let body = program
            .function(caller)
            .body()
            .expect("a caller has a body");
        let locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
        let mut edit =
            |program: &mut Program, scope: &mut Scope, _: ExprId, copied: Expr| match copied {
                Expr::Call(function, args) if function == walk.id => {
                    self.started(program, scope, walk, program.atoms(args).to_vec())
                }
                other => other,
            };
        copy::body(program, body, locals, arity, Some(&mut edit))
    }

    /// Copies a match by hand: what it matches may have taken a binding of
    /// its own, which its arms' levels come after.
    fn matched(
        &self,
        program: &mut Program,
        walk: &Walk,
        matched: Matched,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> Atom {
        let mut copied = Vec::new();
        for arm in program.arms(matched.arms).to_vec() {
            let fields = program.fields(arm.ctor).len();
            let mut inner = locals.to_vec();
            inner.extend((0..fields).map(|at| Atom(Local::at(scope.level + at))));
            let body = self.body(program, walk, arm.body, inner, scope.level + fields);
            copied.push(Arm {
                ctor: arm.ctor,
                body,
            });
        }
        let arms = program.terms.store_arms(&copied);
        copy::push(program, scope, Expr::Match(matched.on, arms))
    }

    /// A call of the counting walk beginning a run at the source `args`
    /// passes.
    fn started(
        &self,
        program: &mut Program,
        scope: &mut Scope,
        walk: &Walk,
        mut args: Vec<Atom>,
    ) -> Expr {
        let none = program.terms.store_atoms(std::iter::empty());
        let zero = copy::push(program, scope, Expr::Con(self.zero, none));
        args[walk.accumulator] = args[walk.source];
        args.push(zero);
        Expr::Call(self.function, program.terms.store_atoms(args.into_iter()))
    }

    fn run(&self, program: &mut Program, start: Atom, taken: Atom) -> Expr {
        Expr::Call(
            self.take,
            program.terms.store_atoms([start, taken].into_iter()),
        )
    }
}
