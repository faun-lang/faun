//! Replaces a list that copies consecutive elements of another list with a
//! slice of that list.
//!
//! A tokenizer can be written as a walk that adds each character to an
//! accumulator. At the end of a token it reverses the accumulator and starts
//! again with an empty one. The reversed list has the same elements as the
//! source from where the token began, so the walk can count them instead:
//!
//! ```text
//! f([x, *rest], acc) = f(rest, [x, *acc])     f'(rest, start, taken + 1)
//! f(after, [])                                f'(after, after, 0)
//! reverse(acc)                                take(start, taken)
//! ```
//!
//! A walk that appends its elements returns the accumulator without reversing
//! it. Both kinds stop at the same element as before.
//!
//! A list is stored in a buffer that its slices share, so the slice copies
//! nothing.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::scoped::{self, Callers, Origin, is_empty};
use super::sequence::SequenceConstructors;
use super::{
    Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program, Range, SequenceOperation, TypeId,
    TypeShape,
};

/// Rewrites every walk that copies runs of a list to an accumulator so that it
/// counts each run.
///
/// Every caller must start the walk with an empty accumulator. Returns the new
/// definitions, which can then be fused.
pub(crate) fn slices(program: &mut Program) -> Vec<FnId> {
    let recognised = program.recognised().clone();
    let callers = Callers::of(program);
    let walks: Vec<Walk> = program
        .function_ids()
        .filter(|&id| !recognised.is_recognised(id) && callers.calls_itself(id))
        .filter_map(|id| Walk::of(program, &recognised, id))
        .filter(|walk| callers.always_empty(program, &recognised, walk.id, walk.accumulator))
        .collect();
    let mut slices = Vec::new();
    for walk in walks {
        let Some(counted) = Counted::for_walk(program, &recognised, &walk) else {
            continue;
        };
        slices.push(counted.function);
        let written = counted.walk_body(program, &walk);
        program.replace_body(counted.function, written);
        let callers: Vec<FunctionBody> = program
            .function_ids()
            .filter(|&caller| caller != walk.id && caller != counted.function)
            .filter_map(|caller| {
                let body = program.function(caller).body()?;
                super::walk::calls(program, body, walk.id).then(|| {
                    FunctionBody::new(
                        caller,
                        counted.caller_body(program, &recognised, &walk, caller),
                    )
                })
            })
            .collect();
        program.replace_bodies(callers);
    }
    slices
}

/// The replacement for one expression of the walk.
#[derive(Clone, Copy)]
enum Change {
    /// Adding an element to the accumulator becomes adding one to the count.
    Count,
    /// A recursive call with that accumulator passes on the count.
    Step,
    /// A recursive call with an empty accumulator starts a new run at the list
    /// that it passes as the source.
    Restart,
    /// The accumulator in source order becomes a slice of the source.
    Run,
    /// A match on the accumulator that reads no field becomes a match on the
    /// slice.
    Emptiness,
}

/// A walk to rewrite, with the positions of its source and accumulator and the
/// changes to its body.
struct Walk {
    id: FnId,
    source: usize,
    accumulator: usize,
    list: TypeId,
    order: Order,
    changes: HashMap<ExprId, Change>,
}

impl Walk {
    /// Returns whether every path returns the one run that the walk copies. The
    /// caller knows where that run starts, so the walk only needs to return its
    /// length and the caller takes the slice.
    fn single(&self, program: &Program) -> bool {
        if self
            .changes
            .values()
            .any(|c| matches!(c, Change::Restart | Change::Emptiness))
        {
            return false;
        }
        let body = program.function(self.id).body().expect("a walk has a body");
        let answer = |id: &ExprId| matches!(self.changes.get(id), Some(Change::Run | Change::Step));
        let tails = super::flow::tails(program, body);
        tails.iter().all(answer)
            && super::walk::within(program, body).filter(answer).count() == tails.len()
    }

    fn declare(&self, program: &mut Program, count: TypeId) -> (FnId, bool) {
        let single = self.single(program);
        let function = if single {
            let mut params = program.params(self.id).to_vec();
            params[self.accumulator] = count;
            let name = format!(
                "{}.prefix_length",
                program.name(program.function(self.id).name)
            );
            program.declare(&name, &params, count)
        } else {
            program.declare_variant(self.id, "counted_runs", |params| {
                params.push(crate::parameter("taken".to_owned(), count));
            })
        };
        (function, single)
    }

    fn of(program: &Program, recognised: &Recognised, id: FnId) -> Option<Self> {
        let body = program.function(id).body()?;
        let params = program.params(id);
        let pairs = (0..params.len()).flat_map(|a| (0..params.len()).map(move |b| (a, b)));
        pairs
            .filter(|&(source, accumulator)| {
                source != accumulator && params[source] == params[accumulator]
            })
            .find_map(|(source, accumulator)| {
                let shape = super::sequence::sequence(program, params[source])?;
                let order = Order::of(program, body, accumulator);
                let mut reader = Reader {
                    order,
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
                    order,
                    changes: reader.changes,
                })
            })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    Reverse,
    Forward,
}

impl Order {
    fn of(program: &Program, body: Body, accumulator: usize) -> Self {
        if super::walk::within(program, body)
            .any(|expr| matches!(program.expr(expr), Expr::Atom(a) if a.0.index() == accumulator))
        {
            Self::Forward
        } else {
            Self::Reverse
        }
    }
}

struct Reader<'a> {
    order: Order,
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

    /// If `atom` is the accumulator with the head of the source added, returns
    /// the local that holds the rest of the source.
    fn pushed(&self, atom: Atom, origins: &[Origin]) -> Option<usize> {
        let Origin::Binding(wrote) = origins[atom.0.index()] else {
            return None;
        };
        self.push(wrote, origins)
    }

    fn push(&self, wrote: ExprId, origins: &[Origin]) -> Option<usize> {
        let recursive = self.shape.recursive;
        let (fields, at) = match (self.order, self.program.expr(wrote)) {
            (Order::Reverse, Expr::Con(ctor, fields)) if ctor == self.shape.push => {
                (fields, recursive)
            }
            (Order::Forward, Expr::Call(callee, args))
                if self.recognised.sequences[callee.index()] == Some(SequenceOperation::Append) =>
            {
                (args, 0)
            }
            _ => return None,
        };
        let fields = self.program.atoms(fields);
        let (onto, element) = (fields[at], fields[1 - at]);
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
        let pushes_head = taken == self.shape.push
            && at == 1 - recursive
            && on.0.index() == self.source
            && onto.0.index() == self.accumulator;
        pushes_head.then(|| element.0.index() - at + recursive)
    }

    /// Returns the replacement for `expr`, or `None` if it needs no change or
    /// reads the accumulator in a way that the count can't replace.
    fn change(&self, expr: ExprId, origins: &[Origin]) -> Option<Change> {
        let is_accumulator = |atom: Atom| atom.0.index() == self.accumulator;
        match self.program.expr(expr) {
            Expr::Atom(atom) if self.order == Order::Forward && is_accumulator(atom) => {
                Some(Change::Run)
            }
            _ if self.push(expr, origins).is_some() => Some(Change::Count),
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
                let reverses = self.order == Order::Reverse
                    && self.recognised.sequences[callee.index()]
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
            Expr::Con(..) | Expr::Atom(_) | Expr::Static(_) | Expr::Match(..) => None,
        }
    }
}

/// If `expr` drops the length of a prefix from the source, returns the call of
/// the walk that built the prefix. The length may have one added, for a
/// delimiter.
///
/// A slice of a short prefix can keep a large input in memory. It is worth that
/// if the caller splits the input at the end of the prefix and uses both parts.
fn split_prefix(
    program: &Program,
    recognised: &Recognised,
    walk: &Walk,
    expr: ExprId,
    origins: &[Origin],
) -> Option<ExprId> {
    let operation = |expr, wanted| {
        let Expr::Call(id, args) = program.expr(expr) else {
            return None;
        };
        (recognised.sequences.get(id.index()) == Some(&Some(wanted))).then(|| program.atoms(args))
    };
    let &[source, count] = operation(expr, SequenceOperation::Drop)? else {
        return None;
    };
    let Origin::Binding(length) = origins[count.0.index()] else {
        return None;
    };
    // A tokenizer can drop the delimiter along with the prefix.
    let length = if let Expr::Call(add, args) = program.expr(length)
        && recognised.operations[add.index()] == Some(crate::Operation::Add)
        && let &[n, skip] = program.atoms(args)
        && let Origin::Binding(step) = origins[skip.0.index()]
        && let Expr::Static(value) = program.expr(step)
        && let crate::ConstantView::Natural(value) = program.constant(value).view()
        && value.try_u64().ok() == Some(1)
        && let Origin::Binding(len) = origins[n.0.index()]
    {
        len
    } else {
        length
    };
    let &[prefix] = operation(length, SequenceOperation::Length)? else {
        return None;
    };
    let Origin::Binding(call) = origins[prefix.0.index()] else {
        return None;
    };
    let Expr::Call(id, args) = program.expr(call) else {
        return None;
    };
    (id == walk.id && program.atoms(args)[walk.source] == source).then_some(call)
}

/// A match to copy. `on` is a local of the new body, and `arms` are those of
/// the old one.
#[derive(Clone, Copy)]
struct Matched {
    on: Atom,
    arms: Range,
}

/// The new walk that counts its runs, and the definitions it uses.
struct Counted {
    single: bool,
    function: FnId,
    take: FnId,
    zero: CtorId,
    succ: CtorId,
}

impl Counted {
    /// Declares the new walk. If it returns a single prefix, it only needs a
    /// count. Otherwise it also has a parameter for the start of the current
    /// run, so that it can take the slice at the end of each run.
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
        let (function, single) = walk.declare(program, count);
        Some(Self {
            single,
            function,
            take,
            zero,
            succ,
        })
    }

    fn walk_body(&self, program: &mut Program, walk: &Walk) -> Body {
        let arity = program.params(walk.id).len();
        let body = program.function(walk.id).body().expect("a walk has a body");
        let mut locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
        self.body(
            program,
            walk,
            body,
            &mut locals,
            program.params(self.function).len(),
        )
    }

    /// Copies `body` with the walk's changes. `level` is the level of its first
    /// binding.
    fn body(
        &self,
        program: &mut Program,
        walk: &Walk,
        body: Body,
        locals: &mut Vec<Atom>,
        level: usize,
    ) -> Body {
        let mut scope = Scope::at(level);
        let bindings = program.bindings(body.bindings).to_vec();
        for expr in bindings.into_iter().chain([body.tail]) {
            let value = self.expr(program, walk, expr, locals, &mut scope);
            locals.push(value);
        }
        let result = locals.pop().expect("the tail");
        copy::close(program, scope, result)
    }

    fn counter(&self, program: &Program, walk: &Walk) -> Atom {
        let at = if self.single {
            walk.accumulator
        } else {
            program.params(walk.id).len()
        };
        Atom(Local::at(at))
    }

    fn expr(
        &self,
        program: &mut Program,
        walk: &Walk,
        expr: ExprId,
        locals: &mut Vec<Atom>,
        scope: &mut Scope,
    ) -> Atom {
        let start = Atom(Local::at(walk.accumulator));
        let taken = self.counter(program, walk);
        if matches!(walk.changes.get(&expr), Some(Change::Run)) {
            if self.single {
                return taken;
            }
            let run = self.run(program, start, taken);
            return copy::push(program, scope, run);
        }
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
                if self.single {
                    return Expr::Call(self.function, args);
                }
                let mut args = program.atoms(args).to_vec();
                let count = std::mem::replace(&mut args[walk.accumulator], start);
                args.push(count);
                Expr::Call(self.function, program.terms.store_atoms(args.into_iter()))
            }
            (Some(Change::Restart), Expr::Call(_, args)) => {
                self.started(program, scope, walk, program.atoms(args).to_vec())
            }
            (_, copied) => copied,
        };
        copy::expr(program, expr, locals, scope, Some(&mut edit))
    }

    fn caller_body(
        &self,
        program: &mut Program,
        recognised: &Recognised,
        walk: &Walk,
        caller: FnId,
    ) -> Body {
        let arity = program.params(caller).len();
        let body = program
            .function(caller)
            .body()
            .expect("a caller has a body");
        let locals = (0..arity).map(|at| Atom(Local::at(at))).collect();
        let mut splits = HashSet::default();
        if walk.order == Order::Forward {
            scoped::visit(
                program,
                body,
                &mut scoped::parameters(program, caller),
                &mut |expr, origins| {
                    if let Some(call) = split_prefix(program, recognised, walk, expr, origins) {
                        splits.insert(call);
                    }
                },
            );
            if splits.is_empty() {
                return body;
            }
        }
        let mut edit =
            |program: &mut Program, scope: &mut Scope, id: ExprId, copied: Expr| match copied {
                Expr::Call(function, args)
                    if function == walk.id
                        && (walk.order == Order::Reverse || splits.contains(&id)) =>
                {
                    self.started(program, scope, walk, program.atoms(args).to_vec())
                }
                other => other,
            };
        copy::body(program, body, locals, arity, Some(&mut edit))
    }

    /// Copies a match. Its scrutinee may have needed a new binding, so the
    /// levels in its arms are counted from the current scope.
    fn matched(
        &self,
        program: &mut Program,
        walk: &Walk,
        matched: Matched,
        locals: &mut Vec<Atom>,
        scope: &mut Scope,
    ) -> Atom {
        let mut copied = Vec::new();
        for arm in program.arms(matched.arms).to_vec() {
            let fields = program.fields(arm.ctor).len();
            let body = copy::within_arm(locals, scope.level, fields, |locals| {
                self.body(program, walk, arm.body, locals, scope.level + fields)
            });
            copied.push(Arm {
                ctor: arm.ctor,
                body,
            });
        }
        let arms = program.terms.store_arms(&copied);
        copy::push(program, scope, Expr::Match(matched.on, arms))
    }

    /// Returns a call of the new walk that starts a run at the source in
    /// `args`.
    fn started(
        &self,
        program: &mut Program,
        scope: &mut Scope,
        walk: &Walk,
        mut args: Vec<Atom>,
    ) -> Expr {
        let none = program.terms.store_atoms(std::iter::empty());
        let zero = copy::push(program, scope, Expr::Con(self.zero, none));
        if self.single {
            let start = args[walk.source];
            args[walk.accumulator] = zero;
            let call = Expr::Call(self.function, program.terms.store_atoms(args.into_iter()));
            let taken = copy::push(program, scope, call);
            return self.run(program, start, taken);
        }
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
