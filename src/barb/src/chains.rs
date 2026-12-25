//! Choose the types that are stored as chains of cells instead of buffers.
//!
//! A type with an empty constructor and a constructor of one element and the
//! rest has the shape of a sequence. It is normally stored in a buffer. A
//! buffer can grow at one end while nothing else references it, and iterating
//! over it follows no pointers. If a program adds an element to a value that it
//! still uses, the whole buffer is copied:
//!
//! ```text
//! forked(placement, column) =
//!   first = Queen(column, placement)          // `placement` is read again,
//!   Pair(first, Queen(column + 1, placement)) // so its buffer is copied
//! ```
//!
//! A search that tries every move from a position copies the position for each
//! move. In a chain, each constructor is a cell that points to the rest, so
//! each move takes one new cell and shares the position.
//!
//! A type becomes a chain if all of these are true. The pass runs before
//! sequence operations are recognized for the other passes.
//!
//! - A value is extended while in use. Either a constructor is applied to a
//!   local that is read again afterwards, or the local is passed to a parameter
//!   that the callee extends and is read again after the call.
//! - No recognized sequence operation takes or returns the type. A buffer gives
//!   the length, a slice, a replaced element or an appended element without
//!   iterating, and a chain can't.
//! - No external routine takes or returns the type, because routines read
//!   buffers. The same goes for the program's entry.
//! - No recursion on the type needs the stack. A call cycle with a call outside
//!   tail position uses stack for each iteration. Later passes turn such a
//!   cycle into a loop if it builds or reads a sequence, but not if it builds
//!   or reads a chain. So the cycle may not return the type, or pass itself a
//!   different value of the type.
//!
//! Only the shape of the type changes. Its constructors, its constants and
//! every definition stay the same.

use std::rc::Rc;

use rustc_hash::FxHashMap;

use super::facts::Recognised;
use super::walk;
use super::{Atom, Body, Expr, ExprId, FnId, Program, TypeId, TypeShape, type_shape};

pub(crate) fn chains(program: &mut Program) {
    for ty in chained(program) {
        program.chain(ty);
    }
}

fn chained(program: &Program) -> Vec<TypeId> {
    let mut found = Candidates::of(program);
    if found.0.iter().all(|&extended| !extended) {
        return Vec::new();
    }
    found.decline_listed(program, &program.recognition());
    found.decline_external(program);
    found.decline_waiting(program);
    (0..found.0.len())
        .filter(|&at| found.0[at])
        .map(TypeId::at)
        .collect()
}

/// For each type, whether it is extended while in use and hasn't been declined.
struct Candidates(Vec<bool>);

impl Candidates {
    fn of(program: &Program) -> Self {
        let extends = Extends::of(program);
        let mut extended = vec![false; program.types().len()];
        for id in program.function_ids() {
            if let Some(body) = program.function(id).body() {
                let scan = Scan {
                    program,
                    extends: &extends,
                };
                let depth = program.params(id).len();
                scan.body(body, depth, &mut Vec::new(), &mut extended);
            }
        }
        Self(extended)
    }

    fn decline(&mut self, ty: TypeId) {
        self.0[ty.index()] = false;
    }

    /// Declines every type that a recognized sequence operation takes or
    /// returns.
    fn decline_listed(&mut self, program: &Program, recognised: &Recognised) {
        for id in program.function_ids() {
            if recognised.sequences[id.index()].is_some() {
                for &ty in signature(program, id) {
                    self.decline(ty);
                }
            }
        }
    }

    /// Declines every type that an external routine or the entry takes or
    /// returns, including the types of fields.
    fn decline_external(&mut self, program: &Program) {
        let mut seen = vec![false; program.types().len()];
        let mut waiting: Vec<TypeId> = program
            .function_ids()
            .filter(|&id| program.function(id).body().is_none() || id == program.entry())
            .flat_map(|id| signature(program, id))
            .copied()
            .collect();
        while let Some(ty) = waiting.pop() {
            if std::mem::replace(&mut seen[ty.index()], true) {
                continue;
            }
            self.decline(ty);
            waiting.extend(fields(program, ty));
        }
    }

    /// Declines every sequence that a call cycle returns or passes to itself
    /// changed, if the cycle has a call outside tail position.
    fn decline_waiting(&mut self, program: &Program) {
        let direct = Direct::of(program);
        for round in &program.graph().rounds {
            let waits = round.iter().any(|&id| waits(program, round, id));
            if !waits {
                continue;
            }
            for &id in round {
                for ty in direct.sequences_in(program.function(id).result) {
                    self.decline(ty);
                }
                for ty in changed(program, &direct, round, id) {
                    self.decline(ty);
                }
            }
        }
    }
}

fn signature(program: &Program, id: FnId) -> impl Iterator<Item = &TypeId> {
    (program.params(id).iter()).chain([&program.function(id).result])
}

fn fields(program: &Program, ty: TypeId) -> impl Iterator<Item = TypeId> + '_ {
    (program.ctors(ty).iter()).flat_map(|ctor| program.types_of(ctor.fields).iter().copied())
}

/// Returns whether `id` calls a definition of its call cycle outside tail
/// position.
fn waits(program: &Program, round: &[FnId], id: FnId) -> bool {
    (program.function(id).body()).is_some_and(|body| waits_in(program, round, body))
}

fn waits_in(program: &Program, round: &[FnId], body: Body) -> bool {
    let bindings = program.bindings(body.bindings).iter().copied();
    let waited = walk::nested(program, bindings)
        .any(|expr| matches!(program.expr(expr), Expr::Call(callee, _) if round.contains(&callee)));
    waited
        || match program.expr(body.tail) {
            Expr::Match(_, arms) => {
                (program.arms(arms).iter()).any(|arm| waits_in(program, round, arm.body))
            }
            _ => false,
        }
}

/// Returns the sequences in the arguments that `id` passes to its call cycle.
/// An argument is skipped if `id` passes its own parameter to itself in the
/// same position.
fn changed<'a>(
    program: &'a Program,
    direct: &'a Direct,
    round: &'a [FnId],
    id: FnId,
) -> impl Iterator<Item = TypeId> + 'a {
    let body = program.function(id).body();
    body.into_iter()
        .flat_map(|body| walk::within(program, body))
        .filter_map(move |expr| match program.expr(expr) {
            Expr::Call(callee, args) if round.contains(&callee) => Some((callee, args)),
            _ => None,
        })
        .flat_map(move |(callee, args)| {
            (program.atoms(args).iter().zip(program.params(callee)))
                .enumerate()
                .filter(move |&(at, (arg, _))| callee != id || arg.0.index() != at)
                .flat_map(|(_, (_, &ty))| direct.sequences_in(ty))
        })
}

/// For each type, the sequences that its values contain directly: the type
/// itself if it is a sequence, and those of its fields.
///
/// A recursive type's fields are left out, because its values are always stored
/// behind a pointer.
struct Direct(Vec<Vec<TypeId>>);

impl Direct {
    fn of(program: &Program) -> Self {
        let count = program.types().len();
        let recursive: Vec<bool> = (0..count)
            .map(|at| {
                let ty = TypeId::at(at);
                reaches(program, fields(program, ty), |found| found == ty, |_| true)
            })
            .collect();
        let sequences = (0..count)
            .map(|at| {
                let mut found = Vec::new();
                reaches(
                    program,
                    [TypeId::at(at)],
                    |ty| {
                        if step(program, ty).is_some() {
                            found.push(ty);
                        }
                        false
                    },
                    |ty| !recursive[ty.index()],
                );
                found
            })
            .collect();
        Self(sequences)
    }

    fn sequences_in(&self, ty: TypeId) -> impl Iterator<Item = TypeId> + '_ {
        self.0[ty.index()].iter().copied()
    }
}

/// Returns whether `found` is true of a type in `from` or of a type nested in
/// its fields. Only the fields of types that pass `through` are searched.
fn reaches(
    program: &Program,
    from: impl IntoIterator<Item = TypeId>,
    mut found: impl FnMut(TypeId) -> bool,
    through: impl Fn(TypeId) -> bool,
) -> bool {
    let mut seen = vec![false; program.types().len()];
    let mut waiting: Vec<TypeId> = from.into_iter().collect();
    while let Some(ty) = waiting.pop() {
        if std::mem::replace(&mut seen[ty.index()], true) {
            continue;
        }
        if found(ty) {
            return true;
        }
        if through(ty) {
            waiting.extend(fields(program, ty));
        }
    }
    false
}

fn step(program: &Program, ty: TypeId) -> Option<Step> {
    match type_shape(program, ty) {
        TypeShape::Sequence {
            push, recursive, ..
        } => Some(Step {
            ty,
            rest: recursive,
            push,
        }),
        _ => None,
    }
}

#[derive(Clone, Copy)]
struct Step {
    ty: TypeId,
    push: super::CtorId,
    rest: usize,
}

/// For each definition, the parameters that it extends, either itself or by
/// passing them to a definition that does.
struct Extends(Vec<Vec<bool>>);

impl Extends {
    fn of(program: &Program) -> Self {
        let mut extends = Self(
            program
                .function_ids()
                .map(|id| vec![false; program.params(id).len()])
                .collect(),
        );
        loop {
            let mut found = Vec::new();
            for id in program.function_ids() {
                let Some(body) = program.function(id).body() else {
                    continue;
                };
                let params = &extends.0[id.index()];
                for expr in walk::within(program, body) {
                    extends.extended(program, expr, &mut |_, Atom(local)| {
                        if params.get(local.index()) == Some(&false) {
                            found.push((id, local.index()));
                        }
                    });
                }
            }
            if found.is_empty() {
                return extends;
            }
            for (id, at) in found {
                extends.0[id.index()][at] = true;
            }
        }
    }

    /// Calls `found` with each local that `expr` extends and the type of the
    /// sequence. `expr` extends the rest of a sequence that it constructs, and
    /// each argument to a parameter that the callee extends.
    fn extended(&self, program: &Program, expr: ExprId, found: &mut impl FnMut(TypeId, Atom)) {
        match program.expr(expr) {
            Expr::Con(ctor, args) => {
                if let Some(step) = step(program, program.ctor(ctor).owner)
                    && step.push == ctor
                {
                    found(step.ty, program.atoms(args)[step.rest]);
                }
            }
            Expr::Call(callee, args) => {
                let passed = program.atoms(args).iter().zip(program.params(callee));
                for ((&arg, &ty), _) in passed
                    .zip(&self.0[callee.index()])
                    .filter(|&(_, &extends)| extends)
                {
                    found(ty, arg);
                }
            }
            Expr::Atom(_) | Expr::Static(_) | Expr::Match(..) => {}
        }
    }
}

/// A match that encloses the body being scanned. `level` is the level that the
/// match binds, `at` is its position in its own body, and `last` has the last
/// reads of that body.
///
/// A local below `level` has the same level in the arms and after the match.
struct After {
    level: usize,
    at: usize,
    last: Rc<LastReads>,
}

/// The position of the last expression of a body that reads each local, by
/// level.
///
/// An arm's own locals are recorded too, under levels that later bindings of
/// the body reuse. This is harmless, because a local is only looked up for
/// reads after the expression that binds it, and no arm after that reuses its
/// level.
struct LastReads(FxHashMap<usize, usize>);

impl LastReads {
    fn of(program: &Program, exprs: &[ExprId]) -> Self {
        let mut last = FxHashMap::default();
        for (at, &expr) in exprs.iter().enumerate() {
            for read in walk::nested(program, [expr]) {
                for Atom(local) in walk::operands(program, read) {
                    last.insert(local.index(), at);
                }
            }
        }
        Self(last)
    }

    fn after(&self, at: usize, level: usize) -> bool {
        self.0.get(&level).is_some_and(|&last| last > at)
    }
}

struct Scan<'a> {
    program: &'a Program,
    extends: &'a Extends,
}

impl Scan<'_> {
    /// Marks in `extended` each sequence that `body` extends while the extended
    /// local is still in use.
    ///
    /// The local is in use if it is read again in the same expression, later in
    /// `body`, or after an enclosing match.
    fn body(&self, body: Body, depth: usize, outer: &mut Vec<After>, extended: &mut [bool]) {
        let program = self.program;
        let exprs: Vec<ExprId> = (program.bindings(body.bindings).iter().copied())
            .chain([body.tail])
            .collect();
        let last = Rc::new(LastReads::of(program, &exprs));
        for (at, &expr) in exprs.iter().enumerate() {
            self.extends.extended(program, expr, &mut |ty, Atom(on)| {
                let level = on.index();
                if walk::reads(program, walk::nested(program, [expr]), level) > 1
                    || last.after(at, level)
                    || outer
                        .iter()
                        .any(|after| level < after.level && after.last.after(after.at, level))
                {
                    extended[ty.index()] = true;
                }
            });
            if let Expr::Match(_, arms) = program.expr(expr) {
                let level = depth + at;
                outer.push(After {
                    level,
                    at,
                    last: Rc::clone(&last),
                });
                for arm in program.arms(arms) {
                    let bound = level + program.fields(arm.ctor).len();
                    self.body(arm.body, bound, outer, extended);
                }
                outer.pop();
            }
        }
    }
}
