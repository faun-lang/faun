//! A type shaped as a sequence that the program uses as a chain.
//!
//! A type with an empty constructor and a step of one value and the rest
//! is a sequence, stored as a buffer: it grows at one end where nothing
//! else references it, and a walk reads it without following a reference.
//! A step built on a value that is still in use cannot be written into
//! that value's buffer, so the whole buffer is copied for one more element:
//!
//! ```text
//! forked(placement, column) =
//!   first = Queen(column, placement)          // `placement` is read again,
//!   Pair(first, Queen(column + 1, placement)) // so its buffer is copied
//! ```
//!
//! A search that tries every move from one position copies the position
//! for each move. Stored as a chain, where each step is a cell that
//! references the next, the same step is one cell and the value it extends
//! is shared. So a type becomes a chain here, before anything is
//! recognized of sequences, where all of these are true:
//!
//! - **It is extended while in use.** A step is built on a local that is
//!   read again afterwards, or the local is passed to a parameter that the
//!   callee builds a step on, and read again after the call.
//! - **Nothing reads it as a list.** No definition recognized as a sequence
//!   operation takes or returns it. A buffer gives its length, a run of its
//!   elements, a replaced element and an element added at its end without
//!   a walk, and a chain gives none of them.
//! - **It never leaves the program.** No external routine takes or returns
//!   it, since a routine reads a buffer.
//! - **No walk of it waits on itself.** A cycle of calls with a call
//!   outside tail position uses stack for every iteration. Later passes
//!   make such a cycle a loop where it builds or walks a sequence, and not
//!   where it builds or walks a chain. So such a cycle may neither return
//!   the type nor pass itself a different value of it.
//!
//! Only the type's shape changes. Its constructors, its constants and
//! every definition stay as written. Enter through [`chains`].

use std::cell::OnceCell;
use std::rc::Rc;

use rustc_hash::FxHashMap;

use super::facts::Recognised;
use super::walk;
use super::{Atom, Body, Expr, ExprId, FnId, Program, TypeId, TypeShape, type_shape};

/// Make a chain of every type the program uses as one.
pub(crate) fn chains(program: &mut Program) {
    for ty in chained(program) {
        program.chain(ty);
    }
}

/// The types shaped as sequences that the program uses as chains.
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

/// Which types are extended while in use, less those declined since.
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

    /// Decline every type a recognized sequence operation takes or returns.
    fn decline_listed(&mut self, program: &Program, recognised: &Recognised) {
        for id in program.function_ids() {
            if recognised.sequences[id.index()].is_some() {
                for &ty in signature(program, id) {
                    self.decline(ty);
                }
            }
        }
    }

    /// Decline every type in a value an external routine or the entry
    /// takes or returns.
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

    /// Decline every sequence that a cycle of calls with a call outside
    /// tail position returns, or passes itself changed.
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

/// The types of a definition's parameters and of its result.
fn signature(program: &Program, id: FnId) -> impl Iterator<Item = &TypeId> {
    (program.params(id).iter()).chain([&program.function(id).result])
}

/// The type of every field of every constructor of `ty`.
fn fields(program: &Program, ty: TypeId) -> impl Iterator<Item = TypeId> + '_ {
    (program.ctors(ty).iter()).flat_map(|ctor| program.types_of(ctor.fields).iter().copied())
}

/// Whether `id` calls a definition of its `round` outside tail position.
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

/// The sequences in each argument `id` passes to its `round`, except its
/// own parameter passed to itself in the same position.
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

/// The sequences a value of each type contains directly: the type itself
/// where it is one, and those among its fields. A field of a recursive type
/// contains none, since its values are stored behind a reference whatever
/// they contain.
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

/// Whether `found` is true of a type among `from` or of a field of one,
/// reading the fields only of the types `through` allows.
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

/// The step of a sequence, and which of its fields is the rest.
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

/// Which parameters each definition builds a step on, directly or by
/// passing one to a definition that does.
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

    /// Each local `expr` builds a step on, with the sequence's type: the
    /// rest of a step it constructs, and each argument to a parameter the
    /// callee builds a step on.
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

/// A match some body is an arm of: the level it binds, where it stands in
/// its own body, and that body's last reads. The expressions after it and
/// its arms read the same local at every level below the one it binds.
struct After {
    level: usize,
    at: usize,
    last: Rc<LastReads>,
}

/// Where each local is last read among a body's expressions, by level, found
/// when first asked for, as few bodies extend a sequence. An arm's own locals
/// are entered too, at the levels they share with the body's later ones.
/// Nothing asks about those: a local is asked about only past the expression
/// that binds it, which no arm before that reads.
struct LastReads {
    body: Body,
    last: OnceCell<FxHashMap<usize, usize>>,
}

impl LastReads {
    const fn of(body: Body) -> Self {
        Self {
            body,
            last: OnceCell::new(),
        }
    }

    fn read(&self, program: &Program) -> FxHashMap<usize, usize> {
        let mut last = FxHashMap::default();
        let bindings = program.bindings(self.body.bindings);
        for (at, &expr) in bindings.iter().chain([&self.body.tail]).enumerate() {
            for read in walk::nested(program, [expr]) {
                for Atom(local) in walk::operands(program, read) {
                    last.insert(local.index(), at);
                }
            }
        }
        last
    }

    /// Whether an expression after the one at `at` reads local `level`.
    fn after(&self, program: &Program, at: usize, level: usize) -> bool {
        let last = self.last.get_or_init(|| self.read(program));
        last.get(&level).is_some_and(|&last| last > at)
    }
}

struct Scan<'a> {
    program: &'a Program,
    extends: &'a Extends,
}

impl Scan<'_> {
    /// Mark in `extended` each sequence that `body` builds a step on where
    /// the local it extends is read again: in the same expression, later in
    /// `body`, or after a match that `body` is an arm of. `body` binds from
    /// `depth`.
    fn body(&self, body: Body, depth: usize, outer: &mut Vec<After>, extended: &mut [bool]) {
        let program = self.program;
        let last = Rc::new(LastReads::of(body));
        let bindings = program.bindings(body.bindings);
        for (at, &expr) in bindings.iter().chain([&body.tail]).enumerate() {
            self.extends.extended(program, expr, &mut |ty, Atom(on)| {
                let level = on.index();
                if walk::reads(program, walk::nested(program, [expr]), level) > 1
                    || last.after(program, at, level)
                    || outer.iter().any(|after| {
                        level < after.level && after.last.after(program, after.at, level)
                    })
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
