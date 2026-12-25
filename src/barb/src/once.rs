//! Evaluates each constant once.
//!
//! A definition without parameters is a constant. It is written as a call, so a
//! loop that uses a lookup table would build the table again in every round.
//! This pass handles each constant that does any work, before inlining can copy
//! it into the loops that read it:
//!
//! - A constant that can be evaluated within the folding budget is folded. Its
//!   body becomes the value, which is stored in the program as a literal is.
//! - A constant that runs at most once is left alone. It has one call, in a
//!   definition that itself runs at most once. Inlining can then copy it to
//!   where it is read and fuse it, as with `List.range(n).map(f).sum()`.
//! - Any other constant is evaluated once, at the start of the entry. Every
//!   definition that reaches a call of it gets one more parameter for the
//!   value, and reads that parameter instead of making the call:
//!
//! ```text
//! k = table(..)                   main(h) = k = table(..); .. step(k, x) ..
//! step(x) = .. k() .. step(x')    step(x, k) = .. k .. step(x', k)
//! main(h) = .. step(x) ..
//! ```
//!
//! A parameter that a loop passes on unchanged is borrowed, so the rounds don't
//! count references to it. The constant isn't stored in a static place. It is
//! reference counted like any other value: a write copies it if something else
//! holds it, and it is freed after its last use.
//!
//! The entry evaluates its constants before the rest of its body. If only one
//! arm reads a constant, cleanup then moves the evaluation into that arm.
//! Otherwise a path that doesn't read the constant may still evaluate it.
//! Constants are pure, so the only effect this can have is that a constant that
//! never returns hangs the program earlier than it would have.
//!
//! That is allowed only for a definition that the source names. A computation
//! that `lift` took out of a body may come from a branch that is never taken.
//! It is moved to the entry only if evaluating it here, within [`FINISHING`],
//! shows that it returns. If not, it is still called where it was.

use super::program::FunctionBody;
use crate::parameter;
use std::collections::BTreeSet;

use super::budget::{Budget, FoldLimits};
use super::copy::{self, Scope};
use super::evaluate::Evaluator;
use super::{Atom, Expr, ExprId, FnId, Local, Program};

/// Lifts closed computations into constants. Then folds each constant the entry
/// reaches, leaves it to be inlined, or evaluates it in the entry and passes it
/// down.
pub(super) fn once(program: &mut Program) {
    let named = program.functions().len();
    super::lift::lift(program);
    let entry = program.entry();
    let reached = super::sweep::reached(program, entry).functions;
    let candidates = constants(program, entry, &reached);
    if candidates.is_empty() {
        return;
    }
    let left = fold(program, candidates);
    let mut hoisted = repeated(program, entry, &reached, &left);
    let mut remaining = FINISHING.work;
    hoisted.retain(|id| id.index() < named || finishes(program, *id, &mut remaining));
    loop {
        if hoisted.is_empty() {
            return;
        }
        let needs = needs(program, &hoisted);
        // Calls of a recognized definition may be replaced by the operation it
        // was recognized as, so its parameters must not change.
        let recognised = program.recognised();
        let blocked: BTreeSet<usize> = needs
            .iter()
            .enumerate()
            .filter(|&(at, _)| recognised.is_recognised(FnId::at(at)))
            .flat_map(|(_, needed)| needed.iter().copied())
            .collect();
        if blocked.is_empty() {
            pass_hoisted_results(program, entry, &hoisted, &needs);
            return;
        }
        hoisted = hoisted
            .into_iter()
            .enumerate()
            .filter(|(at, _)| !blocked.contains(at))
            .map(|(_, id)| id)
            .collect();
    }
}

/// Returns the constants that the entry reaches and that do some work. They are
/// pure, have no parameters, call something and aren't recursive.
///
/// A constant whose type has no values can never return. It is on a path the
/// program doesn't take, so it is left there.
fn constants(program: &mut Program, entry: FnId, reached: &[bool]) -> Vec<FnId> {
    let recognised = program.recognised().clone();
    let graph = program.graph();
    let pure = graph.pure(program, &recognised);
    let recursive = graph.recursive();
    graph
        .callees_first()
        .filter(|&id| {
            let function = program.function(id);
            id != entry
                && reached[id.index()]
                && pure[id.index()]
                && !recursive[id.index()]
                && !recognised.is_recognised(id)
                && program.params(id).is_empty()
                && !matches!(
                    super::type_shape(program, function.result),
                    super::TypeShape::Uninhabited
                )
                && function.body().is_some_and(|body| {
                    super::walk::within(program, body)
                        .any(|expr| matches!(program.expr(expr), Expr::Call(..)))
                })
        })
        .collect()
}

/// Replaces the body of each candidate with its value, if it can be evaluated
/// within the folding budget. Returns the other candidates.
///
/// Both lists have callees first.
fn fold(program: &mut Program, candidates: Vec<FnId>) -> Vec<FnId> {
    let mut budget = Budget::new(FoldLimits::default());
    let mut left = Vec::new();
    for id in candidates {
        let operations = program.recognised().operations.clone();
        let body = program.function(id).body().expect("a constant has a body");
        budget.begin_definition();
        let evaluator = Evaluator {
            program,
            operations: &operations,
        };
        let result = evaluator.body(body, Vec::new(), &mut budget);
        match result {
            Ok(constant) => {
                let value = program.intern_owned(&constant);
                let mut scope = Scope::at(0);
                let result = copy::push(program, &mut scope, Expr::Static(value));
                let body = copy::close(program, scope, result);
                program.replace_body(id, body);
            }
            Err(_) => left.push(id),
        }
    }
    left
}

/// The total budget for finding out which constants return, about half a
/// second. The values aren't kept, so their size is limited only by the work.
const FINISHING: FoldLimits = FoldLimits {
    work: 96_000_000,
    work_per_function: 96_000_000,
    max_bytes: usize::MAX,
    max_depth: 1024,
};

/// Returns whether the constant `id` can be evaluated with the `remaining`
/// work.
fn finishes(program: &Program, id: FnId, remaining: &mut u64) -> bool {
    let mut budget = Budget::new(FoldLimits {
        work: *remaining,
        ..FINISHING
    });
    let evaluator = Evaluator {
        program,
        operations: &program.recognition().operations,
    };
    let body = program.function(id).body().expect("a constant has a body");
    let result = evaluator.body(body, Vec::new(), &mut budget);
    *remaining = budget.remaining;
    result.is_ok()
}

/// Returns the constants that may be evaluated more than once. They have
/// several calls, or one call in a definition that may itself run more than
/// once.
fn repeated(program: &Program, entry: FnId, reached: &[bool], constants: &[FnId]) -> Vec<FnId> {
    let callers = callers(program, reached);
    let once = find_single_calls(program, entry, reached);
    constants
        .iter()
        .copied()
        .filter(|id| !callers[id.index()].is_empty() && !once[id.index()])
        .collect()
}

/// Lists the callers of each definition among those `reached`, with one entry
/// per call.
fn callers(program: &Program, reached: &[bool]) -> Vec<Vec<FnId>> {
    let mut callers: Vec<Vec<FnId>> = vec![Vec::new(); program.functions().len()];
    for (at, &reached) in reached.iter().enumerate() {
        let id = FnId::at(at);
        let Some(body) = program.function(id).body().filter(|_| reached) else {
            continue;
        };
        for expr in super::walk::within(program, body) {
            if let Expr::Call(callee, _) = program.expr(expr) {
                callers[callee.index()].push(id);
            }
        }
    }
    callers
}

/// Finds the definitions that run at most once: the entry, and any definition
/// whose only call is in another of them.
///
/// A body runs each of its calls at most once, because a loop is a definition
/// that calls itself.
pub(super) fn find_single_calls(program: &Program, entry: FnId, reached: &[bool]) -> Vec<bool> {
    let callers = callers(program, reached);
    let mut once = vec![false; callers.len()];
    once[entry.index()] = true;
    let mut changed = true;
    while changed {
        changed = false;
        for (at, callers) in callers.iter().enumerate() {
            if !once[at]
                && let [caller] = callers[..]
                && caller.index() != at
                && once[caller.index()]
            {
                once[at] = true;
                changed = true;
            }
        }
    }
    once
}

/// Finds the constants that each definition must be passed, as positions in
/// `hoisted`.
///
/// A definition needs the constants it calls and those its callees need. The
/// callees of a hoisted constant don't count, because the definition reads its
/// value instead of calling it. Definitions that the entry doesn't reach are
/// included, because their calls must also match the new signatures until they
/// are swept.
fn needs(program: &Program, hoisted: &[FnId]) -> Vec<BTreeSet<usize>> {
    let graph = program.graph();
    let mut needs = vec![BTreeSet::new(); graph.calls.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for (at, callees) in graph.calls.iter().enumerate() {
            let mut needed = needs[at].clone();
            for callee in callees {
                if let Some(place) = hoisted.iter().position(|id| id == callee) {
                    needed.insert(place);
                } else {
                    needed.extend(needs[callee.index()].iter().copied());
                }
            }
            if needed.len() != needs[at].len() {
                needs[at] = needed;
                changed = true;
            }
        }
    }
    needs
}

struct Hoist<'a> {
    entry: FnId,
    hoisted: &'a [FnId],
    needs: &'a [BTreeSet<usize>],
    original: Vec<usize>,
}

/// Evaluates the hoisted constants in the entry, and adds them as parameters to
/// every other definition that needs them.
fn pass_hoisted_results(
    program: &mut Program,
    entry: FnId,
    hoisted: &[FnId],
    needs: &[BTreeSet<usize>],
) {
    let hoist = Hoist {
        entry,
        hoisted,
        needs,
        original: (0..needs.len())
            .map(|at| program.params(FnId::at(at)).len())
            .collect(),
    };
    let rewritten: Vec<FnId> = (0..needs.len())
        .map(FnId::at)
        .filter(|&id| id == entry || !needs[id.index()].is_empty())
        .filter(|&id| program.function(id).body().is_some())
        .collect();
    // Extend every signature before rewriting any body. Nothing reads the
    // program in between, while the calls and signatures don't match.
    for &id in rewritten.iter().filter(|&&id| id != entry) {
        let extra: Vec<_> = needs[id.index()]
            .iter()
            .map(|&place| {
                let constant = program.function(hoisted[place]);
                (program.name(constant.name).to_owned(), constant.result)
            })
            .collect();
        let extra: Vec<_> = extra
            .iter()
            .map(|(name, ty)| parameter(name.as_str(), *ty))
            .collect();
        program.add_params(id, &extra);
    }
    let bodies = rewritten
        .into_iter()
        .map(|id| FunctionBody::new(id, hoist.body(program, id, entry)))
        .collect();
    program.replace_bodies(bodies);
}

impl Hoist<'_> {
    /// Rewrites the body of `id`. The entry first evaluates the constants it
    /// needs, and any other definition reads them from its new parameters.
    fn body(&self, program: &mut Program, id: FnId, entry: FnId) -> super::Body {
        let body = program
            .function(id)
            .body()
            .expect("a rewritten definition has a body");
        let params = self.original[id.index()];
        let locals: Vec<Atom> = (0..params).map(|at| Atom(Local::at(at))).collect();
        let mut values: Vec<Option<Atom>> = vec![None; self.hoisted.len()];
        let mut scope;
        if id == entry {
            scope = Scope::at(params);
            for place in self.order(id) {
                let args = self.needs[self.hoisted[place].index()]
                    .iter()
                    .map(|&needed| values[needed].expect("a constant after what it needs"));
                let args = program.terms.store_atoms(args);
                let call = Expr::Call(self.hoisted[place], args);
                values[place] = Some(copy::push(program, &mut scope, call));
            }
        } else {
            for (at, &place) in self.needs[id.index()].iter().enumerate() {
                values[place] = Some(Atom(Local::at(params + at)));
            }
            scope = Scope::at(params + self.needs[id.index()].len());
        }
        let mut edit = |program: &mut Program, _: &mut Scope, _: ExprId, expr: Expr| -> Expr {
            self.call(program, &values, expr)
        };
        let result = copy::into(program, body, locals, &mut scope, Some(&mut edit));
        copy::close(program, scope, result)
    }

    /// Rewrites a call. A call of a constant becomes a read of its value, and a
    /// call of a definition that needs constants also passes them.
    fn call(&self, program: &mut Program, values: &[Option<Atom>], expr: Expr) -> Expr {
        let Expr::Call(callee, args) = expr else {
            return expr;
        };
        if let Some(place) = self.hoisted.iter().position(|&id| id == callee) {
            return Expr::Atom(values[place].expect("a hoisted constant must be bound at its use"));
        }
        // The entry evaluates its own constants, so a call of it passes none.
        let needed = &self.needs[callee.index()];
        if needed.is_empty() || callee == self.entry {
            return expr;
        }
        let mut atoms = program.atoms(args).to_vec();
        atoms.extend(
            needed
                .iter()
                .map(|&place| values[place].expect("a constant passed on")),
        );
        Expr::Call(callee, program.terms.store_atoms(atoms.into_iter()))
    }

    /// Returns the constants that the entry `id` needs, each after the
    /// constants that it needs itself.
    fn order(&self, id: FnId) -> Vec<usize> {
        let mut order = Vec::new();
        let mut placed = vec![false; self.hoisted.len()];
        for &place in &self.needs[id.index()] {
            settle(place, self.hoisted, self.needs, &mut placed, &mut order);
        }
        order
    }
}

fn settle(
    place: usize,
    hoisted: &[FnId],
    needs: &[BTreeSet<usize>],
    placed: &mut [bool],
    order: &mut Vec<usize>,
) {
    if placed[place] {
        return;
    }
    placed[place] = true;
    for &needed in &needs[hoisted[place].index()] {
        settle(needed, hoisted, needs, placed, order);
    }
    order.push(place);
}
