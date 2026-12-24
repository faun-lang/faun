//! Constants, worked out once.
//!
//! A definition taking nothing is a constant: whatever calls it, it answers
//! the same. Called as a definition it is worked out again at every call,
//! and one named inside a walk, as a lookup table is, is built again every
//! round. So each constant that does any work is settled here, before
//! inlining can copy it into the walks that name it:
//!
//! - **Folded,** where it can be worked out now within the folding budget:
//!   its body becomes the value, and a tier below lays it out before the
//!   program runs, as it does a literal.
//! - **Left alone,** where it runs at most once anyway: named at one call,
//!   in a definition itself made at most once, so in no walk. Inlining may
//!   then copy it where it is read and fuse it with what reads it, as
//!   `List.range(n).map(f).sum()` is fused.
//! - **Handed down** otherwise. The entry works it out once, before what
//!   reads it, and every definition reaching a call of it takes it as one
//!   more parameter, reading that where it called the constant:
//!
//! ```text
//! k = table(..)                   main(h) = k = table(..); .. step(k, x) ..
//! step(x) = .. k() .. step(x')    step(x, k) = .. k .. step(x', k)
//! main(h) = .. step(x) ..
//! ```
//!
//! A parameter passed on as it came is borrowed: the entry holds the
//! constant, and every round reads it without counting it. Nothing is held
//! in a static place, so nothing needs marking as never freed or never
//! written: the count does what it does for any value, a write in place
//! copying it while anything else still holds it, and the last claim
//! freeing it once nothing still running can read it.
//!
//! The entry binds each constant before the body it had, and cleanup then
//! moves the binding into the one arm that reads it, where only one does.
//! A constant only some paths read may still be worked out on a path that
//! does not: that is the price of working it out once, as in a strict
//! language's top-level bindings. It is pure, so it does nothing else; one
//! that would not come back hangs the program before the work that read it.
//!
//! Only a definition the source names may hang a program so. A computation
//! lifted out of a body may stand in a branch never taken, so it is handed
//! down only where working it out here, within [`FINISHING`], shows that it
//! comes back. Any other is called where it stood.

use super::program::FunctionBody;
use crate::parameter;
use std::collections::BTreeSet;

use super::budget::{Budget, FoldLimits};
use super::copy::{self, Scope};
use super::evaluate::Evaluator;
use super::{Atom, Expr, ExprId, FnId, Local, Program};

/// Lift closed computations into constants, then settle every constant the
/// entry reaches: fold it, leave it to be inlined where it runs once, or
/// work it out in the entry and hand it down.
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
        // A definition answered as what it was recognized as, rather than
        // by its body, keeps the signature it was recognized by.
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

/// The constants the entry reaches that do some work: pure definitions
/// taking nothing, calling something, and not reaching themselves. One
/// answering a type no value has never answers at all, and stands where
/// the program cannot go, so it is left there.
fn constants(program: &mut Program, entry: FnId, reached: &[bool]) -> Vec<FnId> {
    let recognised = program.recognised().clone();
    let graph = super::calls::Graph::new(program);
    let pure = graph.pure(&recognised);
    let recursive = graph.recursive();
    graph
        .callees_first()
        .into_iter()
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

/// Work out each of `candidates` that can be within the folding budget,
/// callees first, making its body the value; the rest, in the same order.
fn fold(program: &mut Program, candidates: Vec<FnId>) -> Vec<FnId> {
    let limits = FoldLimits::default();
    let mut remaining = limits.work;
    let mut left = Vec::new();
    for id in candidates {
        let operations = program.recognised().operations.clone();
        let body = program.function(id).body().expect("a constant has a body");
        let allowance = remaining.min(limits.work_per_function);
        let mut budget = Budget::new(FoldLimits {
            work: allowance,
            ..limits
        });
        let evaluator = Evaluator {
            program,
            operations: &operations,
        };
        let result = evaluator.body(body, Vec::new(), &mut budget);
        remaining -= allowance - budget.remaining;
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

/// What finding out which constants come back may take in all, about half a
/// second. Their values are not kept, so only the work bounds their size.
const FINISHING: FoldLimits = FoldLimits {
    work: 96_000_000,
    work_per_function: 96_000_000,
    max_bytes: usize::MAX,
    max_depth: 1024,
};

/// Whether the constant `id` is known to come back, found by working it out
/// with what is left of `remaining`.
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

/// Which of `constants` may be evaluated more than once: named at more
/// than one call, or at one in a definition that may itself be made more
/// than once.
fn repeated(program: &Program, entry: FnId, reached: &[bool], constants: &[FnId]) -> Vec<FnId> {
    let callers = callers(program, reached);
    let once = find_single_calls(program, entry, reached);
    constants
        .iter()
        .copied()
        .filter(|id| !callers[id.index()].is_empty() && !once[id.index()])
        .collect()
}

/// Each definition's callers among those `reached`, one entry per call.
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

/// Which definitions are made at most once, by definition. One is where it
/// is the entry, or is called at one place only, by one made at most once;
/// a body runs each of its calls at most once, since a walk is a definition
/// calling itself.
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

/// For each definition, which of `hoisted` (by place) it must be passed:
/// those it calls, and those what it calls must be passed, but for a
/// constant passed down, which the definition reads rather than calls.
/// Definitions the entry does not reach count too: every call of one given
/// parameters must pass them, wherever it is, until the sweep.
fn needs(program: &Program, hoisted: &[FnId]) -> Vec<BTreeSet<usize>> {
    let calls = super::calls::graph(program);
    let mut needs = vec![BTreeSet::new(); calls.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for (at, callees) in calls.iter().enumerate() {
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

/// What handing constants down needs to know: which constants, which each
/// definition needs, and how many parameters each took before.
struct Hoist<'a> {
    entry: FnId,
    hoisted: &'a [FnId],
    needs: &'a [BTreeSet<usize>],
    original: Vec<usize>,
}

/// Work out in the entry each of `hoisted` it needs, each after those it
/// needs itself, and give every other definition needing some those as
/// parameters, reading them where it called them and passing them on where
/// it calls another needing them.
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
    // Every definition needing one is given its parameters before any body
    // is rewritten, so nothing is read in between.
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
    /// `id`'s body, rewritten: in the entry, evaluating first each
    /// constant it needs; elsewhere, reading each from its parameters.
    fn body(&self, program: &mut Program, id: FnId, entry: FnId) -> super::Body {
        let body = program
            .function(id)
            .body()
            .expect("a rewritten definition has a body");
        let params = self.original[id.index()];
        let locals: Vec<Atom> = (0..params).map(|at| Atom(Local::at(at))).collect();
        // Where each constant this definition needs is held.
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

    /// What `expr` becomes where each constant is `values`: a constant read
    /// rather than called, and a definition needing some passed them.
    fn call(&self, program: &mut Program, values: &[Option<Atom>], expr: Expr) -> Expr {
        let Expr::Call(callee, args) = expr else {
            return expr;
        };
        if let Some(place) = self.hoisted.iter().position(|&id| id == callee) {
            return Expr::Atom(values[place].expect("a hoisted constant must be bound at its use"));
        }
        // The entry works its constants out itself, whoever calls it.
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

    /// The constants the entry `id` needs, each after those it needs.
    fn order(&self, id: FnId) -> Vec<usize> {
        let mut order = Vec::new();
        let mut placed = vec![false; self.hoisted.len()];
        for &place in &self.needs[id.index()] {
            settle(place, self.hoisted, self.needs, &mut placed, &mut order);
        }
        order
    }
}

/// Place `place` in `order` after every constant it needs.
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
