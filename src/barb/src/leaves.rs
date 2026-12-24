//! The leaves of a recursion returned where it is called.
//!
//! A walk down a tree makes a call for each child, and at least half of
//! those calls reach a leaf and return at once. Each saves its caller's
//! registers, passes every argument and takes every result back, to run a
//! match and an arm of a line or two:
//!
//! ```text
//! size(tree) = match tree              left = match l
//!   Leaf -> 1                            Leaf -> 1
//!   Node(l, r) ->                 =>     Node(_, _) -> size(l)
//!     left = size(l)
//! ```
//!
//! So a recursive call whose result its caller goes on to use asks the
//! callee's first match itself, and returns what a short arm returns. Every
//! other arm makes the call, which asks the match again: a test more on the
//! way down for a call fewer at each leaf.
//!
//! A definition counts where its recursion can branch: where it is called
//! back twice on one path, or from a loop. One that calls itself back once,
//! in each arm of a match or in one, reaches one leaf in its whole descent. A tail call is a loop's next round, not a
//! call, and stays as it is. So does a walk that returns the type it takes
//! apart, such as an insert into a tree: each part goes to it whole, so that
//! machine IR can update it in place.

use std::collections::BTreeSet;

use rustc_hash::FxHashSet as HashSet;

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::{
    Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, Range, TypeId, TypeShape, type_shape,
};

/// The most a short arm may cost, as [`super::inline::cost`] counts.
const MOST_ARM: usize = 24;
/// The most bindings before the match, each evaluated again by the call.
const MOST_BEFORE: usize = 3;

/// Write the short arms of each recursion where it calls itself back.
pub(super) fn leaves(program: &mut Program) {
    let recognised = program.recognised().clone();
    let graph = super::calls::graph(program);
    let mut changes = Vec::new();
    for cycle in super::calls::rounds(&graph) {
        let shorts: Vec<(FnId, Short)> = cycle
            .iter()
            .filter(|&&id| !recognised.is_recognised(id))
            .filter_map(|&id| Some((id, Short::of(program, &recognised, &cycle, id)?)))
            .collect();
        if shorts.is_empty() {
            continue;
        }
        let sites: Vec<Site> = cycle
            .iter()
            .flat_map(|&within| calls_back(program, within, &shorts))
            .collect();
        for &within in &cycle {
            let asked: HashSet<ExprId> = sites
                .iter()
                .filter(|site| site.within == within && branches(program, &sites, site.called))
                .map(|site| site.call)
                .collect();
            if !asked.is_empty() {
                let body = answered(program, within, &asked, &shorts);
                changes.push(FunctionBody::new(within, body));
            }
        }
    }
    if !changes.is_empty() {
        program.replace_bodies(changes);
        program.redefined();
    }
}

/// A call whose result the definition it is `within` goes on to use.
struct Site {
    within: FnId,
    call: ExprId,
    called: FnId,
}

/// Whether one descent of `id` can reach more than one leaf: a round calls
/// it back twice, or a loop does each round.
fn branches(program: &Program, sites: &[Site], id: FnId) -> bool {
    let within: BTreeSet<FnId> = sites
        .iter()
        .filter(|site| site.called == id)
        .map(|site| site.within)
        .collect();
    let calls_back = |expr: ExprId| {
        sites
            .iter()
            .any(|site| site.call == expr && site.called == id)
    };
    let at_most = |&within: &FnId| {
        let body = program.function(within).body();
        body.map_or(0, |body| most_on_one_path(program, body, &calls_back))
    };
    within.iter().map(at_most).sum::<usize>() > 1
        || within.iter().any(|&id| calls_itself_last(program, id))
}

/// The most expressions `counted` that one evaluation of `body` reaches: a
/// match takes one of its arms.
fn most_on_one_path(program: &Program, body: Body, counted: &impl Fn(ExprId) -> bool) -> usize {
    let expressions = program.bindings(body.bindings).iter().chain([&body.tail]);
    expressions
        .map(|&expr| match program.expr(expr) {
            Expr::Match(_, arms) => {
                let arms = program.arms(arms).iter();
                arms.map(|arm| most_on_one_path(program, arm.body, counted))
                    .max()
                    .unwrap_or(0)
            }
            _ => usize::from(counted(expr)),
        })
        .sum()
}

/// The first match of a definition, and which of its arms are short.
struct Short {
    before: Vec<ExprId>,
    on: Atom,
    arms: Vec<(Arm, bool)>,
}

impl Short {
    fn of(program: &Program, recognised: &Recognised, cycle: &[FnId], id: FnId) -> Option<Self> {
        let body = program.function(id).body()?;
        let before = program.bindings(body.bindings);
        let evaluates_little = |&expr: &ExprId| match program.expr(expr) {
            Expr::Call(callee, _) => recognised.operations[callee.index()].is_some(),
            Expr::Match(..) => false,
            Expr::Atom(_) | Expr::Static(_) | Expr::Con(..) => true,
        };
        if before.len() > MOST_BEFORE || !before.iter().all(evaluates_little) {
            return None;
        }
        let Expr::Match(on, arms) = program.expr(body.tail) else {
            return None;
        };
        let walked = program.ctor(program.arms(arms).first()?.ctor).owner;
        if is_held(program, walked) && holds(program, program.function(id).result, walked) {
            return None;
        }
        let is_short = |arm: &Arm| {
            super::inline::cost(program, arm.body) <= MOST_ARM
                && !super::walk::within(program, arm.body).any(|expr| {
                    matches!(program.expr(expr), Expr::Call(callee, _) if cycle.contains(&callee))
                })
        };
        let arms: Vec<(Arm, bool)> = (program.arms(arms).iter())
            .map(|arm| (*arm, is_short(arm)))
            .collect();
        let short = arms.iter().filter(|(_, short)| *short).count();
        (short > 0 && short < arms.len()).then(|| Self {
            before: before.to_vec(),
            on,
            arms,
        })
    }
}

/// Whether a value of `ty` can be held in memory of its own.
fn is_held(program: &Program, ty: TypeId) -> bool {
    matches!(
        type_shape(program, ty),
        TypeShape::Sequence { .. } | TypeShape::Spine { .. } | TypeShape::Sum
    )
}

/// Whether a value of `ty` can hold one of `held`.
fn holds(program: &Program, ty: TypeId, held: TypeId) -> bool {
    let mut seen = HashSet::default();
    let mut waiting = vec![ty];
    while let Some(ty) = waiting.pop() {
        if ty == held {
            return true;
        }
        if seen.insert(ty) {
            waiting.extend(
                program
                    .ctors(ty)
                    .iter()
                    .flat_map(|ctor| program.types_of(ctor.fields)),
            );
        }
    }
    false
}

/// The calls `within` makes of any of `shorts` and goes on from.
fn calls_back(program: &Program, within: FnId, shorts: &[(FnId, Short)]) -> Vec<Site> {
    let Some(body) = program.function(within).body() else {
        return Vec::new();
    };
    let last = super::flow::tails(program, body);
    super::walk::within(program, body)
        .filter(|call| !last.contains(call))
        .filter_map(|call| match program.expr(call) {
            Expr::Call(called, _) if shorts.iter().any(|(id, _)| *id == called) => Some(Site {
                within,
                call,
                called,
            }),
            _ => None,
        })
        .collect()
}

/// Whether `id` has a round that ends by calling it again.
fn calls_itself_last(program: &Program, id: FnId) -> bool {
    program
        .function(id)
        .body()
        .is_some_and(|body| !super::flow::tail_calls(program, id, body).is_empty())
}

/// The body of `within` with the calls in `asked` asking the first match of
/// what they call themselves.
fn answered(
    program: &mut Program,
    within: FnId,
    asked: &HashSet<ExprId>,
    shorts: &[(FnId, Short)],
) -> Body {
    let body = program.function(within).body().expect("a body with calls");
    let params = program.params(within).len();
    let locals = (0..params).map(|at| Atom(Local::at(at))).collect();
    let mut edit = |program: &mut Program, scope: &mut Scope, id: ExprId, expr: Expr| match expr {
        Expr::Call(called, args) if asked.contains(&id) => {
            let (_, short) = shorts
                .iter()
                .find(|(id, _)| *id == called)
                .expect("a definition with a short arm");
            short.at_call(program, scope, called, args)
        }
        _ => expr,
    };
    copy::body(program, body, locals, params, Some(&mut edit))
}

impl Short {
    /// The match, written into `scope` for a call of `callee`.
    fn at_call(&self, program: &mut Program, scope: &mut Scope, called: FnId, args: Range) -> Expr {
        let mut locals = program.atoms(args).to_vec();
        for &before in &self.before {
            let value = copy::expr(program, before, &locals, scope, None);
            locals.push(value);
        }
        let arms: Vec<Arm> = self
            .arms
            .iter()
            .map(|&(arm, short)| {
                let fields = program.fields(arm.ctor).len();
                let level = scope.level + fields;
                let body = if short {
                    let mut locals = locals.clone();
                    locals.extend((scope.level..level).map(|at| Atom(Local::at(at))));
                    copy::body(program, arm.body, locals, level, None)
                } else {
                    let mut scope = Scope::at(level);
                    let result = copy::push(program, &mut scope, Expr::Call(called, args));
                    copy::close(program, scope, result)
                };
                Arm { body, ..arm }
            })
            .collect();
        let arms = program.terms.store_arms(&arms);
        Expr::Match(locals[self.on.0.index()], arms)
    }
}
