//! A recursion that branches, written into itself where it calls itself.
//!
//! A walk down a tree makes a call for each child. Each call saves its
//! caller's registers, passes every argument and takes every result back,
//! often to do less than that itself. So the definition is written in place
//! of a recursive call whose result its caller goes on to use, and again in
//! place of the calls in that copy, as many whole levels as fit
//! [`MOST_UNFOLDED`]. With two calls a round, each level leaves half as many
//! calls to make.
//!
//! At least half of the calls left reach a leaf and return at once, to run a
//! match and an arm of a line or two:
//!
//! ```text
//! size(tree) = match tree              left = match l
//!   Leaf -> 1                            Leaf -> 1
//!   Node(l, r) ->                 =>     Node(_, _) -> size(l)
//!     left = size(l)
//! ```
//!
//! So each of them asks the callee's first match itself, and returns what a
//! short arm returns. Every other arm makes the call, which asks the match
//! again: a test more on the way down for a call fewer at each leaf.
//!
//! A definition counts where its recursion can branch: where it is called
//! back twice on one path, or from a loop. One that calls itself back once,
//! in each arm of a match or in one, reaches one leaf in its whole descent.
//! A tail call is a loop's next round, not a call, and stays as it is. So
//! does a walk that returns the type it takes apart, such as an insert into
//! a tree: each part goes to it whole, so that machine IR can update it in
//! place.
//!
//! What a copy saves is the call. A recursion on numbers does little else.
//! One on values held in memory reads them and counts their owners in every
//! copy, so it returns its leaves and no more, unless it is a loop that
//! calls itself back once a round, which is written there once. Two others
//! return their leaves and no more. One builds a tree, whose layout machine
//! IR finds from where its parts are made. The other enters another loop
//! each round, and a loop written in one place is worth more than the calls,
//! unless it costs little. A target with a 16-bit word has no room for
//! copies, so there every recursion returns its leaves and no more.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::target::Recursions;
use super::{
    Arm, Atom, Body, Expr, ExprId, FnId, Local, Program, Range, TypeId, TypeShape, type_shape,
};

/// The most a short arm may cost, as [`super::inline::cost`] counts.
const MOST_ARM: usize = 24;
/// The most bindings before the match, each evaluated again by the call.
const MOST_BEFORE: usize = 3;
/// The most a loop may cost to be called from each copy of what enters it.
const MOST_LOOP: usize = 48;
/// The most a recursion on numbers may cost with the copies of itself written
/// into it.
const MOST_UNFOLDED: usize = 2048;
/// The same of one that passes values held in memory.
const MOST_UNFOLDED_HELD: usize = 256;

/// Write each recursion into itself where it calls itself back, as many
/// levels deep as there is room for, and its short arms at the calls left.
pub(super) fn unfold(program: &mut Program) {
    rewrite(program, Recursions::Unfolded);
}

/// Write only the short arms of a recursion where it calls itself back.
pub(super) fn leaves(program: &mut Program) {
    rewrite(program, Recursions::Called);
}

fn rewrite(program: &mut Program, recursions: Recursions) {
    let recognised = program.recognised().clone();
    let graph = program.graph();
    let calls = Calls {
        recognised: &recognised,
        recursive: graph.recursive(),
        graph: &graph,
        recursions,
    };
    let mut changes = Vec::new();
    let mut unfolded_in = Vec::new();
    for cycle in &graph.rounds {
        let Some(unfolded) = Unfolded::of(program, &calls, cycle) else {
            continue;
        };
        for &within in cycle {
            if unfolded.sites.values().any(|site| site.within == within) {
                let levels = unfolded.levels(program, within);
                if levels > 0 {
                    unfolded_in.push(within);
                }
                if levels > 0 || !unfolded.shorts.is_empty() {
                    let body = unfolded.body(program, within, levels);
                    changes.push(FunctionBody::new(within, body));
                }
            }
        }
    }
    if !changes.is_empty() {
        program.replace_bodies(changes);
        program.redefined();
        // A copy meets what its caller knows of the arguments.
        super::normalize::resimplify(program, &unfolded_in);
    }
}

/// What the program calls, and what of that it has a rule for.
struct Calls<'a> {
    recognised: &'a Recognised,
    graph: &'a super::calls::Graph,
    recursive: Vec<bool>,
    recursions: Recursions,
}

impl Calls<'_> {
    /// The most that a definition of `cycle`, which calls itself back from
    /// this many `sites`, may cost with copies written into it.
    fn room(&self, program: &Program, cycle: &[FnId], sites: usize) -> usize {
        let is_held = cycle.iter().any(|&id| passes_held(program, id));
        let builds = (cycle.iter()).any(|&id| nests(program, program.function(id).result));
        let is_called = self.recursions == Recursions::Called;
        if is_called || builds || (is_held && sites > 1) || self.enters_loop(program, cycle) {
            0
        } else if is_held {
            MOST_UNFOLDED_HELD
        } else {
            MOST_UNFOLDED
        }
    }

    /// Whether `cycle` calls a loop outside it that is not a small one.
    ///
    /// A loop called from one place is written there, and knows where it
    /// starts and how far it goes. Another copy of the call ends that.
    fn enters_loop(&self, program: &Program, cycle: &[FnId]) -> bool {
        (cycle.iter().flat_map(|id| &self.graph.calls[id.index()])).any(|&id| {
            self.recursive[id.index()]
                && !cycle.contains(&id)
                && !self.recognised.is_recognised(id)
                && (program.function(id).body())
                    .is_some_and(|body| super::inline::cost(program, body) > MOST_LOOP)
        })
    }
}

/// A call whose result the definition it is `within` goes on to use.
#[derive(Clone, Copy)]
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

/// Whether `id` returns the type its first match takes apart.
fn rebuilds(program: &Program, id: FnId) -> bool {
    let function = program.function(id);
    let matched = function.body().map(|body| program.expr(body.tail));
    let Some(Expr::Match(_, arms)) = matched else {
        return false;
    };
    program.arms(arms).first().is_some_and(|arm| {
        let walked = program.ctor(arm.ctor).owner;
        is_held(program, walked) && holds(program, function.result, |ty| ty == walked)
    })
}

/// Whether a value of `ty` can hold another of its type deeper within, as a
/// tree does and a list of numbers does not.
fn nests(program: &Program, ty: TypeId) -> bool {
    let mut seen = HashSet::default();
    holds(program, ty, |ty| {
        !matches!(type_shape(program, ty), TypeShape::Natural { .. })
            && seen.insert(ty)
            && parts(program, ty).any(|part| holds(program, part, |held| held == ty))
    })
}

/// The types of the fields of `ty`, but for the rest of a sequence.
fn parts(program: &Program, ty: TypeId) -> impl Iterator<Item = TypeId> {
    let is_sequence = matches!(type_shape(program, ty), TypeShape::Sequence { .. });
    let fields = program
        .ctors(ty)
        .iter()
        .flat_map(|ctor| program.types_of(ctor.fields));
    fields
        .copied()
        .filter(move |&field| !(is_sequence && field == ty))
}

/// Whether `id` takes or returns a value held in memory.
fn passes_held(program: &Program, id: FnId) -> bool {
    let result = program.function(id).result;
    let mut passed = program.params(id).iter().chain([&result]);
    passed.any(|&ty| holds(program, ty, |ty| is_held(program, ty)))
}

/// Whether a value of `ty` can be held in memory of its own.
fn is_held(program: &Program, ty: TypeId) -> bool {
    matches!(
        type_shape(program, ty),
        TypeShape::Sequence { .. } | TypeShape::Spine { .. } | TypeShape::Sum
    )
}

/// Whether `ty`, or a type that a value of it can hold, is one `wanted`.
fn holds(program: &Program, ty: TypeId, mut wanted: impl FnMut(TypeId) -> bool) -> bool {
    let mut seen = HashSet::default();
    let mut waiting = vec![ty];
    while let Some(ty) = waiting.pop() {
        if wanted(ty) {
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

/// The calls `within` makes of any of `cycle` and goes on from.
fn calls_back(program: &Program, within: FnId, cycle: &[FnId]) -> Vec<Site> {
    let Some(body) = program.function(within).body() else {
        return Vec::new();
    };
    let last: HashSet<ExprId> = super::flow::tails(program, body).into_iter().collect();
    super::walk::within(program, body)
        .filter(|call| !last.contains(call))
        .filter_map(|call| match program.expr(call) {
            Expr::Call(called, _) if cycle.contains(&called) => Some(Site {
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

/// The calls of one cycle to write out, and what is written at those left.
struct Unfolded {
    sites: HashMap<ExprId, Site>,
    shorts: HashMap<FnId, Short>,
    /// The most a definition may cost with the copies written into it, and
    /// the most levels of them.
    room: usize,
    deepest: usize,
}

impl Unfolded {
    /// What to write of `cycle`, unless its recursion does not branch.
    fn of(program: &Program, calls: &Calls<'_>, cycle: &[FnId]) -> Option<Self> {
        let recognised = calls.recognised;
        let sites: Vec<Site> = (cycle.iter())
            .filter(|&&id| !recognised.is_recognised(id))
            .flat_map(|&within| calls_back(program, within, cycle))
            .filter(|site| !recognised.is_recognised(site.called))
            .collect();
        let sites: HashMap<_, _> = (sites.iter())
            .filter(|site| branches(program, &sites, site.called))
            .map(|site| (site.call, *site))
            .collect();
        if sites.is_empty() || cycle.iter().any(|&id| rebuilds(program, id)) {
            return None;
        }
        Some(Self {
            room: calls.room(program, cycle, sites.len()),
            deepest: if cycle.iter().any(|&id| passes_held(program, id)) {
                1
            } else {
                usize::MAX
            },
            shorts: (cycle.iter())
                .filter_map(|&id| Some((id, Short::of(program, recognised, cycle, id)?)))
                .collect(),
            sites,
        })
    }

    /// How many levels of calls there is room to write into `within`.
    fn levels(&self, program: &Program, within: FnId) -> usize {
        let mut cost = 0;
        let mut written = vec![within];
        for level in 0.. {
            let mut calls = Vec::new();
            for &id in &written {
                let body = program.function(id).body().expect("a body with calls");
                cost += super::inline::cost(program, body).max(1);
                if cost > self.room {
                    return usize::saturating_sub(level, 1);
                }
                let sites = self.sites.values().filter(|site| site.within == id);
                calls.extend(sites.map(|site| site.called));
            }
            if calls.is_empty() || level == self.deepest {
                return level;
            }
            written = calls;
        }
        unreachable!("each level costs something")
    }

    fn body(&self, program: &mut Program, within: FnId, levels: usize) -> Body {
        let body = program.function(within).body().expect("a body with calls");
        let params = program.params(within).len();
        let locals = (0..params).map(|at| Atom(Local::at(at))).collect();
        let mut edit = |program: &mut Program, scope: &mut Scope, id: ExprId, expr: Expr| {
            self.at_call(program, scope, id, expr, levels)
        };
        copy::body(program, body, locals, params, Some(&mut edit))
    }

    fn at_call(
        &self,
        program: &mut Program,
        scope: &mut Scope,
        id: ExprId,
        expr: Expr,
        levels: usize,
    ) -> Expr {
        let (Expr::Call(called, args), true) = (expr, self.sites.contains_key(&id)) else {
            return expr;
        };
        if let Some(levels) = levels.checked_sub(1) {
            let body = program.function(called).body().expect("a body with calls");
            let locals = program.atoms(args).to_vec();
            let mut edit = |program: &mut Program, scope: &mut Scope, id: ExprId, expr: Expr| {
                self.at_call(program, scope, id, expr, levels)
            };
            return Expr::Atom(copy::into(program, body, locals, scope, Some(&mut edit)));
        }
        let short = self.shorts.get(&called);
        short.map_or(expr, |short| short.at_call(program, scope, called, args))
    }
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
