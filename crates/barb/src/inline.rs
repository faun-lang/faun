//! Helper-expansion policy and budgets, separate from structural rebuilding.

use super::{
    Arm, Atom, Body, Bounds, ConstantView, Expr, ExprId, FnId, Local, Operation, Program, copy,
    walk,
};
use super::{Assumed, facts::Recognised};
use rustc_hash::FxHashMap as HashMap;

/// Copied arena entries, rather than call count, bound helper expansion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct InlineLimits {
    pub(crate) max_callee: usize,
    pub(crate) per_function: usize,
    pub(crate) total: usize,
    pub(crate) max_depth: usize,
    /// A definition costing no more than this is copied wherever it is
    /// called, whatever its caller has spent: a word's arithmetic, a line
    /// in the standard library, is cheaper copied than called.
    pub(crate) small_callee: usize,
}

impl Default for InlineLimits {
    fn default() -> Self {
        Self {
            max_callee: 256,
            per_function: 4096,
            total: 1_048_576,
            max_depth: 32,
            small_callee: 24,
        }
    }
}

impl InlineLimits {
    /// Large programs can spend the global budget early, leaving later
    /// callers without room even for small helpers. Limit each expansion
    /// when the average allowance falls below two full-size helpers.
    pub(super) fn for_program(program: &Program) -> Self {
        let mut limits = Self::default();
        if program.functions().len() > limits.total / (2 * limits.max_callee) {
            limits.max_callee = 64;
        }
        limits
    }
}

/// Only expanding rewrites need call-graph analysis, copy costs and budgets.
pub(super) struct Inlining {
    /// Calls that break cycles unless the caller can bound the recursion.
    breakers: Vec<bool>,
    moved: Vec<Move>,
    costs: Vec<usize>,
    limits: InlineLimits,
    function_left: usize,
    total_left: usize,
    /// The callees that enter a loop, where one is to be moved but never
    /// copied.
    enter_loops: Vec<bool>,
}

impl Inlining {
    pub(super) fn new(program: &Program, limits: InlineLimits) -> Option<Self> {
        if limits.total == 0
            || limits.per_function == 0
            || limits.max_callee == 0
            || limits.max_depth == 0
        {
            return None;
        }
        let calls = super::calls::graph(program);
        let breakers = super::calls::breakers(&calls);
        Some(Self {
            moved: moved(program, &calls, &breakers),
            breakers,
            costs: program
                .functions()
                .iter()
                .map(|f| f.body().map_or(0, |body| cost(program, body)))
                .collect(),
            limits,
            function_left: 0,
            total_left: limits.total,
            enter_loops: vec![false; program.functions().len()],
        })
    }

    /// The policy for giving loops their helpers once the program is
    /// simplified and cleaned, so that a helper is priced by its body as it
    /// stands by then. One that enters a loop is not copied: see
    /// [`Self::loops`].
    pub(super) fn for_loops(
        program: &Program,
        limits: InlineLimits,
        recognised: &Recognised,
    ) -> Option<Self> {
        let mut inlining = Self::new(program, limits)?;
        let breakers = &inlining.breakers;
        let enters = |(at, called): (usize, &Vec<FnId>)| {
            called.iter().any(|loops| {
                loops.index() != at && breakers[loops.index()] && !recognised.is_recognised(*loops)
            })
        };
        let enter_loops = super::calls::graph(program)
            .iter()
            .enumerate()
            .map(enters)
            .collect();
        inlining.enter_loops = enter_loops;
        Some(inlining)
    }

    /// The loops that call a helper nothing else calls, or one small enough
    /// to copy.
    ///
    /// The first pass prices a definition before anything in it is folded,
    /// and charges its caller for everything copied inside the copy. A
    /// float numeral is then the conversion of its digits, most of a
    /// caller's allowance, and a word's sum is its wrapper. So a loop can
    /// spend its allowance before it reaches its helpers, and a helper that
    /// simplifies to a few operations stays a call the loop makes every
    /// round. Priced as it now stands, a helper costs what a copy adds.
    ///
    /// Only a definition lowered as a loop takes a copy, and only one that
    /// enters no other. A recursion that uses its own result makes a call
    /// each step whatever is copied into it, and a loop around another
    /// spends its rounds in the inner one, so a copy beside that saves one
    /// call a round for the whole size of the copy.
    ///
    /// A helper that calls itself, or is recognized as an operation, is
    /// never copied, and neither is one that enters a loop. Such a helper
    /// is the loop's one caller and tells it where it starts and how far it
    /// goes; copied to two places, the loop has two callers and learns from
    /// neither.
    pub(super) fn loops(&self, program: &Program, recognised: &Recognised) -> Vec<FnId> {
        let copied = |called: &FnId| {
            !self.breakers[called.index()]
                && !self.enter_loops[called.index()]
                && !recognised.is_recognised(*called)
                && program.function(*called).body().is_some()
                && self.costs[called.index()] <= self.limits.max_callee
        };
        let moved = |called: &FnId| {
            matches!(self.moved[called.index()], Move::IntoLoop)
                && self.costs[called.index()] <= self.limits.per_function
        };
        super::calls::graph(program)
            .iter()
            .enumerate()
            .map(|(at, called)| (FnId::at(at), called))
            .filter(|&(id, called)| {
                called.iter().any(moved)
                    || (called.iter().any(copied)
                        && !recognised.is_recognised(id)
                        && super::flow::tail_recursive(program, id)
                        && !self.enter_loops[id.index()])
            })
            .map(|(id, _)| id)
            .collect()
    }

    pub(super) const fn begin_function(&mut self) {
        self.function_left = self.limits.per_function;
    }

    pub(super) fn breaks_cycle(&self, called: FnId) -> bool {
        self.breakers[called.index()]
    }

    /// A permitted expansion, charged before the rewriter copies its body.
    /// The caller protects recognized definitions and checks cycles.
    pub(super) fn callee(&mut self, program: &Program, called: FnId, depth: usize) -> Option<Body> {
        let movement = &mut self.moved[called.index()];
        let copied = matches!(movement, Move::No);
        if depth >= self.limits.max_depth || (copied && self.enter_loops[called.index()]) {
            return None;
        }
        if matches!(movement, Move::Cycle) {
            *movement = Move::No;
            return program.function(called).body();
        }
        let cost = self.costs[called.index()];
        if (cost > self.limits.max_callee && copied)
            || (cost > self.function_left
                && cost > self.limits.small_callee + field_allowance(program, called))
            || cost > self.total_left
        {
            return None;
        }
        let body = program.function(called).body()?;
        *movement = Move::No;
        self.function_left = self.function_left.saturating_sub(cost);
        self.total_left -= cost;
        Some(body)
    }
}

enum Move {
    No,
    /// A helper used once inside a loop can see the loop's counter bounds
    /// there. Moving it does not duplicate code, so charge the caller and
    /// program budgets but waive the per-copy limit.
    IntoLoop,
    /// The helper calls its caller back. Join the cycle regardless of cost.
    Cycle,
}

fn moved(program: &Program, calls: &[Vec<FnId>], breakers: &[bool]) -> Vec<Move> {
    let mut sites = vec![0usize; calls.len()];
    let mut caller = vec![None; calls.len()];
    for (at, called) in calls.iter().enumerate() {
        for callee in called {
            sites[callee.index()] += 1;
            caller[callee.index()] = Some(FnId::at(at));
        }
    }
    (0..calls.len())
        .map(|at| {
            let Some(from) = caller[at] else {
                return Move::No;
            };
            if sites[at] != 1 || breakers[at] || !breakers[from.index()] {
                Move::No
            } else if reaches(calls, FnId::at(at), from) {
                Move::Cycle
            } else if program.params(FnId::at(at)).is_empty() {
                Move::No
            } else {
                Move::IntoLoop
            }
        })
        .collect()
}

/// Whether a call from `from`, through any number of calls, reaches `to`.
fn reaches(calls: &[Vec<FnId>], from: FnId, to: FnId) -> bool {
    let mut seen = vec![false; calls.len()];
    let mut pending = vec![from];
    while let Some(at) = pending.pop() {
        for &callee in &calls[at.index()] {
            if callee == to {
                return true;
            }
            if !seen[callee.index()] {
                seen[callee.index()] = true;
                pending.push(callee);
            }
        }
    }
    false
}

// Count expressions, bindings, argument slots and arms which copying a body
// can allocate. Nested expansions pay separately; aliases may cost less than
// this conservative estimate. This walk does not recurse on the Rust stack.
pub(super) fn cost(program: &Program, body: Body) -> usize {
    let mut pending = vec![body];
    let mut cost = 0usize;
    while let Some(body) = pending.pop() {
        cost = cost.saturating_add(program.bindings(body.bindings).len());
        // One possible alias tail is manufactured for each copied body.
        cost = cost.saturating_add(1);
        for &id in program
            .bindings(body.bindings)
            .iter()
            .chain(std::iter::once(&body.tail))
        {
            cost = cost.saturating_add(1);
            match program.expr(id) {
                Expr::Con(_, args) | Expr::Call(_, args) => cost = cost.saturating_add(args.len()),
                Expr::Match(_, arms) => {
                    cost = cost.saturating_add(arms.len());
                    pending.extend(program.arms(arms).iter().map(|a| a.body));
                }
                Expr::Atom(_) | Expr::Static(..) => {}
            }
        }
    }
    cost
}

/// Combining products can cost more in argument and result transfers
/// than in computation. A single wide parameter is often a static record
/// of settings. Give credit when at least two products cross the call.
fn field_allowance(program: &Program, called: FnId) -> usize {
    let extra = |ty| match super::type_shape(program, ty) {
        super::TypeShape::Product { constructor } => {
            program.fields(constructor).len().saturating_sub(1)
        }
        _ => 0,
    };
    let mut fields = program
        .params(called)
        .iter()
        .copied()
        .chain([program.function(called).result])
        .map(extra)
        .filter(|&n| n > 0);
    let (Some(first), Some(second)) = (fields.next(), fields.next()) else {
        return 0;
    };
    // A binding, expression and operand per extra field.
    3 * (first + second + fields.sum::<usize>())
}

/// A definition that only chooses between two arms. A large one can have a
/// small arm. The range at one call can decide which arm runs even when the
/// join of all calls cannot.
struct Guard {
    test: Operation,
    inputs: [Atom; 2],
    constants: Vec<Bounds>,
    arms: [Arm; 2],
    costs: [Option<usize>; 2],
}

impl Guard {
    fn of(p: &Program, recognised: &Recognised, id: FnId) -> Option<Self> {
        let body = p.function(id).body()?;
        let (comparison, prefix) = p.bindings(body.bindings).split_last()?;
        let Expr::Call(cmp, args) = p.expr(*comparison) else {
            return None;
        };
        let test @ (Operation::LessThan { .. } | Operation::Equals { .. }) =
            recognised.operations[cmp.index()]?
        else {
            return None;
        };
        let Expr::Match(on, arms) = p.expr(body.tail) else {
            return None;
        };
        if on.0.index() != p.params(id).len() + prefix.len() {
            return None;
        }
        // Only constants can precede the comparison. Its chosen arm may
        // still read them or the comparison result.
        let constants = prefix
            .iter()
            .map(|&id| constant_bound(p, id))
            .collect::<Option<Vec<_>>>()?;
        let arms: [Arm; 2] = p.arms(arms).try_into().ok()?;
        let costs = arms.map(|arm| {
            if walk::within(p, arm.body).any(|e| matches!(p.expr(e), Expr::Match(..))) {
                return None;
            }
            Some(cost(p, arm.body).saturating_add(2 * (prefix.len() + 2)))
        });
        Some(Self {
            test,
            inputs: p.atoms(args).try_into().ok()?,
            constants,
            arms,
            costs,
        })
    }

    fn selected(&self, args: &[Bounds]) -> Option<usize> {
        let range = |a: Atom| args.iter().chain(&self.constants).nth(a.0.index()).copied();
        let [Some(a), Some(b)] = self.inputs.map(range) else {
            return None;
        };
        let below = a.high.is_some_and(|hi| hi < b.low);
        let ctor = match self.test {
            Operation::LessThan { yes, .. } if below => yes,
            Operation::LessThan { no, .. } if b.high.is_some_and(|hi| hi <= a.low) => no,
            Operation::Equals { no, .. } if below || b.high.is_some_and(|hi| hi < a.low) => no,
            Operation::Equals { yes, .. } if a == b && a.high == Some(a.low) => yes,
            _ => return None,
        };
        self.arms.iter().position(|arm| arm.ctor == ctor)
    }
}

/// What a call of a guarded definition becomes.
#[derive(Clone, Copy)]
enum Expansion {
    /// The arm its arguments decide on.
    Decided(Arm),
    /// The test, with this arm in place and the call in the other: a call is
    /// then only for the work that is worth one.
    Tested(Arm),
}

fn constant_bound(p: &Program, id: ExprId) -> Option<Bounds> {
    let Expr::Static(value) = p.expr(id) else {
        return None;
    };
    let ConstantView::Natural(n) = p.constant(value).view() else {
        return None;
    };
    Some(Bounds::at(n.try_u64().ok()?))
}

fn expansion(
    p: &Program,
    ranges: &[Vec<Bounds>],
    guards: &HashMap<FnId, Guard>,
    site: ExprId,
    small: usize,
) -> Option<(Expansion, usize)> {
    let Expr::Call(f, _) = p.expr(site) else {
        return None;
    };
    let guard = guards.get(&f)?;
    let args = ranges.get(site.index())?;
    if args.len() != p.params(f).len() {
        return None;
    }
    if let Some(at) = guard.selected(args) {
        return Some((Expansion::Decided(guard.arms[at]), guard.costs[at]?));
    }
    let (at, cost) = match guard.costs {
        [Some(cost), None] => (0, cost),
        [None, Some(cost)] => (1, cost),
        _ => return None,
    };
    // The test, the branch and the call beside the arm.
    let cost = cost + 4 + args.len();
    (cost <= small).then_some((Expansion::Tested(guard.arms[at]), cost))
}

/// Inline only the selected straight-line arm, or a small one behind its
/// test. Leave recursive functions intact for lowering to loops and for
/// whole-function recognition.
pub(super) fn bounded(p: &mut Program, assumed: &Assumed) {
    let recognised = p.recognised().clone();
    let Some((guards, callers)) = candidates(p, &recognised) else {
        return;
    };
    let ranges = super::ranges::for_inlining(p, &recognised, assumed, &callers);
    rewrite_calls(p, &recognised, &ranges, &guards, &callers);
}

fn rewrite_calls(
    p: &mut Program,
    recognised: &Recognised,
    ranges: &[Vec<Bounds>],
    guards: &HashMap<FnId, Guard>,
    callers: &[usize],
) {
    let limits = InlineLimits::for_program(p);
    let mut changes = vec![];
    let mut total = limits.total;
    for id in callers.iter().copied().map(FnId::at) {
        let Some(body) = p
            .function(id)
            .body()
            .filter(|_| !recognised.is_recognised(id))
        else {
            continue;
        };
        let mut left = limits.per_function.min(total);
        let sites: HashMap<_, _> = walk::within(p, body)
            .filter_map(|site| {
                let (expansion, size) = expansion(p, ranges, guards, site, limits.small_callee)?;
                if size > limits.max_callee.min(left) {
                    return None;
                }
                left -= size;
                total -= size;
                Some((site, expansion))
            })
            .collect();
        if !sites.is_empty() {
            let new = expand(p, id, body, &sites);
            changes.push(super::program::FunctionBody::new(id, new));
        }
    }
    if !changes.is_empty() {
        p.replace_bodies(changes);
        p.redefined();
    }
}

fn candidates(p: &Program, recognised: &Recognised) -> Option<(HashMap<FnId, Guard>, Vec<usize>)> {
    let mut guards: HashMap<_, _> = (0..p.functions().len())
        .map(FnId::at)
        .filter_map(|id| Some((id, Guard::of(p, recognised, id)?)))
        .collect();
    if guards.is_empty() {
        return None;
    }
    let graph = super::calls::graph(p);
    let recursive = super::calls::recursive_in(&graph);
    guards.retain(|id, _| !recursive[id.index()]);
    if guards.is_empty() {
        return None;
    }
    let callers: Vec<_> = graph
        .iter()
        .enumerate()
        .filter(|(_, calls)| calls.iter().any(|f| guards.contains_key(f)))
        .map(|(at, _)| at)
        .collect();
    Some((guards, callers))
}

/// A copy of `arm` over `locals`, or the `call` without them.
fn copied_or(
    p: &mut Program,
    arm: Body,
    locals: Option<&Vec<Atom>>,
    call: Expr,
    level: usize,
) -> Body {
    let mut inner = copy::Scope::at(level);
    let answer = match locals {
        Some(locals) => copy::into(p, arm, locals.clone(), &mut inner, None),
        None => copy::push(p, &mut inner, call),
    };
    copy::close(p, inner, answer)
}

fn expand(p: &mut Program, id: FnId, body: Body, sites: &HashMap<ExprId, Expansion>) -> Body {
    let n = p.params(id).len();
    let locals = (0..n).map(|i| Atom(Local::at(i))).collect();
    copy::body(
        p,
        body,
        locals,
        n,
        Some(&mut |p, scope, site, expr| {
            let (Some(&expansion), Expr::Call(f, args)) = (sites.get(&site), expr) else {
                return expr;
            };
            let mut locals = p.atoms(args).to_vec();
            let callee = p.function(f).body().expect("a guarded definition");
            let (&test, prefix) = p.bindings(callee.bindings).split_last().expect("a test");
            for id in prefix.to_vec() {
                locals.push(copy::push(p, scope, p.expr(id)));
            }
            match expansion {
                Expansion::Decided(arm) => {
                    let answer = Expr::Con(arm.ctor, super::Range::default());
                    locals.push(copy::push(p, scope, answer));
                    Expr::Atom(copy::into(p, arm.body, locals, scope, None))
                }
                Expansion::Tested(small) => {
                    let tested = copy::expr(p, test, &locals, scope, None);
                    locals.push(tested);
                    let Expr::Match(_, arms) = p.expr(callee.tail) else {
                        unreachable!("a guarded definition chooses between two arms");
                    };
                    let mut arms = p.arms(arms).to_vec();
                    for arm in &mut arms {
                        let copied = (arm.ctor == small.ctor).then_some(&locals);
                        arm.body = copied_or(p, arm.body, copied, expr, scope.level);
                    }
                    Expr::Match(tested, p.terms.store_arms(&arms))
                }
            }
        }),
    )
}
