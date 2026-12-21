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
    /// Where set, the only callees expanded, whatever their caller has
    /// spent: see [`matched_callees`].
    only: Option<Vec<bool>>,
    /// The callees that stay calls whatever they cost.
    kept: Vec<bool>,
}

/// Whether fusion may still read a producer's body.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Fusion {
    Pending,
    Done,
}

impl Inlining {
    pub(super) fn new(program: &Program, limits: InlineLimits) -> Option<Self> {
        Self::at(program, limits, Fusion::Pending)
    }

    pub(super) fn at(program: &Program, limits: InlineLimits, fusion: Fusion) -> Option<Self> {
        if limits.total == 0
            || limits.per_function == 0
            || limits.max_callee == 0
            || limits.max_depth == 0
        {
            return None;
        }
        let calls = super::calls::graph(program);
        let breakers = super::calls::breakers_in(&calls);
        Some(Self {
            moved: moved(program, &calls, &breakers, fusion),
            breakers,
            costs: program
                .functions()
                .iter()
                .map(|f| f.body().map_or(0, |body| cost(program, body)))
                .collect(),
            limits,
            function_left: 0,
            total_left: limits.total,
            only: None,
            kept: vec![false; program.functions().len()],
        })
    }

    /// The policy for copying helpers into loops once the program is
    /// simplified and cleaned. A helper is priced by its body as it stands
    /// by then, and none is moved: [`Self::loop_callers`] has done that.
    /// What enters a loop of its own stays a call: see
    /// [`Self::helper_loops`].
    pub(super) fn for_helpers(
        program: &Program,
        limits: InlineLimits,
        recognised: &Recognised,
    ) -> Option<Self> {
        let mut inlining = Self::at(program, limits, Fusion::Done)?;
        for movement in &mut inlining.moved {
            *movement = Move::No;
        }
        let breakers = &inlining.breakers;
        let enters = |(at, called): (usize, &Vec<FnId>)| {
            called.iter().any(|loops| {
                loops.index() != at && breakers[loops.index()] && !recognised.is_recognised(*loops)
            })
        };
        let kept = super::calls::graph(program)
            .iter()
            .enumerate()
            .map(enters)
            .collect();
        inlining.kept = kept;
        Some(inlining)
    }

    /// The loops that call a helper small enough to copy.
    ///
    /// The first pass prices a definition before anything in it is folded,
    /// and charges its caller for everything copied inside the copy. A
    /// float numeral is then the conversion of its digits, most of a
    /// caller's allowance, and a word's sum is its wrapper. So a loop can
    /// spend its allowance before it reaches its helpers, and a helper that
    /// simplifies to a few operations stays a call the loop makes every
    /// round. Priced as it now stands, a helper costs what a copy adds.
    ///
    /// Only a definition lowered as a loop counts, and only one that enters
    /// no other. A recursion that uses its own result makes a call each
    /// step whatever is copied into it, and a loop around another spends
    /// its rounds in the inner one, so a copy beside that saves one call a
    /// round for the whole size of the copy.
    ///
    /// A helper that calls itself, or is recognized as an operation, is
    /// never copied, and neither is one that enters a loop. Such a helper
    /// is the loop's one caller and tells it where it starts and how far it
    /// goes; copied to two places, the loop has two callers and learns from
    /// neither.
    pub(super) fn helper_loops(&self, program: &Program, recognised: &Recognised) -> Vec<FnId> {
        let helper = |called: &FnId| {
            !self.breakers[called.index()]
                && !self.kept[called.index()]
                && !recognised.is_recognised(*called)
                && program.function(*called).body().is_some()
                && self.costs[called.index()] <= self.limits.max_callee
        };
        super::calls::graph(program)
            .iter()
            .enumerate()
            .filter(|(at, called)| !self.kept[*at] && called.iter().any(helper))
            .map(|(at, _)| FnId::at(at))
            .filter(|&id| !recognised.is_recognised(id) && super::flow::tail_recursive(program, id))
            .collect()
    }

    /// Expand only the callees `only` marks.
    pub(super) fn restricted(mut self, only: Vec<bool>) -> Self {
        self.only = Some(only);
        self
    }

    /// The loops each taking a helper called nowhere else.
    pub(super) fn loop_callers(&self) -> Vec<FnId> {
        let mut callers = Vec::new();
        for (movement, &cost) in self.moved.iter().zip(&self.costs) {
            if let Move::IntoLoop(from) = movement
                && cost <= self.limits.per_function
            {
                callers.push(*from);
            }
        }
        callers.sort_unstable_by_key(|id| id.index());
        callers.dedup();
        callers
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
        if depth >= self.limits.max_depth || self.kept[called.index()] {
            return None;
        }
        let movement = &mut self.moved[called.index()];
        if matches!(movement, Move::Cycle) {
            *movement = Move::No;
            return program.function(called).body();
        }
        let cost = self.costs[called.index()];
        if let Some(only) = &self.only {
            if !only[called.index()] || cost > self.total_left {
                return None;
            }
            self.total_left -= cost;
            return program.function(called).body();
        }
        if (cost > self.limits.max_callee && matches!(movement, Move::No))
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
    IntoLoop(FnId),
    /// The helper calls its caller back. Join the cycle regardless of cost.
    Cycle,
}

fn moved(program: &Program, calls: &[Vec<FnId>], breakers: &[bool], fusion: Fusion) -> Vec<Move> {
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
            } else if !program.params(FnId::at(at)).is_empty()
                && (fusion == Fusion::Done
                    || !matches!(
                        super::type_shape(program, program.function(from).result),
                        super::TypeShape::Sequence { .. }
                    ))
            {
                // Preserve small producer bodies for fusion. Reanalysing
                // a large map body on every loop visit can be expensive.
                Move::IntoLoop(from)
            } else {
                Move::No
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

/// The most a definition may cost to be copied where its caller takes its
/// result apart at once: a dozen tests and constructions.
const MATCHED_CALLEE: usize = 64;

/// Definitions whose result some caller matches as soon as it is bound,
/// small enough to copy there whatever the caller has spent, and the
/// callers. Specialization has removed what they no longer read, so a
/// definition too big for the caller's budget before may now be small; and
/// copied, the caller's match reads the constructor each of its arms
/// builds, so neither the result nor the match is left.
///
/// A recursive definition, or one answering a type of one constructor,
/// which a match does not choose between, is not one.
pub(super) fn matched_callees(program: &Program) -> (Vec<bool>, Vec<FnId>) {
    let breakers = super::calls::breakers(program);
    let callee = |called: FnId| {
        let function = program.function(called);
        !breakers[called.index()]
            && program.ctors(function.result).len() >= 2
            && function
                .body()
                .is_some_and(|body| cost(program, body) <= MATCHED_CALLEE)
    };
    let mut only = vec![false; program.functions().len()];
    let mut callers = Vec::new();
    for at in 0..program.functions().len() {
        let id = FnId::at(at);
        let Some(body) = program.function(id).body() else {
            continue;
        };
        let before = callers.len();
        matched_calls(program, body, program.params(id).len(), &mut |called| {
            if callee(called) {
                only[called.index()] = true;
                if callers.len() == before {
                    callers.push(id);
                }
            }
        });
    }
    (only, callers)
}

/// Each definition called in `body` whose result a later expression of the
/// body matches; `base` is the level of the body's first binding.
fn matched_calls(program: &Program, body: Body, base: usize, found: &mut impl FnMut(FnId)) {
    let exprs: Vec<_> = program
        .bindings(body.bindings)
        .iter()
        .copied()
        .chain([body.tail])
        .collect();
    for (at, &expr) in exprs.iter().enumerate() {
        if let Expr::Call(called, _) = program.expr(expr)
            && exprs[at + 1..].iter().any(|&later| {
                matches!(program.expr(later), Expr::Match(on, _) if on.0.index() == base + at)
            })
        {
            found(called);
        }
        if let Expr::Match(_, arms) = program.expr(expr) {
            for arm in program.arms(arms) {
                let fields = program.fields(arm.ctor).len();
                matched_calls(program, arm.body, base + at + fields, found);
            }
        }
    }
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

// A large definition can have a small arm. The range at one call can
// decide which arm runs even when the join of all calls cannot.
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
) -> Option<(Arm, usize)> {
    let Expr::Call(f, _) = p.expr(site) else {
        return None;
    };
    let guard = guards.get(&f)?;
    let args = ranges.get(site.index())?;
    if args.len() != p.params(f).len() {
        return None;
    }
    let at = guard.selected(args)?;
    Some((guard.arms[at], guard.costs[at]?))
}

/// Inline only the selected straight-line arm. Leave recursive functions
/// intact for lowering to loops and for whole-function recognition.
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
                let (arm, size) = expansion(p, ranges, guards, site)?;
                if size > limits.max_callee.min(left) {
                    return None;
                }
                left -= size;
                total -= size;
                Some((site, arm))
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
    let mut sites = vec![0usize; p.functions().len()];
    for callee in graph.iter().flatten() {
        sites[callee.index()] += 1;
    }
    guards.retain(|id, _| sites[id.index()] > 1 && !recursive[id.index()]);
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

fn expand(p: &mut Program, id: FnId, body: Body, sites: &HashMap<ExprId, Arm>) -> Body {
    let n = p.params(id).len();
    let locals = (0..n).map(|i| Atom(Local::at(i))).collect();
    copy::body(
        p,
        body,
        locals,
        n,
        Some(&mut |p, scope, site, expr| {
            let (Some(arm), Expr::Call(f, args)) = (sites.get(&site), expr) else {
                return expr;
            };
            let mut locals = p.atoms(args).to_vec();
            let callee = p.function(f).body().expect("a guarded definition");
            let prefix = p.bindings(callee.bindings);
            let prefix = prefix[..prefix.len() - 1].to_vec();
            for id in prefix {
                locals.push(copy::push(p, scope, p.expr(id)));
            }
            locals.push(copy::push(
                p,
                scope,
                Expr::Con(arm.ctor, super::Range::default()),
            ));
            Expr::Atom(copy::into(p, arm.body, locals, scope, None))
        }),
    )
}
