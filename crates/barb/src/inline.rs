//! Helper-expansion policy and budgets, separate from structural rebuilding.

use super::{Body, Expr, FnId, Program};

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
    /// The definitions called from one place only, in a breaker they call
    /// back, which is never copied: expanding that call moves the definition
    /// there, so it is expanded once whatever it costs.
    moved: Vec<bool>,
    costs: Vec<usize>,
    limits: InlineLimits,
    function_left: usize,
    total_left: usize,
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
        let breakers = super::calls::breakers(program);
        Some(Self {
            moved: moved(program, &breakers),
            breakers,
            costs: program
                .functions()
                .iter()
                .map(|f| f.body().map_or(0, |body| cost(program, body)))
                .collect(),
            limits,
            function_left: 0,
            total_left: limits.total,
        })
    }

    pub(super) const fn begin_function(&mut self) {
        self.function_left = self.limits.per_function;
    }

    pub(super) fn breaks_cycle(&self, called: FnId) -> bool {
        self.breakers[called.index()] && !self.moved[called.index()]
    }

    /// A permitted expansion, charged before the rewriter copies its body.
    /// The caller protects recognized definitions and checks cycles.
    pub(super) fn callee(&mut self, program: &Program, called: FnId, depth: usize) -> Option<Body> {
        if self.moved[called.index()] && depth < self.limits.max_depth {
            self.moved[called.index()] = false;
            return program.function(called).body();
        }
        let cost = self.costs[called.index()];
        if depth >= self.limits.max_depth
            || cost > self.limits.max_callee
            || (cost > self.function_left
                && cost > self.limits.small_callee + field_allowance(program, called))
            || cost > self.total_left
        {
            return None;
        }
        let body = program.function(called).body()?;
        self.function_left = self.function_left.saturating_sub(cost);
        self.total_left -= cost;
        Some(body)
    }
}

/// Each definition called from exactly one place, which is in a breaker
/// that the definition calls back: the two are one loop, once joined.
fn moved(program: &Program, breakers: &[bool]) -> Vec<bool> {
    let calls = super::calls::graph(program);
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
            sites[at] == 1
                && !breakers[at]
                && caller[at].is_some_and(|from| {
                    breakers[from.index()] && reaches(&calls, FnId::at(at), from)
                })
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
