//! Control flow of definitions, for lowering to machine IR.

use crate::{
    Arm, Body, Bounds, Expr, ExprId, Facts, FnId, Program, Range, TypeShape, type_shape, walk,
};

/// Returns the match arms that are possible for a scrutinee whose value, length
/// or tag is within `bounds`.
pub fn reachable(program: &Program, arms: Range, bounds: Bounds) -> impl Iterator<Item = Arm> + '_ {
    program.arms(arms).iter().copied().filter(move |arm| {
        match type_shape(program, program.ctor(arm.ctor).owner) {
            TypeShape::Natural { empty, .. } | TypeShape::Sequence { empty, .. }
                if arm.ctor == empty =>
            {
                bounds.low == 0
            }
            TypeShape::Natural { .. } | TypeShape::Sequence { .. } => bounds.high != Some(0),
            TypeShape::Enumeration | TypeShape::Sum => {
                let tag = u64::from(program.tag(arm.ctor));
                tag >= bounds.low && bounds.high.is_none_or(|high| tag <= high)
            }
            TypeShape::Uninhabited
            | TypeShape::Unit { .. }
            | TypeShape::Wrapper { .. }
            | TypeShape::Product { .. }
            | TypeShape::Spine { .. } => true,
        }
    })
}

/// Returns whether `id` is a loop: all its recursive calls are in tail
/// position, and at least one path ends without one.
#[must_use]
pub fn tail_recursive(program: &Program, id: FnId) -> bool {
    let Some(body) = program.function(id).body() else {
        return false;
    };
    if type_shape(program, program.function(id).result) == TypeShape::Uninhabited {
        return false;
    }
    let ends = tails(program, body);
    let recursive = calls_of(program, body, id);
    !recursive.is_empty()
        && recursive.len() < ends.len()
        && recursive.iter().all(|expr| ends.contains(expr))
}

/// Lists the calls of each definition from other definitions that are reached.
/// Each entry has the caller and the call.
#[must_use]
pub fn outside_calls(program: &Program, reached: &[bool]) -> Vec<Vec<(FnId, ExprId)>> {
    let mut found = vec![Vec::new(); program.functions().len()];
    for (caller, &reached) in program.function_ids().zip(reached) {
        let Some(body) = program.function(caller).body().filter(|_| reached) else {
            continue;
        };
        for expr in walk::within(program, body) {
            if let Expr::Call(callee, _) = program.expr(expr)
                && callee != caller
            {
                found[callee.index()].push((caller, expr));
            }
        }
    }
    found
}

/// Returns every call of `id` in `body`.
#[must_use]
pub fn calls_of(program: &Program, body: Body, id: FnId) -> Vec<ExprId> {
    walk::within(program, body)
        .filter(|&expr| matches!(program.expr(expr), Expr::Call(callee,_) if callee == id))
        .collect()
}

/// Returns the callers that pass an argument with no known upper bound, in
/// declaration order.
#[must_use]
pub fn unbounded_callers(program: &Program, facts: &Facts, callee: FnId) -> Vec<FnId> {
    let mut callers = Vec::new();
    for (id, function) in program.function_ids().zip(program.functions()) {
        let Some(body) = function.body() else {
            continue;
        };
        let locals = facts.parameter_bounds(id).to_vec();
        if passes_unbounded_value(program, facts, callee, body, locals) {
            callers.push(id);
        }
    }
    callers
}

/// Returns whether `body` calls `callee` with an argument that has no known
/// upper bound. `locals` has the bounds of the locals in scope.
fn passes_unbounded_value(
    program: &Program,
    facts: &Facts,
    callee: FnId,
    body: Body,
    mut locals: Vec<Bounds>,
) -> bool {
    let unbounded = |locals: &[Bounds], args| {
        program.atoms(args).iter().any(|atom| {
            locals
                .get(atom.0.index())
                .is_none_or(|bounds| bounds.high.is_none())
        })
    };
    for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
        match program.expr(expr) {
            Expr::Call(id, args) if id == callee && unbounded(&locals, args) => return true,
            Expr::Match(_, arms) => {
                for arm in program.arms(arms) {
                    let mut inner = locals.clone();
                    inner.extend(
                        (0..program.ctor(arm.ctor).fields.len())
                            .map(|field| facts.field_bounds(program, arm.ctor, field)),
                    );
                    if passes_unbounded_value(program, facts, callee, arm.body, inner) {
                        return true;
                    }
                }
            }
            _ => {}
        }
        locals.push(facts.expression_bounds(expr));
    }
    false
}

/// Returns the calls of `id` in `body` that are in tail position.
#[must_use]
pub fn tail_calls(program: &Program, id: FnId, body: Body) -> Vec<ExprId> {
    tails(program, body)
        .into_iter()
        .filter(|&expr| matches!(program.expr(expr), Expr::Call(callee, _) if callee == id))
        .collect()
}

/// Returns the expressions that can be the result of `body`. If the tail is a
/// match, these are the results of its arms.
#[must_use]
pub fn tails(program: &Program, body: Body) -> Vec<ExprId> {
    let mut found = Vec::new();
    let mut waiting = vec![body];
    while let Some(body) = waiting.pop() {
        match program.expr(body.tail) {
            Expr::Match(_, arms) => {
                waiting.extend(program.arms(arms).iter().map(|arm| arm.body));
            }
            _ => found.push(body.tail),
        }
    }
    found
}
