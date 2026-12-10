use super::{Demand, Routines, uninhabited};

/// Inline a loop only if it has one call site outside its own loop nest.
/// Tail calls from within the nest become continues in the enclosing loop.
pub(super) fn written_where_called(demand: &Demand<'_>, entry: barb::FnId) -> Vec<bool> {
    let program = demand.program;
    let looping = loops(demand, entry);
    let sites = outside_calls(program, &demand.reached);
    let mut hosts: Vec<Option<(barb::FnId, barb::ExprId)>> = (0..sites.len())
        .map(|at| match sites[at].as_slice() {
            &[site] if looping[at] => Some(site),
            _ => None,
        })
        .collect();
    loop {
        let mut more = false;
        for id in program.function_ids() {
            let at = id.index();
            if !looping[at] || hosts[at].is_some() {
                continue;
            }
            let rest: Vec<_> = sites[at]
                .iter()
                .filter(|&&(caller, _)| !can_nest_loop(program, &hosts, entry, caller, id))
                .collect();
            let &[&site] = rest.as_slice() else {
                continue;
            };
            hosts[at] = Some(site);
            if can_nest_loop(program, &hosts, entry, id, site.0) {
                more = true;
            } else {
                hosts[at] = None;
            }
        }
        if !more {
            break;
        }
    }
    program
        .function_ids()
        .zip(hosts)
        .map(|(id, site)| site.is_some_and(|(caller, _)| !needs_decimal_call(demand, caller, id)))
        .collect()
}

fn needs_decimal_call(demand: &Demand<'_>, host: barb::FnId, formatter: barb::FnId) -> bool {
    if demand.routines.word() != 64
        || !super::decimal::prepends_decimal(demand.program, demand.facts, formatter)
    {
        return false;
    }
    let program = demand.program;
    let bytes = program.function(formatter).result;
    program
        .function(host)
        .body()
        .is_some_and(|body| has_byte_chain(demand, body, program.params(host).len(), bytes))
}

fn has_byte_chain(demand: &Demand<'_>, body: barb::Body, base: usize, bytes: barb::TypeId) -> bool {
    let program = demand.program;
    let bindings = program.bindings(body.bindings);
    bindings
        .iter()
        .chain([&body.tail])
        .enumerate()
        .any(|(at, &expr)| match program.expr(expr) {
            barb::Expr::Call(join, args) if byte_join(demand, join, bytes) => {
                extends_literal_join(demand, bindings, base, bytes, args)
            }
            barb::Expr::Match(_, arms) => program.arms(arms).iter().any(|arm| {
                has_byte_chain(
                    demand,
                    arm.body,
                    base + at + program.fields(arm.ctor).len(),
                    bytes,
                )
            }),
            _ => false,
        })
}

fn byte_join(demand: &Demand<'_>, join: barb::FnId, bytes: barb::TypeId) -> bool {
    demand.facts.sequence_operation(join) == Some(barb::SequenceOperation::Prepend)
        && demand.program.params(join) == [bytes, bytes]
}

fn extends_literal_join(
    demand: &Demand<'_>,
    bindings: &[barb::ExprId],
    base: usize,
    bytes: barb::TypeId,
    args: barb::Range,
) -> bool {
    let program = demand.program;
    let binding = |atom: barb::Atom| {
        bindings
            .get(atom.0.index().checked_sub(base)?)
            .map(|&id| program.expr(id))
    };
    let [first, _] = program.atoms(args) else {
        return false;
    };
    let Some(barb::Expr::Call(earlier, args)) = binding(*first) else {
        return false;
    };
    let [prefix, _] = program.atoms(args) else {
        return false;
    };
    let Some(barb::Expr::Static(value)) = binding(*prefix) else {
        return false;
    };
    let barb::TypeShape::Sequence { push, .. } = barb::type_shape(program, bytes) else {
        return false;
    };
    byte_join(demand, earlier, bytes) && program.constant(value).constructor() == push
}

/// A target without native floating-point instructions uses the routine body.
pub(super) fn float_here(
    facts: &barb::Facts,
    routines: &Routines,
    id: barb::FnId,
) -> Option<barb::float::Float> {
    facts.float(id).filter(|_| routines.floats())
}

pub(super) fn is_intrinsic(facts: &barb::Facts, routines: &Routines, id: barb::FnId) -> bool {
    facts.operation(id).is_some()
        || facts.sequence_operation(id).is_some()
        || facts.rotation(id).is_some()
        || facts.bit_count(id).is_some()
        || facts.tag_conversion(id).is_some()
        || float_here(facts, routines, id).is_some()
}

fn loops(demand: &Demand<'_>, entry: barb::FnId) -> Vec<bool> {
    let (program, facts) = (demand.program, demand.facts);
    program
        .function_ids()
        .map(|id| {
            demand.reached[id.index()]
                && id != entry
                && facts.operation(id).is_none()
                && float_here(facts, demand.routines, id).is_none()
                && facts.sequence_operation(id).is_none()
                && is_recursive_or_diverging(program, id)
        })
        .collect()
}

/// A loop must have an exit and every recursive call must be in tail position.
fn is_recursive_or_diverging(program: &barb::Program, id: barb::FnId) -> bool {
    let Some(body) = program.function(id).body() else {
        return false;
    };
    if uninhabited(program, program.function(id).result) {
        return false;
    }
    let tails = tail_calls(program, id, body);
    !tails.is_empty()
        && leaves(program, id, body)
        && calls_of(program, body, id)
            .iter()
            .all(|expr| tails.contains(expr))
}

/// Every call of each definition from a function reached other than
/// itself, and where, by the definition called: one walk of the program.
fn outside_calls(
    program: &barb::Program,
    reached: &[bool],
) -> Vec<Vec<(barb::FnId, barb::ExprId)>> {
    let mut found = vec![Vec::new(); program.functions().len()];
    for (caller, &reached) in program.function_ids().zip(reached) {
        let Some(body) = program.function(caller).body().filter(|_| reached) else {
            continue;
        };
        let mut waiting = vec![body];
        while let Some(body) = waiting.pop() {
            for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
                match program.expr(expr) {
                    barb::Expr::Call(callee, _) if callee != caller => {
                        found[callee.index()].push((caller, expr));
                    }
                    barb::Expr::Match(_, arms) => {
                        waiting.extend(program.arms(arms).iter().map(|arm| arm.body));
                    }
                    _ => {}
                }
            }
        }
    }
    found
}

/// Whether the loop `lowered`, written where it is called, is written where
/// `host` answers and calls `host` only as what it answers, with `host`
/// lowered as a loop for it to go on to: a function of its own other than
/// the entry, or held itself.
fn can_nest_loop(
    program: &barb::Program,
    hosts: &[Option<(barb::FnId, barb::ExprId)>],
    entry: barb::FnId,
    inner: barb::FnId,
    host: barb::FnId,
) -> bool {
    let mut inner = inner;
    let mut host = host;
    // A chain of hosts is no longer than there are functions.
    for _ in 0..hosts.len() {
        let Some((called_from, site)) = hosts[inner.index()] else {
            return false;
        };
        let (Some(host_body), Some(body)) = (
            program.function(host).body(),
            program.function(inner).body(),
        ) else {
            return false;
        };
        let onward = tail_calls(program, host, body);
        if called_from != host
            || !tails(program, host_body).contains(&site)
            || onward.is_empty()
            || calls_of(program, body, host).len() != onward.len()
        {
            return false;
        }
        match hosts[host.index()] {
            None => return host != entry,
            Some((outer, _)) => (inner, host) = (host, outer),
        }
    }
    false
}

/// Every call of `id` in `body`.
pub(super) fn calls_of(
    program: &barb::Program,
    body: barb::Body,
    id: barb::FnId,
) -> Vec<barb::ExprId> {
    let mut found = Vec::new();
    let mut waiting = vec![body];
    while let Some(body) = waiting.pop() {
        for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
            match program.expr(expr) {
                barb::Expr::Call(callee, _) if callee == id => found.push(expr),
                barb::Expr::Match(_, arms) => {
                    waiting.extend(program.arms(arms).iter().map(|arm| arm.body));
                }
                _ => {}
            }
        }
    }
    found
}

/// The definitions calling `callee` with an argument no bound was found
/// for, by name and in the order they are declared: where a routine is
/// rejected a number it may not hold, the calls to look at. Each local is
/// bounded as the facts bound it: a parameter by what its definition is
/// passed, a binding by what it answers, and an arm's field by the field.
pub(super) fn unbounded_callers(
    program: &barb::Program,
    facts: &barb::Facts,
    callee: barb::FnId,
) -> Vec<String> {
    let mut callers = Vec::new();
    for (id, function) in program.function_ids().zip(program.functions()) {
        let Some(body) = function.body() else {
            continue;
        };
        let locals = facts.parameter_bounds(id).to_vec();
        if passes_unbounded_value(program, facts, callee, body, locals) {
            callers.push(format!("`{}`", program.name(function.name)));
        }
    }
    callers
}

/// Whether `body`, its locals bounded by `locals`, calls `callee` with an
/// argument that has no greatest bound.
fn passes_unbounded_value(
    program: &barb::Program,
    facts: &barb::Facts,
    callee: barb::FnId,
    body: barb::Body,
    mut locals: Vec<barb::Bounds>,
) -> bool {
    let unbounded = |locals: &[barb::Bounds], args| {
        program.atoms(args).iter().any(|atom| {
            locals
                .get(atom.0.index())
                .is_none_or(|bounds| bounds.high.is_none())
        })
    };
    for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
        match program.expr(expr) {
            barb::Expr::Call(id, args) if id == callee && unbounded(&locals, args) => return true,
            barb::Expr::Match(_, arms) => {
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

/// Whether some path through `body` answers without calling `id` again.
fn leaves(program: &barb::Program, id: barb::FnId, body: barb::Body) -> bool {
    let mut waiting = vec![body];
    while let Some(body) = waiting.pop() {
        match program.expr(body.tail) {
            barb::Expr::Call(callee, _) if callee == id => {}
            barb::Expr::Match(_, arms) => {
                waiting.extend(program.arms(arms).iter().map(|arm| arm.body));
            }
            _ => return true,
        }
    }
    false
}

/// The calls of `id` in `body` that are what it answers.
pub(super) fn tail_calls(
    program: &barb::Program,
    id: barb::FnId,
    body: barb::Body,
) -> Vec<barb::ExprId> {
    tails(program, body)
        .into_iter()
        .filter(|&expr| matches!(program.expr(expr), barb::Expr::Call(callee, _) if callee == id))
        .collect()
}

/// What `body` answers: its tail, and the tails of each arm of a match
/// there.
pub(super) fn tails(program: &barb::Program, body: barb::Body) -> Vec<barb::ExprId> {
    let mut found = Vec::new();
    let mut waiting = vec![body];
    while let Some(body) = waiting.pop() {
        match program.expr(body.tail) {
            barb::Expr::Match(_, arms) => {
                waiting.extend(program.arms(arms).iter().map(|arm| arm.body));
            }
            _ => found.push(body.tail),
        }
    }
    found
}
