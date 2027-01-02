use super::{Demand, Routines, uninhabited};
use barb::flow::{calls_of, outside_calls, tail_calls, tail_recursive, tails};

/// Returns which loops to write inside their caller. A loop must have a single
/// call site outside its own loop nest. Tail calls from within the nest then
/// continue the enclosing loop.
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
        .map(|(id, site)| site.is_some_and(|site| !needs_decimal_call(demand, site, id)))
        .collect()
}

/// Returns for each function the one to write beside it, if any. The two call
/// each other in tail position, so they become loops that take turns inside one
/// machine function. As two functions, they would pass everything that either
/// needs at each turn, which is mostly on the stack if it is more than a few
/// values.
///
/// Only the first is called from elsewhere, from any number of places. The
/// second may be called from several places in the first, unlike one that
/// [`written_where_called`] finds.
pub(super) fn written_beside(
    demand: &Demand<'_>,
    entry: barb::FnId,
    written: &[bool],
) -> Vec<Option<barb::FnId>> {
    let program = demand.program;
    let is_plain =
        |id: barb::FnId| id != entry && !written[id.index()] && has_plain_body(demand, id);
    let mut beside = vec![None; program.functions().len()];
    let mut paired = vec![false; beside.len()];
    for (id, sites) in program
        .function_ids()
        .zip(outside_calls(program, &demand.reached))
    {
        let Some(&(first, _)) = sites.first() else {
            continue;
        };
        if sites.iter().all(|&(caller, _)| caller == first)
            && is_plain(first)
            && is_plain(id)
            && !paired[first.index()]
            && !paired[id.index()]
            && program
                .function(id)
                .body()
                .is_some_and(|body| !calls_of(program, body, first).is_empty())
            && [(first, first), (first, id), (id, first), (id, id)]
                .into_iter()
                .all(|(from, called)| only_ends_with(program, from, called))
        {
            beside[first.index()] = Some(id);
            paired[first.index()] = true;
            paired[id.index()] = true;
        }
    }
    beside
}

/// Returns whether calls to `id` run its lowered body and nothing else.
fn has_plain_body(demand: &Demand<'_>, id: barb::FnId) -> bool {
    let (program, facts) = (demand.program, demand.facts);
    demand.reached[id.index()]
        && !is_intrinsic(facts, demand.routines, id)
        && facts.truncation(id).is_none()
        && float_detected(facts, demand.routines, id).is_none()
        && program.function(id).body().is_some()
        && !uninhabited(program, program.function(id).result)
}

/// Returns whether each call of `called` in `from` is in tail position.
fn only_ends_with(program: &barb::Program, from: barb::FnId, called: barb::FnId) -> bool {
    program.function(from).body().is_some_and(|body| {
        calls_of(program, body, called).len() == tail_calls(program, called, body).len()
    })
}

fn needs_decimal_call(
    demand: &Demand<'_>,
    (host, expr): (barb::FnId, barb::ExprId),
    formatter: barb::FnId,
) -> bool {
    if !matches!(demand.routines.word(), 32 | 64)
        || !demand.facts.prepends_decimal(demand.program, formatter)
    {
        return false;
    }
    // Keep the formatter as a function even if this is its only call. The
    // fronts pass can then replace a short decimal with a slice of constant
    // digits.
    let program = demand.program;
    if let [number, _] = demand.facts.argument_bounds(expr)
        && (matches!(number.high, Some(0..=99))
            || (demand.routines.word() == 64
                && number.low < 10
                && number.high.is_some()
                && program
                    .function(host)
                    .body()
                    .is_some_and(|body| !calls_of(program, body, host).is_empty())))
    {
        return true;
    }
    if demand.routines.word() != 64 {
        return false;
    }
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

/// Returns the operation that `id` computes, if the target has instructions for
/// it.
///
/// Otherwise the body of `id` is compiled. Some targets with floats have no
/// fused multiply-add or no rounding to an integer.
pub(super) fn float_here(
    facts: &barb::Facts,
    routines: &Routines,
    id: barb::FnId,
) -> Option<barb::float::Float> {
    facts.float(id).filter(|float| {
        routines.floats()
            && (!float.operation.is_fused() || routines.fused() == crate::platform::Fused::Native)
            && (!float.operation.is_integral() || routines.integral())
    })
}

/// Returns the operation if it needs a fused multiply-add that only some of the
/// target's processors have. The program then uses the instruction where it
/// exists and the body of `id` elsewhere.
///
/// On a target with floats but no fused multiply-add, this only returns the
/// error of a product. Machine lowering writes that as Dekker's product.
pub(super) fn float_detected(
    facts: &barb::Facts,
    routines: &Routines,
    id: barb::FnId,
) -> Option<barb::float::Float> {
    use crate::platform::Fused;
    facts.float(id).filter(|float| {
        routines.floats()
            && match routines.fused() {
                Fused::Detected => float.operation.is_fused(),
                Fused::Software => float.operation == barb::float::Operation::ProductError,
                Fused::Native => false,
            }
    })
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
                && tail_recursive(program, id)
        })
        .collect()
}

/// Returns whether the loop `inner`, written at its call site, can continue the
/// loop of `host`.
///
/// `inner` must be called in a tail position of `host`. It must also call
/// `host`, and only in tail position. `host` must be lowered as a loop: either
/// as a function other than the entry, or inside another host for which the
/// same is true.
fn can_nest_loop(
    program: &barb::Program,
    hosts: &[Option<(barb::FnId, barb::ExprId)>],
    entry: barb::FnId,
    inner: barb::FnId,
    host: barb::FnId,
) -> bool {
    let mut inner = inner;
    let mut host = host;
    // Each step goes to the host's own host. The limit stops the walk if the
    // hosts form a cycle.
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
