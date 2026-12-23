use super::{Demand, Routines};
use barb::flow::{calls_of, outside_calls, tail_calls, tail_recursive, tails};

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
        .map(|(id, site)| site.is_some_and(|site| !needs_decimal_call(demand, site, id)))
        .collect()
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
    // Keep the formatter visible until fronts can replace a short decimal
    // with a slice of static digits, even if this is its only caller.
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

/// A target without native floating-point instructions uses the routine body,
/// as does one without a fused multiply-add or a rounding to an integer for
/// an operation that needs it.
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

/// A recognized operation that needs a fused multiply-add, which runs the
/// instruction where the processor has it and its body elsewhere; and, on
/// a target with floats but no fused multiply-add, a product's error, which
/// machine lowering writes as Dekker's product.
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
