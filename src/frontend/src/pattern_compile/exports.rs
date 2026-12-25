//! Return the assignments of a branch along with its value.

use super::lifted::{Binding, Body, Expr, ExprKind, Step};
use super::names::Names;
use super::{BTreeMap, LocalId, Pattern, Type};
use std::iter::once;

/// Export branch assignments read by later bindings. An `if` or match that
/// always continues returns its value and its live assignments together.
pub(super) fn exported(body: Body) -> Body {
    let mut after = Names::default();
    after.expression(&body.result);
    let mut bindings = Vec::with_capacity(body.bindings.len());
    for Binding { pattern, value } in body.bindings.into_iter().rev() {
        let mut read = Names::default();
        read.step(&value);
        let value = value.map_branches(exported);
        let assigned = assigned_in_branches(&value, &after);
        bindings.push(if assigned.is_empty() {
            Binding { pattern, value }
        } else {
            with_assigned(pattern, value, &assigned)
        });
        after.extend(read);
    }
    bindings.reverse();
    Body {
        bindings,
        result: body.result,
    }
}

/// Returns the locals that every branch of `step` assigns and that `after`
/// reads. If a branch can end the function, a join takes the locals.
fn assigned_in_branches(step: &Step, after: &Names) -> BTreeMap<LocalId, Type> {
    let branches = step.branches();
    let Some((first, others)) = branches.split_first() else {
        return BTreeMap::new();
    };
    if step.branches_leave() {
        return BTreeMap::new();
    }
    let mut assigned: BTreeMap<_, _> = first.assigned().collect();
    assigned.retain(|local, _| after.reads(*local));
    for other in others {
        let other: BTreeMap<_, _> = other.assigned().collect();
        assigned.retain(|local, _| other.contains_key(local));
    }
    assigned
}

/// Makes each branch of `step` return its value and `assigned` as a tuple,
/// which the binding takes apart.
fn with_assigned(pattern: Pattern, step: Step, assigned: &BTreeMap<LocalId, Type>) -> Binding {
    let site = step.site;
    let ty = Type::tuple(once(step.ty).chain(assigned.values().copied()).collect());
    let value = step.map_branches(|Body { bindings, result }| {
        let locals = assigned
            .iter()
            .map(|(&local, &ty)| Expr::local(site, ty, local));
        Body {
            bindings,
            result: Expr {
                site,
                ty,
                kind: ExprKind::Tuple(once(result).chain(locals).collect()),
            },
        }
    });
    let locals = assigned.keys().map(|&local| Pattern::Bind(local));
    Binding {
        pattern: Pattern::Product(once(pattern).chain(locals).collect()),
        value: Step { ty, ..value },
    }
}
