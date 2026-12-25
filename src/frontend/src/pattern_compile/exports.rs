//! Return the assignments of a branch along with its value.

use super::{BTreeMap, Expr, ExprKind, HashSet, LocalId, Pattern, Type, d};

/// Export branch assignments read by later bindings. An `if` or match that
/// always continues returns its value and its live assignments together.
pub(super) fn exported(mut body: d::Body) -> d::Body {
    let read_by = |expression: &Expr| {
        let mut read = Vec::new();
        expression.for_each_within(&mut |inner| {
            if let ExprKind::Local(local) = inner.kind {
                read.push(local);
            }
        });
        read
    };
    let mut after: HashSet<LocalId> = read_by(&body.result).into_iter().collect();
    let mut bindings = Vec::with_capacity(body.bindings.len());
    for binding in body.bindings.into_iter().rev() {
        let read = read_by(&binding.value);
        bindings.push(export_binding(binding, &after));
        after.extend(read);
    }
    bindings.reverse();
    body.bindings = bindings;
    body
}

fn export_binding(binding: d::Binding, after: &HashSet<LocalId>) -> d::Binding {
    let inner = |branch: Expr| match branch.kind {
        ExprKind::Block(body) => Expr {
            kind: ExprKind::Block(Box::new(exported(*body))),
            ..branch
        },
        kind => Expr { kind, ..branch },
    };
    let value = binding.value;
    let value = match value.kind {
        ExprKind::If(condition, yes, no) => Expr {
            kind: ExprKind::If(condition, Box::new(inner(*yes)), Box::new(inner(*no))),
            ..value
        },
        ExprKind::Match(subject, arms) => Expr {
            kind: ExprKind::Match(
                subject,
                arms.into_iter()
                    .map(|arm| d::Arm {
                        rows: arm.rows,
                        body: inner(arm.body),
                    })
                    .collect(),
            ),
            ..value
        },
        kind => {
            return d::Binding {
                pattern: binding.pattern,
                value: Expr { kind, ..value },
            };
        }
    };
    if branches_leave(&value) {
        return d::Binding {
            pattern: binding.pattern,
            value,
        };
    }
    let branches: Vec<&Expr> = match &value.kind {
        ExprKind::If(_, yes, no) => vec![yes, no],
        ExprKind::Match(_, arms) => arms.iter().map(|arm| &arm.body).collect(),
        _ => unreachable!("matched above"),
    };
    let bound_last = |branch: &Expr| -> BTreeMap<LocalId, Type> {
        let ExprKind::Block(body) = &branch.kind else {
            return BTreeMap::new();
        };
        body.bindings
            .iter()
            .filter_map(|binding| match binding.pattern {
                Pattern::Bind(local) => Some((local, binding.value.ty)),
                _ => None,
            })
            .collect()
    };
    let mut exports: BTreeMap<LocalId, Type> = branches
        .first()
        .map(|branch| bound_last(branch))
        .unwrap_or_default();
    for branch in branches.iter().skip(1) {
        let bound = bound_last(branch);
        exports.retain(|local, _| bound.contains_key(local));
    }
    exports.retain(|local, _| after.contains(local));
    if exports.is_empty() {
        return d::Binding {
            pattern: binding.pattern,
            value,
        };
    }
    let mut members = vec![value.ty];
    members.extend(exports.values().copied());
    let tuple = Type::tuple(members);
    let export_branch = |branch: Expr| {
        let ExprKind::Block(mut body) = branch.kind else {
            unreachable!("a hoisted branch must have a block body")
        };
        let mut members = vec![body.result];
        members.extend(exports.iter().map(|(local, ty)| Expr {
            module: branch.module,
            span: branch.span,
            ty: *ty,
            kind: ExprKind::Local(*local),
        }));
        body.result = Expr {
            module: branch.module,
            span: branch.span,
            ty: tuple,
            kind: ExprKind::Tuple(members),
        };
        Expr {
            ty: tuple,
            kind: ExprKind::Block(body),
            ..branch
        }
    };
    let kind = match value.kind {
        ExprKind::If(condition, yes, no) => ExprKind::If(
            condition,
            Box::new(export_branch(*yes)),
            Box::new(export_branch(*no)),
        ),
        ExprKind::Match(subject, arms) => ExprKind::Match(
            subject,
            arms.into_iter()
                .map(|arm| d::Arm {
                    rows: arm.rows,
                    body: export_branch(arm.body),
                })
                .collect(),
        ),
        _ => unreachable!("matched above"),
    };
    let mut parts = vec![binding.pattern];
    parts.extend(exports.keys().map(|local| Pattern::Bind(*local)));
    d::Binding {
        pattern: Pattern::Product(parts),
        value: Expr {
            ty: tuple,
            kind,
            ..value
        },
    }
}

pub(super) fn branches_leave(value: &Expr) -> bool {
    match &value.kind {
        ExprKind::If(_, yes, no) => leaves(yes) || leaves(no),
        ExprKind::Match(_, arms) => arms.iter().any(|arm| leaves(&arm.body)),
        _ => false,
    }
}

fn leaves(expression: &Expr) -> bool {
    let mut found = false;
    expression.for_each_within(&mut |inner| {
        found |= matches!(inner.kind, ExprKind::Try(_) | ExprKind::Return(_));
    });
    found
}
