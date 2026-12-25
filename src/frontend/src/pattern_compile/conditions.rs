//! Turn each condition that matches patterns into branches of its own.

use super::{
    Connective, GuardTest, HashSet, LiveLocal, LocalId, Pattern, PreludeIds, Rc, Symbols, Type, d,
};
use crate::first_order::{Expr, ExprKind};

/// Give each pattern test its own branch. Place the bindings in scope for
/// following tests and the successful arm.
pub(super) fn tested(expression: Expr, prelude: &PreludeIds, symbols: &Symbols) -> Expr {
    let Expr {
        module,
        span,
        ty,
        kind,
    } = expression;
    let each = |list: Vec<Expr>| {
        list.into_iter()
            .map(|e| tested(e, prelude, symbols))
            .collect()
    };
    let one = |e: Box<Expr>| Box::new(tested(*e, prelude, symbols));
    let kind = match kind {
        ExprKind::If(condition, yes, no) => {
            let yes = tested(*yes, prelude, symbols);
            let no = tested(*no, prelude, symbols);
            return branched(*condition, yes, no, prelude, symbols);
        }
        kind @ ExprKind::Is(..) => {
            let condition = Expr {
                module,
                span,
                ty,
                kind,
            };
            let (yes, no) = (
                boolean(&condition, true, prelude),
                boolean(&condition, false, prelude),
            );
            return branched(condition, yes, no, prelude, symbols);
        }
        kind @ ExprKind::Connective(..) if binds_within(&kind) => {
            let condition = Expr {
                module,
                span,
                ty,
                kind,
            };
            let (yes, no) = (
                boolean(&condition, true, prelude),
                boolean(&condition, false, prelude),
            );
            return branched(condition, yes, no, prelude, symbols);
        }
        kind @ (ExprKind::Local(_) | ExprKind::Natural(_) | ExprKind::Bytes(_)) => kind,
        ExprKind::Construct(constructor, fields) => ExprKind::Construct(constructor, each(fields)),
        ExprKind::List(elements, rest) => ExprKind::List(each(elements), rest.map(one)),
        ExprKind::Record(fields) => ExprKind::Record(
            fields
                .into_iter()
                .map(|(name, field)| (name, tested(field, prelude, symbols)))
                .collect(),
        ),
        ExprKind::Update(base, fields) => ExprKind::Update(
            one(base),
            fields
                .into_iter()
                .map(|(name, field)| (name, tested(field, prelude, symbols)))
                .collect(),
        ),
        ExprKind::Tuple(members) => ExprKind::Tuple(each(members)),
        ExprKind::Project(receiver, field) => ExprKind::Project(one(receiver), field),
        ExprKind::DirectCall(key, arguments) => ExprKind::DirectCall(key, each(arguments)),
        ExprKind::Connective(connective, left, right) => {
            ExprKind::Connective(connective, one(left), one(right))
        }
        ExprKind::Widen(value) => ExprKind::Widen(one(value)),
        ExprKind::Try(value) => ExprKind::Try(one(value)),
        ExprKind::Return(value) => ExprKind::Return(one(value)),
        // Plan a guard's tests inside its arm.
        ExprKind::Match(value, arms) => ExprKind::Match(
            one(value),
            arms.into_iter()
                .map(|arm| d::Arm {
                    rows: arm.rows,
                    body: tested(arm.body, prelude, symbols),
                })
                .collect(),
        ),
        ExprKind::Block(body) => ExprKind::Block(Box::new(d::Body {
            bindings: body
                .bindings
                .into_iter()
                .map(|binding| d::Binding {
                    pattern: binding.pattern,
                    value: tested(binding.value, prelude, symbols),
                })
                .collect(),
            result: tested(body.result, prelude, symbols),
        })),
    };
    Expr {
        module,
        span,
        ty,
        kind,
    }
}

/// The type of an `if` with these branches: a branch that never returns takes
/// the other's.
fn joined(yes: &Expr, no: &Expr) -> Type {
    if yes.ty == Type::empty() {
        no.ty
    } else {
        yes.ty
    }
}

/// Lower short-circuit tests to nested branches with bindings in scope where
/// established. Use [`outcome`] for a branching destination so multiple routes
/// do not duplicate its body.
fn branched(condition: Expr, yes: Expr, no: Expr, prelude: &PreludeIds, symbols: &Symbols) -> Expr {
    let (module, span, ty) = (yes.module, condition.span, joined(&yes, &no));
    let header = |kind| Expr {
        module,
        span,
        ty,
        kind,
    };
    if !binds(&condition) {
        let condition = tested(condition, prelude, symbols);
        return header(ExprKind::If(
            Box::new(condition),
            Box::new(yes),
            Box::new(no),
        ));
    }
    let copied = match &condition.kind {
        ExprKind::Connective(Connective::And, ..) => Some(&no),
        ExprKind::Connective(Connective::Or, ..) => Some(&yes),
        _ => None,
    };
    if copied.is_some_and(branches) {
        return outcome(condition, yes, no, prelude, symbols);
    }
    match condition.kind {
        ExprKind::Is(value, pattern) => {
            let part = Expr {
                kind: ExprKind::Is(Box::new(tested(*value, prelude, symbols)), pattern),
                ..condition
            };
            header(ExprKind::If(Box::new(part), Box::new(yes), Box::new(no)))
        }
        ExprKind::Connective(Connective::And, left, right) => {
            let on_true = branched(*right, yes, no.clone(), prelude, symbols);
            branched(*left, on_true, no, prelude, symbols)
        }
        ExprKind::Connective(Connective::Or, left, right) => {
            let otherwise = branched(*right, yes.clone(), no, prelude, symbols);
            branched(*left, yes, otherwise, prelude, symbols)
        }
        _ => unreachable!("only a test, `&` and `|` bind"),
    }
}

/// Pass bindings needed by the successful branch through a tag. Only the tags
/// are duplicated along the condition chain.
fn outcome(condition: Expr, yes: Expr, no: Expr, prelude: &PreludeIds, symbols: &Symbols) -> Expr {
    let (module, span) = (condition.module, condition.span);
    let bound = bound_by(&condition);
    let mut read: Vec<LiveLocal> = Vec::new();
    yes.for_each_within(&mut |expression| {
        if let ExprKind::Local(local) = expression.kind
            && bound.contains(&local)
            && !read.iter().any(|entry| entry.local == local)
        {
            read.push(LiveLocal {
                local,
                ty: expression.ty,
            });
        }
    });
    let (true_constructor, failed) = (prelude.bool_true, prelude.bool_false);
    let ty = Type::row(
        vec![
            (
                true_constructor,
                read.iter().map(|entry| entry.ty).collect(),
            ),
            (failed, Vec::new()),
        ],
        symbols,
    );
    let tag = |label, fields| Expr {
        module,
        span,
        ty,
        kind: ExprKind::Construct(label, fields),
    };
    let reads = read
        .iter()
        .map(|entry| Expr {
            module,
            span,
            ty: entry.ty,
            kind: ExprKind::Local(entry.local),
        })
        .collect();
    let chosen = branched(
        condition,
        tag(true_constructor, reads),
        tag(failed, Vec::new()),
        prelude,
        symbols,
    );
    let bindings = read
        .iter()
        .map(|entry| Pattern::Bind(entry.local))
        .collect();
    Expr {
        module: yes.module,
        span,
        ty: joined(&yes, &no),
        kind: ExprKind::Match(
            Box::new(chosen),
            vec![
                d::Arm {
                    rows: vec![d::GuardedPattern {
                        pattern: Pattern::Constructor(true_constructor, bindings),
                        guard: None,
                    }],
                    body: yes,
                },
                d::Arm {
                    rows: vec![d::GuardedPattern {
                        pattern: Pattern::Constructor(failed, Vec::new()),
                        guard: None,
                    }],
                    body: no,
                },
            ],
        ),
    }
}

/// Copying a branching expression can duplicate its destination bodies.
fn branches(expression: &Expr) -> bool {
    let mut found = false;
    expression.for_each_within(&mut |part| {
        found |= matches!(
            part.kind,
            ExprKind::If(..) | ExprKind::Match(..) | ExprKind::Block(..)
        );
    });
    found
}

/// An `&` combines both binding sets and an `|` keeps their intersection.
fn bound_by(condition: &Expr) -> HashSet<LocalId> {
    match &condition.kind {
        ExprKind::Is(_, alternatives) => {
            let each = alternatives
                .iter()
                .map(|d::GuardedPattern { pattern, guard }| {
                    let mut bound = HashSet::default();
                    pattern.for_each_bound(&mut |local| {
                        bound.insert(local);
                    });
                    if let Some(guard) = guard {
                        bound.extend(bound_by(guard));
                    }
                    bound
                });
            intersection(each)
        }
        ExprKind::Connective(Connective::And, left, right) => {
            let mut bound = bound_by(left);
            bound.extend(bound_by(right));
            bound
        }
        ExprKind::Connective(Connective::Or, left, right) => {
            intersection([bound_by(left), bound_by(right)].into_iter())
        }
        _ => HashSet::default(),
    }
}

fn intersection(sets: impl Iterator<Item = HashSet<LocalId>>) -> HashSet<LocalId> {
    sets.reduce(|all, next| all.intersection(&next).copied().collect())
        .unwrap_or_default()
}

/// Evaluate a guard's conjuncts in order when they contain a test, keeping
/// preceding bindings in scope.
pub(super) fn guard_tests(guard: Expr) -> Vec<Rc<GuardTest>> {
    let mut parts = Vec::new();
    if binds(&guard) {
        conjuncts(guard, &mut parts);
    } else {
        parts.push(guard);
    }
    parts.into_iter().map(GuardTest::new).collect()
}

pub(super) fn binds(expression: &Expr) -> bool {
    match &expression.kind {
        ExprKind::Is(..) => true,
        kind => binds_within(kind),
    }
}

fn binds_within(kind: &ExprKind) -> bool {
    match kind {
        ExprKind::Connective(_, left, right) => binds(left) || binds(right),
        _ => false,
    }
}

fn conjuncts(expression: Expr, parts: &mut Vec<Expr>) {
    match expression.kind {
        ExprKind::Connective(Connective::And, left, right) => {
            conjuncts(*left, parts);
            conjuncts(*right, parts);
        }
        kind => parts.push(Expr { kind, ..expression }),
    }
}

fn boolean(like: &Expr, value: bool, prelude: &PreludeIds) -> Expr {
    let constructor = if value {
        prelude.bool_true
    } else {
        prelude.bool_false
    };
    Expr {
        module: like.module,
        span: like.span,
        ty: Type::named(prelude.bool_, Vec::new()),
        kind: ExprKind::Construct(constructor, Vec::new()),
    }
}
