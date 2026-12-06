use super::{
    BTreeMap, Connective, Expr, ExprKind, HashSet, LocalId, Pattern, PreludeIds, Symbols, Type, d,
};

/// `body` with every `value?` in it bound on its own, in the order it is
/// evaluated, and read back where it was written: what follows a `?` runs
/// only on its `Ok`. A block's bindings are taken out the same way, ahead of
/// the expression it stands in, and its answer read where it was written;
/// its locals are numbered apart from the clause's others, so none is
/// captured. Evaluation is pure but for effects, which stand on their own,
/// so taking either out ahead of the rest of its expression changes nothing
/// a program can see.
///
/// An `if` is bound on its own too, its condition taken out ahead of it and
/// each branch hoisted into a block of its own, since what a branch works
/// out is worked out only where it is chosen. So is `&` or `|` on `Bool`
/// whose right side has lines to take out: an `if` on its left, the right
/// side a branch. `fresh` counts the locals made so far, across every
/// branch.
pub(super) fn hoisted(body: d::Body, fresh: &mut u32) -> d::Body {
    let mut bindings = Vec::with_capacity(body.bindings.len());
    for binding in body.bindings {
        let value = lifted(binding.value, &mut bindings, fresh);
        bindings.push(d::Binding {
            pattern: binding.pattern,
            value,
        });
    }
    let result = lifted(body.result, &mut bindings, fresh);
    d::Body { bindings, result }
}

/// `body` with each `if` or arms in it that no branch leaves handing out,
/// beside its value, what every branch binds last and the lines after it
/// read: the names a branch assigned, which resolution bound again at the
/// end of each branch. Its branches answer a tuple, which its binding takes
/// apart. Inner ones are made first.
pub(super) fn exported(mut body: d::Body) -> d::Body {
    let mut read = HashSet::default();
    let reads = |expression: &Expr, read: &mut HashSet<LocalId>| {
        expression.for_each_within(&mut |inner| {
            if let ExprKind::Local(local) = inner.kind {
                read.insert(local);
            }
        });
    };
    reads(&body.result, &mut read);
    let mut after = vec![HashSet::default(); body.bindings.len()];
    for (at, binding) in body.bindings.iter().enumerate().rev() {
        after[at].clone_from(&read);
        reads(&binding.value, &mut read);
    }
    body.bindings = body
        .bindings
        .into_iter()
        .zip(after)
        .map(|(binding, after)| export_binding(binding, &after))
        .collect();
    body
}

/// One binding of [`exported`], its value's branches made first.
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
    for branch in &branches[1..] {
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

/// Whether `value` is an `if` or arms with a branch that may leave the
/// function, by `?` or `return`, anywhere inside it.
pub(super) fn branches_leave(value: &Expr) -> bool {
    match &value.kind {
        ExprKind::If(_, yes, no) => leaves(yes) || leaves(no),
        ExprKind::Match(_, arms) => arms.iter().any(|arm| leaves(&arm.body)),
        _ => false,
    }
}

/// Whether a `?` or a `return` is anywhere in `expression`.
fn leaves(expression: &Expr) -> bool {
    let mut found = false;
    expression.for_each_within(&mut |inner| {
        found |= matches!(inner.kind, ExprKind::Try(_) | ExprKind::Return(_));
    });
    found
}

/// What `rest` reads that it does not bind, but `result_local`, each at its
/// type, in order: a join point's parameters after the branch's value.
pub(super) fn live_in(rest: &d::Body, result_local: LocalId) -> Vec<(LocalId, Type)> {
    free_in(rest, &std::iter::once(result_local).collect())
}

/// What `body` reads that neither it binds nor `own` holds, each at its
/// type, in order.
fn free_in(body: &d::Body, own: &HashSet<LocalId>) -> Vec<(LocalId, Type)> {
    let mut read = BTreeMap::new();
    let mut bound = own.clone();
    for binding in &body.bindings {
        binding.pattern.for_each_bound(&mut |local| {
            bound.insert(local);
        });
    }
    for expression in body.exprs() {
        expression.for_each_within(&mut |inner| {
            if let ExprKind::Local(local) = inner.kind {
                read.entry(local).or_insert_with(|| inner.ty);
            }
            inner.for_each_bound(|local| {
                bound.insert(local);
            });
        });
    }
    read.into_iter()
        .filter(|(local, _)| !bound.contains(local))
        .collect()
}

/// `expression` with every test the condition of an `if` of its own: an
/// `if` asking a chain of `&` and `|` holding a test asks each part in
/// turn, as [`branched`] does, so what a test binds is in scope for the
/// rest of the chain and `then`; a test or such a chain standing as a
/// value is an `if` answering `True` or `False`.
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
        // A guard is asked a part at a time where its arm is planned.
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

/// `if condition then yes else no`, `yes` and `no` already [`tested`]:
/// where the condition is a chain of `&` and `|` holding a test, an `if`
/// for each part, so what a test binds is in scope where it held. Past an
/// `&` the right is asked; past an `|`, `yes` answers where the left held
/// and the right is asked where it failed. A branch is copied to each
/// place it is reached from, where it is no more than a value; one that
/// branches itself is written once, after the condition is worked out
/// (see [`outcome`]), as copying it would copy what it holds as often as
/// the chains before it have parts.
fn branched(condition: Expr, yes: Expr, no: Expr, prelude: &PreludeIds, symbols: &Symbols) -> Expr {
    let (module, span, ty) = (yes.module, condition.span, yes.ty);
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

/// `if condition then yes else no`, where the condition is a chain of `&`
/// and `|` holding a test: the condition worked out first, to one tag
/// holding what its tests bound that `yes` reads, or another saying it
/// failed, and that tag taken apart once, `yes` in one arm and `no` in the
/// other. Only the tags are copied along the chain.
fn outcome(condition: Expr, yes: Expr, no: Expr, prelude: &PreludeIds, symbols: &Symbols) -> Expr {
    let (module, span) = (condition.module, condition.span);
    let bound = bound_by(&condition);
    let mut read: Vec<(LocalId, Type)> = Vec::new();
    yes.for_each_within(&mut |expression| {
        if let ExprKind::Local(local) = expression.kind
            && bound.contains(&local)
            && !read.iter().any(|(seen, _)| *seen == local)
        {
            read.push((local, expression.ty));
        }
    });
    let (true_constructor, failed) = (prelude.bool_true, prelude.bool_false);
    let ty = Type::row(
        vec![
            (true_constructor, read.iter().map(|(_, ty)| *ty).collect()),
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
        .map(|(local, ty)| Expr {
            module,
            span,
            ty: *ty,
            kind: ExprKind::Local(*local),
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
        .map(|(local, _)| Pattern::Bind(*local))
        .collect();
    Expr {
        module: yes.module,
        span,
        ty: yes.ty,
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

/// Whether `expression` branches anywhere in it, so that copying it copies
/// more than a value.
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

/// What a condition's tests bind on every way it holds: past an `&`, what
/// each part binds; past an `|`, what both sides bind.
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

/// What a guard asks, in turn: the parts of a chain of `&` holding a test,
/// each asked where those before it held; anything else, asked whole.
pub(super) fn guard_tests(guard: Expr) -> Vec<Expr> {
    let mut parts = Vec::new();
    if binds(&guard) {
        conjuncts(guard, &mut parts);
    } else {
        parts.push(guard);
    }
    parts
}

/// Whether `expression` is a test, or a chain of `&` and `|` holding one.
pub(super) fn binds(expression: &Expr) -> bool {
    match &expression.kind {
        ExprKind::Is(..) => true,
        kind => binds_within(kind),
    }
}

/// Whether `kind` is a chain of `&` and `|` holding a test.
fn binds_within(kind: &ExprKind) -> bool {
    match kind {
        ExprKind::Connective(_, left, right) => binds(left) || binds(right),
        _ => false,
    }
}

/// The parts of a chain of `&`, in order.
fn conjuncts(expression: Expr, parts: &mut Vec<Expr>) {
    match expression.kind {
        ExprKind::Connective(Connective::And, left, right) => {
            conjuncts(*left, parts);
            conjuncts(*right, parts);
        }
        kind => parts.push(Expr { kind, ..expression }),
    }
}

/// `True` or `False`, written where `like` is.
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

/// `expression` with each `?` in it replaced by a local bound before it, and
/// each block by its answer, its bindings bound before it.
fn lifted(expression: Expr, bindings: &mut Vec<d::Binding>, fresh: &mut u32) -> Expr {
    if let ExprKind::Block(block) = expression.kind {
        for binding in block.bindings {
            let value = lifted(binding.value, bindings, fresh);
            bindings.push(d::Binding {
                pattern: binding.pattern,
                value,
            });
        }
        return lifted(block.result, bindings, fresh);
    }
    let mut extract = |inner: Expr| lifted(inner, bindings, fresh);
    let kind = match expression.kind {
        ExprKind::Block(_) => unreachable!("taken out above"),
        ExprKind::Local(_) | ExprKind::Natural(_) | ExprKind::Bytes(_) => {
            return expression;
        }
        ExprKind::Construct(constructor, fields) => {
            ExprKind::Construct(constructor, fields.into_iter().map(&mut extract).collect())
        }
        ExprKind::Record(fields) => ExprKind::Record(
            fields
                .into_iter()
                .map(|(name, field)| (name, extract(field)))
                .collect(),
        ),
        ExprKind::Tuple(members) => {
            ExprKind::Tuple(members.into_iter().map(&mut extract).collect())
        }
        ExprKind::Update(base, fields) => {
            let base = extract(*base);
            ExprKind::Update(
                Box::new(base),
                fields
                    .into_iter()
                    .map(|(name, field)| (name, extract(field)))
                    .collect(),
            )
        }
        ExprKind::Project(receiver, field) => {
            ExprKind::Project(Box::new(extract(*receiver)), field)
        }
        ExprKind::DirectCall(key, arguments) => {
            ExprKind::DirectCall(key, arguments.into_iter().map(&mut extract).collect())
        }
        // The right is worked out only where the left has not decided, so
        // what it would bind on lines of its own goes into a branch: an
        // `if` on the left, answering the left where it decides.
        ExprKind::Connective(connective, left, rest) => {
            let left = extract(*left);
            let mut within = Vec::new();
            let rest = lifted(*rest, &mut within, fresh);
            if within.is_empty() {
                ExprKind::Connective(connective, Box::new(left), Box::new(rest))
            } else {
                let decided = LocalId(u32::MAX - *fresh);
                *fresh += 1;
                let read = Expr {
                    kind: ExprKind::Local(decided),
                    ..left
                };
                bindings.push(d::Binding {
                    pattern: Pattern::Bind(decided),
                    value: left,
                });
                let block = |bindings, result: Expr| Expr {
                    module: result.module,
                    span: result.span,
                    ty: result.ty,
                    kind: ExprKind::Block(Box::new(d::Body { bindings, result })),
                };
                let undecided = block(within, rest);
                let settled = block(Vec::new(), read.clone());
                let (yes, no) = match connective {
                    Connective::And => (undecided, settled),
                    Connective::Or => (settled, undecided),
                };
                let local = LocalId(u32::MAX - *fresh);
                *fresh += 1;
                bindings.push(d::Binding {
                    pattern: Pattern::Bind(local),
                    value: Expr {
                        module: expression.module,
                        span: expression.span,
                        ty: expression.ty,
                        kind: ExprKind::If(Box::new(read), Box::new(yes), Box::new(no)),
                    },
                });
                ExprKind::Local(local)
            }
        }
        ExprKind::Widen(value) => ExprKind::Widen(Box::new(extract(*value))),
        // A branch's answer, which stays where it stands.
        ExprKind::Return(value) => ExprKind::Return(Box::new(extract(*value))),
        ExprKind::Is(..) => unreachable!("each test is an `if`'s condition by now"),
        ExprKind::If(condition, yes, no) => {
            // A test's value is worked out ahead; its pattern is asked by
            // the decision the `if` becomes.
            let condition = match *condition {
                Expr {
                    module,
                    span,
                    ty,
                    kind: ExprKind::Is(value, pattern),
                } => Expr {
                    module,
                    span,
                    ty,
                    kind: ExprKind::Is(Box::new(extract(*value)), pattern),
                },
                condition => extract(condition),
            };
            let branch = |branch: Expr, fresh: &mut u32| {
                let body = d::Body {
                    bindings: Vec::new(),
                    result: branch,
                };
                Expr {
                    module: expression.module,
                    span: expression.span,
                    ty: expression.ty,
                    kind: ExprKind::Block(Box::new(hoisted(body, fresh))),
                }
            };
            let yes = branch(*yes, fresh);
            let no = branch(*no, fresh);
            let local = LocalId(u32::MAX - *fresh);
            *fresh += 1;
            bindings.push(d::Binding {
                pattern: Pattern::Bind(local),
                value: Expr {
                    module: expression.module,
                    span: expression.span,
                    ty: expression.ty,
                    kind: ExprKind::If(Box::new(condition), Box::new(yes), Box::new(no)),
                },
            });
            ExprKind::Local(local)
        }
        // As an `if`: the value worked out ahead, each arm's body a block
        // of its own, worked out only where it is chosen.
        ExprKind::Match(value, arms) => {
            let value = extract(*value);
            let arms = arms
                .into_iter()
                .map(|arm| {
                    let body = d::Body {
                        bindings: Vec::new(),
                        result: arm.body,
                    };
                    d::Arm {
                        rows: arm.rows,
                        body: Expr {
                            module: expression.module,
                            span: expression.span,
                            ty: expression.ty,
                            kind: ExprKind::Block(Box::new(hoisted(body, fresh))),
                        },
                    }
                })
                .collect();
            let local = LocalId(u32::MAX - *fresh);
            *fresh += 1;
            bindings.push(d::Binding {
                pattern: Pattern::Bind(local),
                value: Expr {
                    module: expression.module,
                    span: expression.span,
                    ty: expression.ty,
                    kind: ExprKind::Match(Box::new(value), arms),
                },
            });
            ExprKind::Local(local)
        }
        ExprKind::Try(value) => {
            let value = extract(*value);
            // Past any local a clause can have: they are numbered from nought.
            let local = LocalId(u32::MAX - *fresh);
            *fresh += 1;
            bindings.push(d::Binding {
                pattern: Pattern::Bind(local),
                value: Expr {
                    module: expression.module,
                    span: expression.span,
                    ty: expression.ty,
                    kind: ExprKind::Try(Box::new(value)),
                },
            });
            ExprKind::Local(local)
        }
    };
    Expr {
        module: expression.module,
        span: expression.span,
        ty: expression.ty,
        kind,
    }
}
