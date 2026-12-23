use super::{
    BTreeMap, Body, Bound, Connective, Decision, Expr, ExprKind, HashSet, LiveLocal, LocalId,
    Pattern, PreludeIds, Row, Symbols, Type, Unpack, d,
};

/// Lift `?` and block bindings in evaluation order.
///
/// Fresh locals avoid capture. Branch bindings remain inside the branch,
/// including the right side of a short-circuit operator.
pub(super) fn hoisted(body: d::Body, fresh: &mut u32, symbols: &Symbols) -> d::Body {
    let mut bindings = Vec::with_capacity(body.bindings.len());
    for binding in body.bindings {
        let value = lifted(binding.value, &mut bindings, fresh, symbols);
        bindings.push(d::Binding {
            pattern: binding.pattern,
            value,
        });
    }
    let result = lifted(body.result, &mut bindings, fresh, symbols);
    d::Body { bindings, result }
}

/// Export branch assignments read by later bindings. An `if` or match that
/// always continues returns its value and its live assignments together.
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

/// A join takes free locals in addition to the branch result.
pub(super) fn live_in(rest: &d::Body, result_local: LocalId) -> Vec<LiveLocal> {
    free_in(rest, &std::iter::once(result_local).collect())
}

fn free_in(body: &d::Body, own: &HashSet<LocalId>) -> Vec<LiveLocal> {
    let mut names = Names {
        bound: own.clone(),
        ..Names::default()
    };
    for binding in &body.bindings {
        names.pattern(&binding.pattern);
    }
    for expression in body.exprs() {
        names.expression(expression);
    }
    names.free()
}

/// The locals the rows of a match read and do not bind.
pub(super) fn free_in_rows(rows: &[Row]) -> Vec<LiveLocal> {
    let mut names = Names::default();
    for row in rows {
        for pattern in &row.patterns {
            names.pattern(pattern);
        }
        for guard in &row.guard {
            names.expression(guard);
        }
        names.body(&row.body);
    }
    names.free()
}

/// The locals read and bound. No two bindings in scope of each other have the
/// same number.
#[derive(Default)]
struct Names {
    read: BTreeMap<LocalId, Type>,
    bound: HashSet<LocalId>,
}

impl Names {
    fn free(self) -> Vec<LiveLocal> {
        self.read
            .into_iter()
            .filter(|(local, _)| !self.bound.contains(local))
            .map(|(local, ty)| LiveLocal { local, ty })
            .collect()
    }

    fn pattern(&mut self, pattern: &Pattern) {
        pattern.for_each_bound(&mut |local| {
            self.bound.insert(local);
        });
    }

    fn expression(&mut self, expression: &Expr) {
        expression.for_each_within(&mut |inner| {
            if let ExprKind::Local(local) = inner.kind {
                self.read.entry(local).or_insert_with(|| inner.ty);
            }
            inner.for_each_bound(|local| {
                self.bound.insert(local);
            });
        });
    }

    fn body(&mut self, body: &Body) {
        for binding in &body.bindings {
            self.unpack(&binding.unpack);
            match &binding.value {
                Bound::Value(value) => self.expression(value),
                Bound::If { condition, yes, no } => {
                    self.expression(condition);
                    self.body(yes);
                    self.body(no);
                }
                Bound::Match { subject, decision } => {
                    self.expression(subject);
                    self.decision(decision);
                }
            }
        }
        self.expression(&body.result);
    }

    fn unpack(&mut self, unpack: &Unpack) {
        match unpack {
            Unpack::Ignore => {}
            Unpack::Bind(local) => {
                self.bound.insert(*local);
            }
            Unpack::Fields { fields, .. } => fields.iter().for_each(|field| self.unpack(field)),
        }
    }

    fn decision(&mut self, decision: &Decision) {
        match decision {
            Decision::Body { body, locals } => {
                self.bound.extend(locals.keys());
                self.body(body);
            }
            Decision::Match { arms, .. } => {
                for arm in arms {
                    self.decision(&arm.decision);
                }
            }
            Decision::Record { decision, .. } | Decision::Split { decision, .. } => {
                self.decision(decision);
            }
            Decision::Let {
                subject,
                locals,
                decision,
                ..
            } => {
                self.bound.extend(locals.keys());
                self.body(subject);
                self.decision(decision);
            }
            Decision::Guard {
                condition,
                locals,
                otherwise,
                matched,
            } => {
                self.bound.extend(locals.keys());
                self.body(condition);
                self.decision(otherwise);
                self.decision(matched);
            }
            Decision::Numeral {
                equal, otherwise, ..
            } => {
                self.decision(equal);
                self.decision(otherwise);
            }
            Decision::Unreachable { .. } => {}
        }
    }
}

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
pub(super) fn guard_tests(guard: Expr) -> Vec<Expr> {
    let mut parts = Vec::new();
    if binds(&guard) {
        conjuncts(guard, &mut parts);
    } else {
        parts.push(guard);
    }
    parts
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

/// Lift each of `parts`, which run in the order given. Where one lifts a
/// binding, each part before it that calls an effect is bound first, so the
/// effect stays before what the later part does, such as returning early by
/// `?`. Pure parts may move.
fn in_order(
    parts: impl IntoIterator<Item = Expr>,
    bindings: &mut Vec<d::Binding>,
    fresh: &mut u32,
    symbols: &Symbols,
) -> Vec<Expr> {
    let mut done: Vec<Expr> = Vec::new();
    for part in parts {
        let mut own = Vec::new();
        let part = lifted(part, &mut own, fresh, symbols);
        if !own.is_empty() {
            for earlier in &mut done {
                if calls_effect(earlier, symbols) {
                    settled(earlier, bindings, fresh);
                }
            }
            bindings.append(&mut own);
        }
        done.push(part);
    }
    done
}

/// Whether evaluating `expression` calls an effect, a definition whose name
/// ends in `!`, or a lambda or instance of one.
fn calls_effect(expression: &Expr, symbols: &Symbols) -> bool {
    let mut found = false;
    expression.for_each_within(&mut |inner| {
        if let ExprKind::DirectCall(key, _) = &inner.kind {
            found |= symbols.text(key.name).ends_with('!');
        }
    });
    found
}

/// Bind `part` to a fresh local, where it is not one already or a constant.
fn settled(part: &mut Expr, bindings: &mut Vec<d::Binding>, fresh: &mut u32) {
    if matches!(
        part.kind,
        ExprKind::Local(_) | ExprKind::Natural(_) | ExprKind::Bytes(_)
    ) {
        return;
    }
    let local = LocalId(u32::MAX - *fresh);
    *fresh += 1;
    let read = Expr {
        module: part.module,
        span: part.span,
        ty: part.ty,
        kind: ExprKind::Local(local),
    };
    bindings.push(d::Binding {
        pattern: Pattern::Bind(local),
        value: std::mem::replace(part, read),
    });
}

fn lifted(
    expression: Expr,
    bindings: &mut Vec<d::Binding>,
    fresh: &mut u32,
    symbols: &Symbols,
) -> Expr {
    if let ExprKind::Block(block) = expression.kind {
        for binding in block.bindings {
            let value = lifted(binding.value, bindings, fresh, symbols);
            bindings.push(d::Binding {
                pattern: binding.pattern,
                value,
            });
        }
        return lifted(block.result, bindings, fresh, symbols);
    }
    let mut extract = |inner: Expr| lifted(inner, bindings, fresh, symbols);
    let kind = match expression.kind {
        ExprKind::Block(_) => unreachable!("taken out above"),
        ExprKind::Local(_) | ExprKind::Natural(_) | ExprKind::Bytes(_) => {
            return expression;
        }
        ExprKind::Construct(constructor, fields) => {
            ExprKind::Construct(constructor, in_order(fields, bindings, fresh, symbols))
        }
        ExprKind::List(elements, rest) => {
            let count = elements.len();
            let mut parts = in_order(
                elements.into_iter().chain(rest.map(|rest| *rest)),
                bindings,
                fresh,
                symbols,
            );
            let rest = (parts.len() > count).then(|| Box::new(parts.pop().expect("counted")));
            ExprKind::List(parts, rest)
        }
        ExprKind::Record(fields) => {
            let (names, values): (Vec<_>, Vec<_>) = fields.into_iter().unzip();
            ExprKind::Record(
                names
                    .into_iter()
                    .zip(in_order(values, bindings, fresh, symbols))
                    .collect(),
            )
        }
        ExprKind::Tuple(members) => ExprKind::Tuple(in_order(members, bindings, fresh, symbols)),
        // The replacements are written before the record they replace in,
        // and Barb evaluates the record first: where it calls an effect,
        // each replacement that calls one is bound before it.
        ExprKind::Update(base, fields) => {
            let (names, values): (Vec<_>, Vec<_>) = fields.into_iter().unzip();
            let parts = values.into_iter().chain([*base]);
            let mut parts = in_order(parts, bindings, fresh, symbols);
            let base = parts.pop().expect("the base is last");
            if calls_effect(&base, symbols) {
                for part in &mut parts {
                    if calls_effect(part, symbols) {
                        settled(part, bindings, fresh);
                    }
                }
            }
            ExprKind::Update(Box::new(base), names.into_iter().zip(parts).collect())
        }
        ExprKind::Project(receiver, field) => {
            ExprKind::Project(Box::new(extract(*receiver)), field)
        }
        ExprKind::DirectCall(key, arguments) => {
            ExprKind::DirectCall(key, in_order(arguments, bindings, fresh, symbols))
        }
        // Put lifted bindings from the right operand under a branch to preserve
        // short circuiting.
        ExprKind::Connective(connective, left, rest) => {
            let left = extract(*left);
            let mut within = Vec::new();
            let rest = lifted(*rest, &mut within, fresh, symbols);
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
        ExprKind::Return(value) => ExprKind::Return(Box::new(extract(*value))),
        ExprKind::Is(..) => unreachable!("each test is an `if`'s condition by now"),
        ExprKind::If(condition, yes, no) => {
            // Lift the scrutinee ahead of the test; the compiled decision
            // checks its pattern.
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
                    kind: ExprKind::Block(Box::new(hoisted(body, fresh, symbols))),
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
        // Lift the scrutinee ahead of the match and leave each arm's bindings
        // in its own block.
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
                            kind: ExprKind::Block(Box::new(hoisted(body, fresh, symbols))),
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
            // Allocate synthetic locals downward from the end of the index
            // space.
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
