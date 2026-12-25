//! Lift each `if`, match, block and `?` out of the expressions that contain
//! them, in evaluation order.

use super::{Connective, Expr, ExprKind, LocalId, Pattern, Symbols, d};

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
