//! Warn of a line whose value is a `Result` that nothing looks at.

use crate::check::View;
use crate::context::Context;
use crate::diagnostic::ModuleSite;
use crate::typed as t;
use crate::warnings::Warning;

pub(crate) fn warn(functions: &[t::Function], cx: &mut Context) {
    let mut ignored = Vec::new();
    for function in functions {
        let t::Definition::Body(clauses) = &function.definition else {
            continue;
        };
        let mut look = |body: &t::Body| {
            let values = ignored_results(body, cx).map(|value| ModuleSite {
                module: function.module,
                span: value.span,
            });
            ignored.extend(values);
        };
        for clause in clauses {
            look(&clause.body);
            for expression in clause.exprs() {
                expression.for_each_within(&mut |inner| {
                    if let t::ExprKind::Block(body) = &inner.kind {
                        look(body);
                    }
                });
            }
        }
    }
    for at in ignored {
        cx.warnings.add(at, Warning::IgnoredResult);
    }
}

fn ignored_results<'a>(body: &'a t::Body, cx: &Context) -> impl Iterator<Item = &'a t::Expr> {
    let lines = body.bindings.iter().filter(|line| line.is_bare());
    lines.map(|line| &line.value).filter(|value| {
        matches!(value.ty.view(), View::Named(name, _) if name == cx.prelude.result)
            && !is_ignorable(value, cx)
    })
}

fn is_ignorable(value: &t::Expr, cx: &Context) -> bool {
    let called = match &value.kind {
        t::ExprKind::Method(t::Target::Direct(name), _) => *name,
        t::ExprKind::Call(head, _) => match head.kind {
            t::ExprKind::Function(name) => name,
            _ => return false,
        },
        _ => return false,
    };
    cx.host
        .as_ref()
        .is_some_and(|host| host.ignorable.contains(&called))
}
