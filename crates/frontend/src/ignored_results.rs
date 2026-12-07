//! Warn of a line whose value is a `Result` that nothing looks at.
//!
//! A generic definition may not say what a line returns. An unsigned
//! `save!(file)` does not for `file.close!()`. Its callers do, so
//! [`warn`] looks at the specialized program too.

use rustc_hash::FxHashSet as HashSet;

use crate::Symbol;
use crate::check::View;
use crate::context::Context;
use crate::diagnostic::ModuleSite;
use crate::specialize::{self as m, TypeKind};
use crate::typed as t;
use crate::warnings::Warning;

pub(crate) fn warn(typed: &t::Program, specialized: &m::Program, cx: &mut Context) {
    let bare = bare_lines(typed, cx);
    let mut ignored: HashSet<ModuleSite> = bare
        .iter()
        .filter(|line| is_ignored(line.value, cx))
        .map(|line| line.at)
        .collect();
    let bare: HashSet<ModuleSite> = bare.iter().map(|line| line.at).collect();
    for_each_line(specialized, |value| {
        if bare.contains(&value.site()) && is_ignored_by_caller(value, cx) {
            ignored.insert(value.site());
        }
    });
    for at in ignored {
        cx.warnings.add(at, Warning::IgnoredResult);
    }
}

struct BareLine<'a> {
    at: ModuleSite,
    value: &'a t::Expr,
}

/// The package's lines that are a value alone.
fn bare_lines<'a>(program: &'a t::Program, cx: &Context) -> Vec<BareLine<'a>> {
    let mut lines = Vec::new();
    for function in &program.functions {
        let module = function.module;
        let t::Definition::Body(clauses) = &function.definition else {
            continue;
        };
        if !cx.package.contains(&module) {
            continue;
        }
        let mut look = |body: &'a t::Body| {
            let bare = body.bindings.iter().filter(|line| line.is_bare());
            lines.extend(bare.map(|line| BareLine {
                at: ModuleSite {
                    module,
                    span: line.value.span,
                },
                value: &line.value,
            }));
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
    lines
}

fn for_each_line<'a>(program: &'a m::Program, mut visit: impl FnMut(&'a m::Expr)) {
    let mut look = |body: &'a m::Body| {
        for line in &body.bindings {
            visit(&line.value);
        }
    };
    for function in &program.functions {
        let m::Definition::Body(clauses) = &function.definition else {
            continue;
        };
        for clause in clauses {
            look(&clause.body);
            for expression in clause.exprs() {
                expression.for_each_within(&mut |inner| {
                    if let m::ExprKind::Block(body) = &inner.kind {
                        look(body);
                    }
                });
            }
        }
    }
}

fn is_ignored(value: &t::Expr, cx: &Context) -> bool {
    let is_result = matches!(value.ty.view(), View::Named(name, _) if name == cx.prelude.result);
    let is_exempt = match &value.kind {
        t::ExprKind::Method(t::Target::Direct(name), _) => ignorable(cx).contains(name),
        // A caller says whether a bound's `println!` is the host's.
        t::ExprKind::Method(t::Target::Bound { member, .. }, _) => {
            let spelling = cx.symbols.text(*member);
            let mut exempt = ignorable(cx).iter();
            // A method is spelled `Host.println!`.
            exempt.any(|name| cx.symbols.spelling(*name).rsplit('.').next() == Some(spelling))
        }
        t::ExprKind::Call(head, _) => {
            matches!(head.kind, t::ExprKind::Function(name) if ignorable(cx).contains(&name))
        }
        _ => false,
    };
    is_result && !is_exempt
}

fn is_ignored_by_caller(value: &m::Expr, cx: &Context) -> bool {
    let is_result =
        matches!(value.ty.kind(), TypeKind::Named(name, _) if *name == cx.prelude.result);
    let is_exempt = matches!(&value.kind, m::ExprKind::DirectCall(called, _) if ignorable(cx).contains(&called.name));
    is_result && !is_exempt
}

fn ignorable(cx: &Context) -> &[Symbol] {
    cx.host.as_ref().map_or(&[], |host| &host.ignorable)
}
