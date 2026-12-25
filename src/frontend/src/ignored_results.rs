//! Warns about a line whose value is a `Result` that nothing looks at.
//!
//! In a generic definition, the type of a line may be unknown. For example, an
//! unsigned `save!(file)` that calls `file.close!()` doesn't say what the call
//! returns. Its callers do, so [`warn`] also looks at the specialized program.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::Symbol;
use crate::check::{Ty, View};
use crate::context::Context;
use crate::diagnostic::ModuleSite;
use crate::specialize::{self as m, TypeKind};
use crate::typed as t;
use faun_diagnostics::warnings::{Around, Warning};

pub(crate) fn warn(typed: &t::Program, specialized: &m::Program, cx: &mut Context) {
    let bare = bare_lines(typed, cx);
    let mut ignored: HashSet<ModuleSite> = bare
        .iter()
        .filter(|line| is_ignored(line.value, cx))
        .map(|line| line.at)
        .collect();
    let lines: HashMap<ModuleSite, &BareLine<'_>> =
        bare.iter().map(|line| (line.at, line)).collect();
    for_each_line(specialized, |value| {
        if lines.contains_key(&value.site()) && is_ignored_by_caller(value, cx) {
            ignored.insert(value.site());
        }
    });
    for at in ignored {
        let warning = Warning::IgnoredResult {
            value: at.span.text(cx.source(at.module).text()).to_owned(),
            around: around(lines[&at], cx),
        };
        cx.warnings.add(at, warning);
    }
}

fn around(line: &BareLine<'_>, cx: &Context) -> Around {
    let is_result = |ty: Ty| matches!(ty.view(), View::Named(name, _) if name == cx.prelude.result);
    let mut innermost = None;
    for expression in line.clause.exprs() {
        expression.for_each_within(&mut |inner| {
            if matches!(inner.kind, t::ExprKind::Lambda(..)) && inner.span.contains(line.at.span) {
                innermost = Some(inner.ty);
            }
        });
    }
    if let Some(lambda) = innermost {
        return match lambda.view() {
            View::Function(_, result) if is_result(result) => Around::Result,
            _ => Around::Other,
        };
    }
    if is_result(line.clause.signature.result) {
        return Around::Result;
    }
    let source = cx.source(line.at.module).text();
    let host = match (
        line.clause.patterns.as_slice(),
        line.clause.pattern_spans.as_slice(),
    ) {
        ([t::Pattern::Bind(_)], [host]) => host.text(source),
        _ => return Around::Other,
    };
    if cx.symbols.spelling(line.function) == "main!" {
        Around::Main {
            host: host.to_owned(),
        }
    } else {
        Around::Other
    }
}

struct BareLine<'a> {
    at: ModuleSite,
    function: Symbol,
    clause: &'a t::Clause,
    value: &'a t::Expr,
}

/// Returns the lines of the package that only have a value and bind nothing.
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
        let mut look = |clause: &'a t::Clause, body: &'a t::Body| {
            let bare = body.bindings.iter().filter(|line| line.is_bare());
            lines.extend(bare.map(|line| BareLine {
                at: ModuleSite {
                    module,
                    span: line.value.span,
                },
                function: function.name,
                clause,
                value: &line.value,
            }));
        };
        for clause in clauses {
            look(clause, &clause.body);
            for expression in clause.exprs() {
                expression.for_each_within(&mut |inner| {
                    if let t::ExprKind::Block(body) = &inner.kind {
                        look(clause, body);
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
    let is_exempt = matches!(&value.kind, t::ExprKind::Call(head, _)
        if matches!(head.kind, t::ExprKind::Function(name) if ignorable(cx).contains(&name)));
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
