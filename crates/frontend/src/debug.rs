//! `dbg(value)`: `value`, written on standard error on the way past where
//! the build asks with `--debug`, behind where the `dbg` is written.
//!
//! `dbg` is no keyword but a name every module sees, as it sees what the
//! standard package exports. Resolution binds it to one of two definitions
//! of the host's, as the build asks: `dbg_shown`, which writes, or
//! `dbg_hidden`, which does not, so that a build without `--debug` checks
//! every `dbg` as one with it would and then has nothing of them left.
//! Both take where the `dbg` is written first, which [`locate`] hands each
//! call once names are resolved. See `docs/language/forms/debugging.md`.

use crate::context::Context;
use crate::diagnostic::ModuleSite;
use crate::hir as h;
use crate::modules::{Interface, LoadedProgram};
use crate::platform::DebugMode;
use crate::warnings::Warning;
use crate::{ModuleId, Symbol};

/// Bind the host's implementation before resolving calls in any module.
pub(crate) fn prelude(loaded: &mut LoadedProgram, mode: DebugMode) -> (Interface, Option<Symbol>) {
    let mut implicit = loaded.module(loaded.prelude).public.clone();
    let dbg = written_as(loaded, mode);
    if let Some(name) = dbg {
        implicit.values.insert(loaded.symbols.intern("dbg"), name);
    }
    (implicit, dbg)
}

/// The host's definition `dbg` is, as `shown` asks, where the host has one.
fn written_as(loaded: &LoadedProgram, mode: DebugMode) -> Option<Symbol> {
    let name = if mode == DebugMode::Enabled {
        "dbg_shown"
    } else {
        "dbg_hidden"
    };
    crate::host::find_value(loaded, name)
}

#[derive(Clone, Copy)]
struct WrittenDbg {
    /// The host's definition that `dbg` resolved to.
    name: Symbol,
    mode: DebugMode,
}

/// Hand each call of `dbg`, which resolved to `written`, where it is
/// written, as text before what it is passed: `[path:line] value = `.
pub(crate) fn locate(program: &mut h::Program, written: Symbol, mode: DebugMode, cx: &mut Context) {
    let written = WrittenDbg {
        name: written,
        mode,
    };
    for module in &mut program.modules {
        let at = module.source;
        for item in &mut module.items {
            match item {
                h::Item::Clause(clause) => in_clause(clause, at, written, cx),
                h::Item::Data(data) => {
                    for method in &mut data.methods {
                        if let h::MethodItem::Clause(clause) = method {
                            in_clause(clause, at, written, cx);
                        }
                    }
                }
                h::Item::Signature(_) => {}
            }
        }
    }
}

fn in_clause(clause: &mut h::Clause, module: ModuleId, written: WrittenDbg, cx: &mut Context) {
    if let Some(guard) = &mut clause.guard {
        expr(guard, module, written, cx);
    }
    for expression in clause.body.exprs_mut() {
        expr(expression, module, written, cx);
    }
}

fn expr(expression: &mut h::Expr, module: ModuleId, written: WrittenDbg, cx: &mut Context) {
    expression.for_each_child_mut(|inner| expr(inner, module, written, cx));
    let h::ExprKind::Call(head, arguments) = &mut expression.kind else {
        return;
    };
    if !matches!(head.kind, h::ExprKind::Global(global) if global == written.name) {
        return;
    }
    if written.mode == DebugMode::Disabled {
        let at = ModuleSite {
            module,
            span: head.span,
        };
        cx.warnings.add(at, Warning::SilentDbg);
    }
    let [value] = arguments.as_slice() else {
        return;
    };
    let location = cx.location(module, expression.span);
    let file = location.path.file_name().map_or_else(
        || location.path.display().to_string(),
        |name| name.to_string_lossy().into_owned(),
    );
    let source = cx.source(module).text();
    let start = usize::try_from(value.span.start).unwrap_or(source.len());
    let end = usize::try_from(value.span.end).unwrap_or(source.len());
    let text = source.get(start..end).unwrap_or("value");
    let header = format!("[{file}:{}] {text} = ", location.line);
    let header = h::Expr {
        site: cx.sites.fresh(),
        span: value.span,
        kind: h::ExprKind::String(vec![h::StringPart::Text(header.into_bytes())]),
    };
    arguments.insert(0, header);
}
