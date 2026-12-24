//! Every module sees `dbg(value)`. Both host implementations check that
//! the value is printable and return it unchanged. In `faun run` and `faun
//! test`, the host also writes the location, expression and value to standard
//! error.
//!
//! After name resolution, [`locate`] inserts the source location and
//! expression text as the first argument. Where `dbg` writes, it also adds an
//! empty list as the last, which elaboration fills with the [`small_locals`]
//! that the expression reads, as only then are types known. See
//! `docs/language/effects.md`.

use rustc_hash::FxHashSet as HashSet;

use crate::check::Ty;
use crate::context::Context;
use crate::diagnostic::ModuleSite;
use crate::hir::{self as h, LocalId};
use crate::modules::{Interface, LoadedProgram};
use crate::platform::DebugMode;
use crate::typed as t;
use crate::{ModuleId, Symbol};
use faun_diagnostics::warnings::Warning;

/// Bind the host's implementation before resolving calls in any module.
pub(crate) fn prelude(loaded: &mut LoadedProgram, mode: DebugMode) -> (Interface, Option<Symbol>) {
    let mut implicit = loaded.module(loaded.prelude).public.clone();
    let debug_function = written_as(loaded, mode);
    if let Some(name) = debug_function {
        implicit.values.insert(loaded.symbols.intern("dbg"), name);
    }
    (implicit, debug_function)
}

/// Select the host implementation of `dbg` for this build.
fn written_as(loaded: &LoadedProgram, mode: DebugMode) -> Option<Symbol> {
    let name = if mode == DebugMode::Enabled {
        "dbg_shown"
    } else {
        "dbg_hidden"
    };
    crate::host::find_value(&loaded.view(), loaded.host, name)
}

#[derive(Clone, Copy)]
struct DebugBinding {
    /// The host's definition that `dbg` resolved to.
    name: Symbol,
    mode: DebugMode,
}

/// Hand each call of `dbg`, which resolved to `written`, where it is
/// written, as text before what it is passed: `[path:line] value = `.
pub(crate) fn locate(program: &mut h::Program, written: Symbol, mode: DebugMode, cx: &mut Context) {
    let written = DebugBinding {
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

fn in_clause(clause: &mut h::Clause, module: ModuleId, written: DebugBinding, cx: &mut Context) {
    if let Some(guard) = &mut clause.guard {
        expr(guard, module, written, cx);
    }
    for expression in clause.body.exprs_mut() {
        expr(expression, module, written, cx);
    }
}

fn expr(expression: &mut h::Expr, module: ModuleId, written: DebugBinding, cx: &mut Context) {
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
    let locals = (written.mode == DebugMode::Enabled).then(|| h::Expr {
        site: cx.sites.fresh(),
        span: value.span,
        kind: h::ExprKind::List(Vec::new(), None),
    });
    arguments.insert(0, header);
    arguments.extend(locals);
}

/// A local that a `dbg` reads, and its name there.
pub(crate) struct ReadLocal<'a> {
    pub(crate) name: &'a str,
    pub(crate) local: LocalId,
    pub(crate) ty: Ty,
}

/// The locals that `value` reads and does not bind, in the order it reads
/// them. A `dbg` of a local alone already names it.
pub(crate) fn small_locals<'a>(
    value: &t::Expr,
    source: &'a str,
    is_small: impl Fn(Ty) -> bool,
) -> Vec<ReadLocal<'a>> {
    if matches!(value.kind, t::ExprKind::Local(_)) {
        return Vec::new();
    }
    let mut known = HashSet::default();
    value.for_each_within(&mut |inner| match &inner.kind {
        t::ExprKind::Lambda(patterns, _) => bind(patterns, &mut known),
        t::ExprKind::Is(_, pattern) => bind([pattern], &mut known),
        t::ExprKind::Match(_, arms) => bind(arms.iter().map(|arm| &arm.pattern), &mut known),
        t::ExprKind::Block(body) => {
            bind(
                body.bindings.iter().map(|binding| &binding.pattern),
                &mut known,
            );
        }
        _ => {}
    });
    let mut read = Vec::new();
    value.for_each_within(&mut |inner| {
        let t::ExprKind::Local(local) = inner.kind else {
            return;
        };
        let name = inner.span.text(source);
        // Desugaring may read a local where the source has no name.
        let is_named = |name: &str| {
            name.starts_with(|first: char| first.is_ascii_lowercase())
                && (name.chars()).all(|part| part.is_ascii_alphanumeric() || part == '_')
        };
        if is_small(inner.ty) && is_named(name) && known.insert(local) {
            read.push(ReadLocal {
                name,
                local,
                ty: inner.ty,
            });
        }
    });
    read
}

fn bind<'a>(patterns: impl IntoIterator<Item = &'a h::Pattern>, bound: &mut HashSet<LocalId>) {
    for pattern in patterns {
        if let h::Pattern::Bind(local) | h::Pattern::As(local, _) = pattern {
            bound.insert(*local);
        }
        bind(pattern.parts(), bound);
    }
}
