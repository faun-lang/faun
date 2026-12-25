//! Expands calls of `dbg`, which every module can use.
//!
//! The host has two implementations of `dbg(value)`. Both check that the value
//! is printable and return it unchanged. The one that `faun run` and
//! `faun test` use also writes the location, the expression and the value to
//! standard error.
//!
//! After name resolution, [`locate`] adds the source location and the text of
//! the expression as the first argument. Where `dbg` writes, it also adds an
//! empty list as the last argument. Elaboration fills this list with the
//! [`small_locals`] that the expression reads, because types are known only
//! then. See `docs/language/effects.md`.

use rustc_hash::FxHashSet as HashSet;

use crate::ast::Span;
use crate::check::Ty;
use crate::context::Context;
use crate::diagnostic::{ModuleSite, PassError};
use crate::hir::{self as h, LocalId};
use crate::modules::{Interface, LoadedProgram};
use crate::platform::DebugMode;
use crate::typed as t;
use crate::{ModuleId, Symbol};
use faun_diagnostics::calls;
use faun_diagnostics::warnings::Warning;

/// Binds `dbg` to the host's implementation, before the calls in any module are
/// resolved.
pub(crate) fn prelude(loaded: &mut LoadedProgram, mode: DebugMode) -> (Interface, Option<Symbol>) {
    let mut implicit = loaded.module(loaded.prelude).public.clone();
    let debug_function = written_as(loaded, mode);
    if let Some(name) = debug_function {
        implicit.values.insert(loaded.symbols.intern("dbg"), name);
    }
    (implicit, debug_function)
}

fn written_as(loaded: &LoadedProgram, mode: DebugMode) -> Option<Symbol> {
    let name = if mode == DebugMode::Enabled {
        "dbg_shown"
    } else {
        "dbg_hidden"
    };
    crate::host::find_value(&loaded.view(), loaded.host, name)
}

struct DebugBinding {
    /// The host's definition that `dbg` resolved to.
    name: Symbol,
    mode: DebugMode,
    errors: Vec<PassError>,
}

impl DebugBinding {
    fn is_named_by(&self, expression: &h::Expr) -> bool {
        matches!(expression.kind, h::ExprKind::Global(global) if global == self.name)
    }
}

/// Adds the location of each call of `dbg` as its first argument, as the text
/// `[path:line] value = `. `written` is the definition that `dbg` resolved to.
///
/// # Errors
/// Reports each `dbg` that is passed as a callback, or that doesn't have
/// exactly one argument. The checker would count the arguments added here,
/// which the source doesn't have.
pub(crate) fn locate(
    program: &mut h::Program,
    written: Symbol,
    mode: DebugMode,
    cx: &mut Context,
) -> Result<(), Vec<PassError>> {
    let mut written = DebugBinding {
        name: written,
        mode,
        errors: Vec::new(),
    };
    for module in &mut program.modules {
        let at = module.source;
        for item in &mut module.items {
            match item {
                h::Item::Clause(clause) => in_clause(clause, at, &mut written, cx),
                h::Item::Data(data) => {
                    for method in &mut data.methods {
                        if let h::MethodItem::Clause(clause) = method {
                            in_clause(clause, at, &mut written, cx);
                        }
                    }
                }
                h::Item::Signature(_) => {}
            }
        }
    }
    if written.errors.is_empty() {
        Ok(())
    } else {
        Err(written.errors)
    }
}

fn in_clause(
    clause: &mut h::Clause,
    module: ModuleId,
    written: &mut DebugBinding,
    cx: &mut Context,
) {
    if let Some(guard) = &mut clause.guard {
        expr(guard, module, written, cx);
    }
    for expression in clause.body.exprs_mut() {
        expr(expression, module, written, cx);
    }
}

fn expr(expression: &mut h::Expr, module: ModuleId, written: &mut DebugBinding, cx: &mut Context) {
    expression.for_each_child_mut(|inner| expr(inner, module, written, cx));
    if let h::ExprKind::Call(_, arguments) | h::ExprKind::Method(.., arguments) = &expression.kind {
        let passed = arguments.iter().filter(|each| written.is_named_by(each));
        let errors: Vec<_> = passed
            .map(|each| calls::dbg_as_callback().at(module, each.span))
            .collect();
        written.errors.extend(errors);
    }
    let h::ExprKind::Call(head, arguments) = &mut expression.kind else {
        return;
    };
    if !written.is_named_by(head) {
        return;
    }
    let at = ModuleSite {
        module,
        span: head.span,
    };
    cx.warnings.add(at, Warning::LeftInDbg);
    let [value] = arguments.as_slice() else {
        let is_builder = cx.sites.is_build(expression.site);
        let error = miscounted(head.span, arguments, is_builder, module);
        written.errors.push(error);
        return;
    };
    let header = located(expression.span, value.span, module, cx);
    let header = h::Expr {
        site: cx.sites.fresh(),
        span: value.span,
        kind: h::ExprKind::String(vec![h::StringPart::Text(header)]),
    };
    let locals = (written.mode == DebugMode::Enabled).then(|| h::Expr {
        site: cx.sites.fresh(),
        span: value.span,
        kind: h::ExprKind::List(Vec::new(), None),
    });
    arguments.insert(0, header);
    arguments.extend(locals);
}

/// `[path:line] value = `, for the call at `call` of the argument at `value`.
fn located(call: Span, value: Span, module: ModuleId, cx: &Context) -> Vec<u8> {
    let location = cx.location(module, call);
    let file = location.path.file_name().map_or_else(
        || location.path.display().to_string(),
        |name| name.to_string_lossy().into_owned(),
    );
    let source = cx.source(module).text();
    let start = usize::try_from(value.start).unwrap_or(source.len());
    let end = usize::try_from(value.end).unwrap_or(source.len());
    let text = source.get(start..end).unwrap_or("value");
    format!("[{file}:{}] {text} = ", location.line).into_bytes()
}

/// Returns the error for a `dbg` that doesn't have exactly one argument.
fn miscounted(name: Span, arguments: &[h::Expr], is_builder: bool, module: ModuleId) -> PassError {
    if is_builder {
        return calls::miscounted_builder(Some("dbg"), 1).at(module, name);
    }
    let at = |span| ModuleSite { module, span };
    let extra: Vec<_> = (arguments.iter().skip(1))
        .map(|argument| at(argument.span))
        .collect();
    calls::miscounted_dbg(at(name), &extra)
}

/// A local that a `dbg` reads, and its name there.
pub(crate) struct ReadLocal<'a> {
    pub(crate) name: &'a str,
    pub(crate) local: LocalId,
    pub(crate) ty: Ty,
}

/// Returns the small locals that `value` reads and doesn't bind, in the order
/// it reads them. If `value` is only a local, the text of the expression
/// already names it, so there are none.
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
