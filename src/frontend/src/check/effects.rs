//! Effects, the definitions spelled with a `!`: only another effect may
//! call one. A call of one may stand anywhere in an expression but where it
//! might be skipped, which the parser rejects as it does a `?` there.
//!
//! An effect may be passed an effectful callback, a parameter named with a
//! `!`, and calls it as it calls any effect. Only an effect hands one on: a
//! named effect, a callback it was itself passed, or a lambda that uses an
//! effect, passed straight into a call. Whether the parameter it is passed for
//! is a callback is checked once every call names its callee, in
//! `second_class`.

use crate::ast::{Arrow, Span};
use crate::declarations as n;
use crate::diagnostic::{ModuleSite, PassError};
use crate::hir as h;
use crate::{ModuleId, Symbol, Symbols};
use faun_diagnostics::effects::{self, CallbackMark, EffectUse, PureCode};

/// Reject the first effect called where it may not be.
///
/// The host's `dbg_shown`, what `dbg` is in a build with `--debug`, is
/// pure and writes, as nothing else may: see [`crate::debug`].
pub(super) fn check(
    program: &n::Program,
    symbols: &Symbols,
    dbg_shown: Option<Symbol>,
) -> Result<(), PassError> {
    for function in &program.functions {
        if Some(function.name) == dbg_shown {
            continue;
        }
        arrow_agrees(function, symbols)?;
        callbacks_agree(function, symbols)?;
        for clause in &function.clauses {
            in_clause(function.module, clause, symbols)?;
        }
    }
    Ok(())
}

/// A definition's signature has `=>` if its name ends in `!`, and `->` if it
/// does not.
fn arrow_agrees(function: &n::Function, symbols: &Symbols) -> Result<(), PassError> {
    let Some(signature) = &function.signature else {
        return Ok(());
    };
    let h::SignatureSource::Written { arrow, .. } = &signature.source else {
        return Ok(());
    };
    let name = source_name(symbols, function.name);
    if signature.parameters.is_empty() || signature.arrow == Arrow::of_name(name) {
        return Ok(());
    }
    Err(effects::wrong_arrow(name).at(function.module, arrow.unwrap_or(signature.span)))
}

/// Every clause names a parameter with a `!`, or leaves it unnamed, where its
/// type has `=>`. With no signature, where another clause does.
fn callbacks_agree(function: &n::Function, symbols: &Symbols) -> Result<(), PassError> {
    let count = function.clauses.first().map_or(0, |it| it.patterns.len());
    (0..count).try_for_each(|at| callback_agrees(function, at, symbols))
}

fn callback_agrees(function: &n::Function, at: usize, symbols: &Symbols) -> Result<(), PassError> {
    let module = function.module;
    let mut marked = function
        .clauses
        .iter()
        .filter_map(|clause| Some((clause, marked_at(clause, at)?)));
    let declared = function.signature.as_ref().and_then(|signature| {
        let h::SignatureSource::Written { parameters, .. } = &signature.source else {
            return None;
        };
        let h::Type::Function(_, arrow, _) = signature.parameters.get(at)? else {
            return None;
        };
        Some((
            *arrow,
            parameters.get(at).copied().unwrap_or(signature.span),
        ))
    });
    let (mark, span) = match (declared, marked.next()) {
        (Some((Arrow::Pure, span)), Some((clause, effect))) => {
            let error = effects::wrong_arrow(source_name(symbols, effect.name)).at(module, span);
            let named = ModuleSite {
                module,
                span: parameter_span(clause, at),
            };
            return Err(effects::named_as_effect(error, named));
        }
        (Some((Arrow::Effect, span)), _) => (CallbackMark::Type, span),
        (None, Some((clause, effect))) => {
            let mark = CallbackMark::Name(source_name(symbols, effect.name));
            (mark, parameter_span(clause, at))
        }
        (Some((Arrow::Pure, _)) | None, None) => return Ok(()),
    };
    let unmarked = function.clauses.iter().find(|clause| {
        marked_at(clause, at).is_none()
            && !matches!(clause.patterns.get(at), Some(h::Pattern::Wild) | None)
    });
    let Some(clause) = unmarked else {
        return Ok(());
    };
    let marked = ModuleSite { module, span };
    let span = parameter_span(clause, at);
    Err(effects::unmarked_callback(
        ModuleSite { module, span },
        mark,
        marked,
    ))
}

/// The callback `clause` names with a `!` at `at`.
fn marked_at(clause: &h::Clause, at: usize) -> Option<&h::EffectParameter> {
    let Some(h::Pattern::Bind(local)) = clause.patterns.get(at) else {
        return None;
    };
    clause.effects.iter().find(|effect| effect.local == *local)
}

fn parameter_span(clause: &h::Clause, at: usize) -> Span {
    clause.pattern_spans.get(at).copied().unwrap_or(clause.span)
}

fn in_clause(module: ModuleId, clause: &h::Clause, symbols: &Symbols) -> Result<(), PassError> {
    let owner = Owner {
        clause,
        in_lambda: false,
    };
    let scope = Scope {
        module,
        effects: &clause.effects,
        symbols,
    };
    if let Some(guard) = &clause.guard {
        expr(scope, guard, owner)?;
    }
    for binding in &clause.body.bindings {
        expr(scope, &binding.value, owner)?;
    }
    expr(scope, &clause.body.result, owner)
}

/// What every expression of a clause is checked against: its module, the
/// callbacks its clause and lambdas are passed, and the program's names.
#[derive(Clone, Copy)]
struct Scope<'a> {
    module: ModuleId,
    effects: &'a [h::EffectParameter],
    symbols: &'a Symbols,
}

impl Scope<'_> {
    /// The name of the callback `local` is, where it is one.
    fn callback(&self, local: h::LocalId) -> Option<Symbol> {
        self.effects
            .iter()
            .find(|effect| effect.local == local)
            .map(|effect| effect.name)
    }
}

/// What holds an expression.
#[derive(Clone, Copy)]
struct Owner<'a> {
    clause: &'a h::Clause,
    /// It is a part of a lambda in the clause, which can use an effect if the
    /// clause can.
    in_lambda: bool,
}

/// An argument passed straight into a call: an effect named there, or a
/// callback the clause was passed, is forwarded as a callback, which only an
/// effect may do; anything else is an expression inside the call.
fn argument(scope: Scope<'_>, argument: &h::Expr, owner: Owner<'_>) -> Result<(), PassError> {
    let effect = match argument.kind {
        h::ExprKind::Global(name) if scope.symbols.text(name).ends_with('!') => Some(name),
        h::ExprKind::Local(local) => scope.callback(local),
        _ => None,
    };
    let Some(effect) = effect else {
        return expr(scope, argument, owner);
    };
    check_pure_code(
        scope,
        argument.span,
        Use {
            effect,
            by: EffectUse::Pass,
        },
        owner,
    )
}

fn expr(scope: Scope<'_>, expression: &h::Expr, owner: Owner<'_>) -> Result<(), PassError> {
    let Scope {
        module, symbols, ..
    } = scope;
    let effect = |name: Symbol| symbols.text(name).ends_with('!');
    let within = |inner: &h::Expr| expr(scope, inner, owner);
    let called = |effect| call(scope, expression.span, effect, owner);
    let check_arguments = |arguments: &[h::Expr]| {
        arguments
            .iter()
            .try_for_each(|inner| argument(scope, inner, owner))
    };
    match &expression.kind {
        h::ExprKind::Global(name) if effect(*name) => {
            Err(effects::effect_as_value(source_name(symbols, *name)).at(module, expression.span))
        }
        h::ExprKind::Call(head, arguments) => {
            match head.kind {
                h::ExprKind::Global(name) if effect(name) => called(name)?,
                // A callback the clause was passed, called as the effect it is.
                h::ExprKind::Local(local) if let Some(name) = scope.callback(local) => {
                    called(name)?;
                }
                _ => within(head)?,
            }
            check_arguments(arguments)
        }
        h::ExprKind::Method(receiver, name, _, arguments) => {
            if effect(*name) {
                called(*name)?;
            }
            within(receiver)?;
            check_arguments(arguments)
        }
        h::ExprKind::Member(_, name) => {
            if effect(*name) {
                called(*name)?;
            }
            expression.try_for_each_child(within)
        }
        // A lambda's body runs where it is called, as a definition's does.
        h::ExprKind::Lambda(_, body) => {
            let owner = Owner {
                in_lambda: true,
                ..owner
            };
            expr(scope, body, owner)
        }
        _ => expression.try_for_each_child(within),
    }
}

struct Use {
    effect: Symbol,
    by: EffectUse,
}

/// Only a definition with a `!` in its name, or a lambda in one, can use an
/// effect.
fn check_pure_code(
    scope: Scope<'_>,
    span: Span,
    Use { effect, by }: Use,
    owner: Owner<'_>,
) -> Result<(), PassError> {
    let Owner { clause, in_lambda } = owner;
    let name = source_name(scope.symbols, clause.name);
    if name.ends_with('!') {
        return Ok(());
    }
    let is_expectation = name.starts_with("expect ");
    let function = (!is_expectation && !clause.patterns.is_empty()).then_some(name);
    let code = match function {
        _ if in_lambda => PureCode::Lambda(function),
        Some(name) => PureCode::Function(name),
        None if is_expectation => PureCode::Expectation,
        None => PureCode::Value(name),
    };
    let effect = source_name(scope.symbols, effect);
    Err(effects::in_pure_code(effect, by, code).at(scope.module, span))
}

fn call(scope: Scope<'_>, span: Span, effect: Symbol, owner: Owner<'_>) -> Result<(), PassError> {
    let by = EffectUse::Call;
    check_pure_code(scope, span, Use { effect, by }, owner)
}

fn source_name(symbols: &Symbols, symbol: Symbol) -> &str {
    let spelled = symbols.spelling(symbol);
    spelled
        .rsplit_once('.')
        .map_or(spelled, |(_, member)| member)
}
