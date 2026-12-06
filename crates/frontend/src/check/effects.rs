//! Effects, the definitions spelled with a `!`: only another effect may
//! call one, and a call of one stands on a line of its own, so the order
//! effects happen in is the order their lines are written in.
//!
//! An effect may be handed an effectful callback, a parameter named with a
//! `!`, and calls it as it calls any effect. Only an effect hands one on: a
//! named effect, or a callback it was itself handed, passed straight into a
//! call. Whether the parameter it is passed for is a callback is checked once
//! every call names its callee, in `second_class`.

use super::failure;
use crate::declarations as n;
use crate::diagnostic::{Advised, PassError};
use crate::hir as h;
use crate::{ModuleId, Symbol, Symbols};

/// Refuse the first effect called where it may not be.
///
/// The host's `dbg_shown`, what `dbg` is in a build with `--debug`, is
/// pure and writes, as nothing else may: see [`crate::debug`].
pub(super) fn check(
    program: &n::Program,
    symbols: &Symbols,
    host: Option<ModuleId>,
) -> Result<(), PassError> {
    for function in &program.functions {
        if Some(function.module) == host && source_name(symbols, function.name) == "dbg_shown" {
            continue;
        }
        agreed(function, symbols)?;
        for clause in &function.clauses {
            in_clause(function.module, clause, symbols)?;
        }
    }
    Ok(())
}

/// A parameter one clause names as a callback, with a `!`, every clause
/// does, or leaves unnamed: what a function is handed there is an effect or
/// is not, whichever clause takes it.
fn agreed(function: &n::Function, symbols: &Symbols) -> Result<(), PassError> {
    let effectful: Vec<usize> = function
        .clauses
        .iter()
        .flat_map(|clause| clause.effects.iter().map(|effect| effect.at))
        .collect();
    for clause in &function.clauses {
        for &at in &effectful {
            let named = clause.effects.iter().any(|effect| effect.at == at);
            if !named && !matches!(clause.patterns.get(at), Some(h::Pattern::Wild) | None) {
                let span = clause.pattern_spans.get(at).copied().unwrap_or(clause.span);
                return Err(failure(
                    function.module,
                    span,
                    format!(
                        "`{}` is handed an effectful callback here, which another of its clauses names with a `!`",
                        source_name(symbols, function.name)
                    ),
                )
                .help("name the callback with a `!` in every clause that names it"));
            }
        }
    }
    Ok(())
}

/// Where an expression stands, which says whether an effect may be called
/// there.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Standing {
    /// At the top of a line of a body, or where such a line's value does.
    Alone,
    /// Inside an expression: an argument, an operand, a guard.
    Inside,
    /// On a line of a block that is itself inside an expression, which
    /// runs where, and whether, that expression works out the block.
    InBlockInside,
}

fn in_clause(module: ModuleId, clause: &h::Clause, symbols: &Symbols) -> Result<(), PassError> {
    let owner = Some(clause);
    let scope = Scope {
        module,
        effects: &clause.effects,
        symbols,
    };
    if let Some(guard) = &clause.guard {
        expr(scope, guard, owner, Standing::Inside)?;
    }
    for binding in &clause.body.bindings {
        expr(scope, &binding.value, owner, Standing::Alone)?;
    }
    expr(scope, &clause.body.result, owner, Standing::Alone)
}

/// What every expression of a clause is checked against: its module, the
/// callbacks its clause is handed, and the program's names.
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

/// An argument handed straight into a call: an effect named there, or a
/// callback the clause was handed, is handed on as a callback, which only an
/// effect may do; anything else is an expression inside the call.
fn argument(
    scope: Scope<'_>,
    argument: &h::Expr,
    owner: Option<&h::Clause>,
) -> Result<(), PassError> {
    let effect = match argument.kind {
        h::ExprKind::Global(name) if scope.symbols.text(name).ends_with('!') => Some(name),
        h::ExprKind::Local(local) => scope.callback(local),
        _ => None,
    };
    let Some(effect) = effect else {
        return expr(scope, argument, owner, Standing::Inside);
    };
    let effect_name = source_name(scope.symbols, effect);
    match owner.map(|clause| source_name(scope.symbols, clause.name)) {
        Some(owner) if owner.ends_with('!') => Ok(()),
        Some(owner) => Err(failure(
            scope.module,
            argument.span,
            format!("`{owner}` is pure, so it cannot hand on the effect `{effect_name}`"),
        )
        .help(format!(
            "a definition that hands on an effect is one: name it `{owner}!`, here and where it is called"
        ))),
        None => Err(failure(
            scope.module,
            argument.span,
            format!("a lambda cannot hand on the effect `{effect_name}`"),
        )
        .note("a lambda is pure; an effect takes an effectful callback as a parameter named with a `!`")
        .help("hand the effect to the call directly, rather than from inside a lambda")),
    }
}

/// `owner` is the definition whose clause holds `expression`, or nothing
/// inside a lambda, which is pure wherever it stands.
fn expr(
    scope: Scope<'_>,
    expression: &h::Expr,
    owner: Option<&h::Clause>,
    standing: Standing,
) -> Result<(), PassError> {
    let Scope {
        module, symbols, ..
    } = scope;
    let effect = |name: Symbol| symbols.text(name).ends_with('!');
    let within = |inner: &h::Expr, standing| expr(scope, inner, owner, standing);
    let called = |name| call(module, expression.span, name, owner, standing, symbols);
    let check_arguments = |arguments: &[h::Expr]| {
        arguments
            .iter()
            .try_for_each(|inner| argument(scope, inner, owner))
    };
    match &expression.kind {
        h::ExprKind::Global(name) if effect(*name) => Err(failure(
            module,
            expression.span,
            format!(
                "effect `{}` must be called and stand on its own",
                source_name(symbols, *name)
            ),
        )),
        // What `?` propagates, or `return` answers, stands where it does;
        // what `is` tests is worked out first, once, so it stands there too.
        h::ExprKind::Try(value) | h::ExprKind::Return(value) | h::ExprKind::Is(value, _) => {
            within(value, standing)
        }
        // A block's lines stand on their own where the block does, and its
        // answer where the block does. A block inside an expression is
        // worked out where, and only if, the expression works it out: on
        // the right of `&` or `|` on `Bool` perhaps not at all, so an
        // effect on one of its lines could be skipped.
        h::ExprKind::Block(body) => {
            let line = match standing {
                Standing::Alone => Standing::Alone,
                Standing::Inside | Standing::InBlockInside => Standing::InBlockInside,
            };
            for binding in &body.bindings {
                within(&binding.value, line)?;
            }
            within(&body.result, standing)
        }
        h::ExprKind::Call(head, arguments) => {
            match head.kind {
                h::ExprKind::Global(name) if effect(name) => called(name)?,
                // A callback the clause was handed, called as the effect it is.
                h::ExprKind::Local(local) if let Some(name) = scope.callback(local) => {
                    called(name)?;
                }
                _ => within(head, Standing::Inside)?,
            }
            check_arguments(arguments)
        }
        h::ExprKind::Method(receiver, name, _, arguments) => {
            if effect(*name) {
                called(*name)?;
            }
            within(receiver, Standing::Inside)?;
            check_arguments(arguments)
        }
        h::ExprKind::Member(_, name) => {
            if effect(*name) {
                called(*name)?;
            }
            expression.try_for_each_child(|inner| within(inner, Standing::Inside))
        }
        h::ExprKind::Lambda(_, body) => expr(scope, body, None, Standing::Inside),
        // An arm stands where the `is` does, as a branch does.
        h::ExprKind::Match(value, arms) => {
            within(value, standing)?;
            arms.iter().try_for_each(|arm| {
                if let Some(guard) = &arm.guard {
                    within(guard, Standing::Inside)?;
                }
                within(&arm.body, standing)
            })
        }
        // A condition is worked out first, once, and a branch is taken
        // after it: each stands where the `if` does.
        h::ExprKind::If(..) => expression.try_for_each_child(|inner| within(inner, standing)),
        _ => expression.try_for_each_child(|inner| within(inner, Standing::Inside)),
    }
}

fn call(
    module: ModuleId,
    span: crate::ast::Span,
    effect: Symbol,
    owner: Option<&h::Clause>,
    standing: Standing,
    symbols: &Symbols,
) -> Result<(), PassError> {
    let effect_name = source_name(symbols, effect);
    let named = owner.map(|clause| {
        (
            source_name(symbols, clause.name),
            clause.patterns.is_empty(),
        )
    });
    match named {
        Some((owner, _)) if owner.ends_with('!') => {}
        Some((owner, true)) => {
            return Err(failure(
                module,
                span,
                format!("`{owner}` is a value, so it cannot call the effect `{effect_name}`"),
            )
            .help(format!(
                "call `{effect_name}` in the effect that uses `{owner}`, and hand on what it answers"
            )));
        }
        Some((owner, false)) => {
            return Err(failure(
                module,
                span,
                format!("`{owner}` is pure, so it cannot call the effect `{effect_name}`"),
            )
            .help(format!(
                "a definition that calls an effect is one: name it `{owner}!`, here and where it is called"
            )));
        }
        None => {
            return Err(failure(
                module,
                span,
                format!("a lambda cannot call the effect `{effect_name}`"),
            )
            .note("a lambda is pure; an effect takes an effectful callback as a parameter named with a `!`")
            .help("write the walk as a recursive definition named with `!`, whose lines may call effects, or hand it an effect"));
        }
    }
    // An effect inside an expression would happen in an order the line's
    // reader must work out; standing alone, it happens where its line is.
    let error = || {
        failure(
            module,
            span,
            format!(
                "effect `{}` must stand on its own",
                source_name(symbols, effect)
            ),
        )
    };
    match standing {
        Standing::Alone => Ok(()),
        Standing::Inside => Err(error().label("inside an expression").help(
            "bind what it answers to a name on a line of its own, and use the name here",
        )),
        Standing::InBlockInside => Err(error()
            .label("on a line of a block inside an expression")
            .note("a block inside an expression is worked out where the expression works it out, and on the right of `&` or `|` perhaps not at all")
            .help("move the line out of the block, before the line the block is in")),
    }
}

fn source_name(symbols: &Symbols, symbol: Symbol) -> &str {
    let spelled = symbols.spelling(symbol);
    spelled
        .rsplit_once('.')
        .map_or(spelled, |(_, member)| member)
}
