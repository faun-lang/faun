//! Effects, the definitions spelled with a `!`: only another effect may
//! call one, and a call of one stands on a line of its own, so the order
//! effects happen in is the order their lines are written in.
//!
//! An effect may be passed an effectful callback, a parameter named with a
//! `!`, and calls it as it calls any effect. Only an effect hands one on: a
//! named effect, a callback it was itself passed, or a lambda that uses an
//! effect, passed straight into a call. Whether the parameter it is passed for
//! is a callback is checked once every call names its callee, in
//! `second_class`.

use crate::ast::{Arrow, Span};
use crate::declarations as n;
use crate::diagnostic::{PassError, Unplaced};
use crate::hir as h;
use crate::{ModuleId, Symbol, Symbols};

mod errors;

pub(crate) use errors::{CALLBACK_HELP, CALLBACK_NOTE, wrong_arrow};
use errors::{EffectError, EffectUse, Nesting, PureCode};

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
    let error = EffectError::WrongArrow {
        name: name.to_owned(),
    };
    Err(Unplaced::from(error).at(function.module, arrow.unwrap_or(signature.span)))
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
    let (expected, because) = match (declared, marked.next()) {
        (Some((Arrow::Pure, span)), Some((clause, effect))) => {
            let error = EffectError::WrongArrow {
                name: source_name(symbols, effect.name).to_owned(),
            };
            return Err(Unplaced::from(error).at(module, span).also(
                module,
                parameter_span(clause, at),
                "named as an effect here",
            ));
        }
        (Some((Arrow::Effect, span)), _) => (None, (span, "its type has `=>`".to_owned())),
        (None, Some((clause, effect))) => {
            let name = source_name(symbols, effect.name).to_owned();
            let because = format!("another clause names it `{name}`");
            (Some(name), (parameter_span(clause, at), because))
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
    let (span, label) = because;
    Err(Unplaced::from(EffectError::UnmarkedCallback { expected })
        .at(module, parameter_span(clause, at))
        .also(module, span, label))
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

/// Where an expression stands, which says whether an effect may be called
/// there.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Standing {
    /// At the top of a line of a body, or where such a line's value does.
    Alone,
    /// Inside an expression: an argument, an operand, a guard.
    Inside,
    /// On a line of a block that is itself inside an expression, which
    /// runs where, and whether, that expression evaluates the block.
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

/// An argument passed straight into a call: an effect named there, or a
/// callback the clause was passed, is forwarded as a callback, which only an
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

/// `owner` is the definition whose clause holds `expression`, or nothing
/// inside a lambda a pure definition holds, which can only be pure.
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
    let called = |effect| call(scope, expression.span, effect, owner, standing);
    let check_arguments = |arguments: &[h::Expr]| {
        arguments
            .iter()
            .try_for_each(|inner| argument(scope, inner, owner))
    };
    match &expression.kind {
        h::ExprKind::Global(name) if effect(*name) => {
            let error = EffectError::EffectAsValue {
                effect: source_name(symbols, *name).to_owned(),
            };
            Err(Unplaced::from(error).at(module, expression.span))
        }
        // What `?` propagates, or `return` answers, stands where it does;
        // what `is` tests is evaluated first, once, so it stands there too.
        h::ExprKind::Try(value) | h::ExprKind::Return(value) => within(value, standing),
        h::ExprKind::Is(test) => within(&test.value, standing),
        // A block's lines stand on their own where the block does, and its
        // answer where the block does. A block inside an expression is
        // evaluated where, and only if, the expression works it out: on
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
                // A callback the clause was passed, called as the effect it is.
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
        // A lambda's body runs where it is called, as a definition's does.
        h::ExprKind::Lambda(_, body) => {
            let owner = owner.filter(|clause| effect(clause.name));
            expr(scope, body, owner, Standing::Alone)
        }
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
        // A condition is evaluated first, once, and a branch is taken
        // after it: each stands where the `if` does.
        h::ExprKind::If(..) => expression.try_for_each_child(|inner| within(inner, standing)),
        _ => expression.try_for_each_child(|inner| within(inner, Standing::Inside)),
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
    owner: Option<&h::Clause>,
) -> Result<(), PassError> {
    let code = match owner {
        None => PureCode::Lambda,
        Some(clause) => {
            let name = source_name(scope.symbols, clause.name).to_owned();
            if name.ends_with('!') {
                return Ok(());
            }
            if clause.patterns.is_empty() {
                PureCode::Value(name)
            } else {
                PureCode::Function(name)
            }
        }
    };
    let error = EffectError::InPureCode {
        effect: source_name(scope.symbols, effect).to_owned(),
        by,
        code,
    };
    Err(Unplaced::from(error).at(scope.module, span))
}

fn call(
    scope: Scope<'_>,
    span: Span,
    effect: Symbol,
    owner: Option<&h::Clause>,
    standing: Standing,
) -> Result<(), PassError> {
    let by = EffectUse::Call;
    check_pure_code(scope, span, Use { effect, by }, owner)?;
    let nesting = match standing {
        Standing::Alone => return Ok(()),
        Standing::Inside => Nesting::Expression,
        Standing::InBlockInside => Nesting::Block,
    };
    let error = EffectError::NestedCall {
        effect: source_name(scope.symbols, effect).to_owned(),
        nesting,
    };
    Err(Unplaced::from(error).at(scope.module, span))
}

fn source_name(symbols: &Symbols, symbol: Symbol) -> &str {
    let spelled = symbols.spelling(symbol);
    spelled
        .rsplit_once('.')
        .map_or(spelled, |(_, member)| member)
}
