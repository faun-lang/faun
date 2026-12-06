//! Functions are higher-order but second-class, as in Ori: a named function
//! or a lambda is passed straight into a call, and nothing else. It is never
//! bound with `=`, answered, or stored in data, so every value a program
//! holds is first-order data and every call a static edge.
//!
//! Checked on the specialized program, where every type is concrete: a type
//! variable a caller fills with a function is caught where the function
//! would be held. Where that is outside the package, in a definition it
//! depends on, the package's call that passed the function on is blamed.
//!
//! An effectful function, a named effect or a callback an effect was
//! passed, goes only where its callee names the parameter with a `!`, so it
//! is called as an effect there and never where a pure function is free to
//! call it once, twice or not at all.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::collections::VecDeque;

use crate::ModuleId;
use crate::context::Context;
use crate::diagnostic::{Advised, Diagnostic, PassError};
use crate::hir::LocalId;
use crate::specialize::{
    Clause, Definition, Expr, ExprKind, FunctionKey, Pattern, Program, TypeKind,
};

/// Reject the first function value held anywhere but a call's argument,
/// and the first effectful one passed to a parameter that is no callback.
pub(crate) fn check(program: &Program, cx: &Context) -> Result<(), Diagnostic> {
    check_function_values(program, &cx.package)
        .and_then(|()| first_effect_misplaced(program, &cx.package, &cx.symbols))
        .map_err(|error| cx.to_diagnostic(error))
}

/// Reject the first effectful function passed to a parameter its callee
/// does not name with a `!`.
fn first_effect_misplaced(
    program: &Program,
    package: &[ModuleId],
    symbols: &crate::Symbols,
) -> Result<(), PassError> {
    let callbacks = callback_parameters(program);
    for function in &program.functions {
        let Definition::Body(clauses) = &function.definition else {
            continue;
        };
        for clause in clauses {
            misplaced_in(clause, &callbacks, symbols)
                .map_err(|error| blamed(program, package, &function.key, error))?;
        }
    }
    Ok(())
}

/// Where each definition takes an effectful callback, by position among
/// its parameters.
fn callback_parameters(program: &Program) -> HashMap<&FunctionKey, HashSet<usize>> {
    program
        .functions
        .iter()
        .map(|function| {
            let at = match &function.definition {
                Definition::Body(clauses) => clauses
                    .iter()
                    .flat_map(|clause| clause.effects.iter().map(|effect| effect.at))
                    .collect(),
                Definition::External(_) => HashSet::default(),
            };
            (&function.key, at)
        })
        .collect()
}

/// The first effectful function `clause` hands to a parameter its callee
/// does not take one at: a named effect, or a callback the clause was
/// itself passed.
fn misplaced_in(
    clause: &Clause,
    callbacks: &HashMap<&FunctionKey, HashSet<usize>>,
    symbols: &crate::Symbols,
) -> Result<(), PassError> {
    let mut found = Ok(());
    for expression in clause.exprs() {
        expression.for_each_within(&mut |call| {
            let ExprKind::DirectCall(callee, arguments) = &call.kind else {
                return;
            };
            for (at, argument) in arguments.iter().enumerate() {
                let effectful = match &argument.kind {
                    ExprKind::Function(key, _) => symbols.text(key.name).ends_with('!'),
                    ExprKind::Local(local) => {
                        clause.effects.iter().any(|effect| effect.local == *local)
                    }
                    _ => false,
                };
                let taken = callbacks
                    .get(callee)
                    .is_some_and(|taking| taking.contains(&at));
                if effectful && !taken && found.is_ok() {
                    found = Err(located(
                        argument,
                        &format!(
                            "`{}` does not accept an effectful callback here",
                            spelled(symbols, callee.name)
                        ),
                    )
                    .note("effectful callback parameters end in `!`, as in `each!(list, visit!)`")
                    .help("pass this callback to an effect whose callback parameter ends in `!`"));
                }
            }
        });
    }
    found
}

/// What a definition is called where it is written: its last name.
fn spelled(symbols: &crate::Symbols, name: crate::Symbol) -> &str {
    let spelled = symbols.spelling(name);
    spelled
        .rsplit_once('.')
        .map_or(spelled, |(_, member)| member)
}

fn check_function_values(program: &Program, package: &[ModuleId]) -> Result<(), PassError> {
    for function in &program.functions {
        let Definition::Body(clauses) = &function.definition else {
            continue;
        };
        for clause in clauses {
            let passed = passed_locals(clause);
            if let Err(error) = clause
                .exprs()
                .try_for_each(|expression| value(expression, Position::Value, &passed))
            {
                return Err(blamed(program, package, &function.key, error));
            }
        }
    }
    Ok(())
}

/// An error in `callee`, placed at the first call written in `package`
/// on the way to it where it is outside the package, since that call
/// forwarded the function; where it would be held is shown beside it.
fn blamed(
    program: &Program,
    package: &[ModuleId],
    callee: &FunctionKey,
    error: PassError,
) -> PassError {
    let Some(site) = error.at else {
        return error;
    };
    if package.contains(&site.module) {
        return error;
    }
    let callers = callers(program);
    let mut seen: HashSet<_> = std::iter::once(callee).collect();
    let mut waiting = VecDeque::from([callee]);
    while let Some(callee) = waiting.pop_front() {
        for &CallSite { caller, call } in callers.get(callee).into_iter().flatten() {
            if package.contains(&call.module) {
                let mut blamed = located(call, &error.message)
                    .label("this call passes a function that would be stored");
                blamed.advice.notes = error.advice.notes;
                blamed.secondary.push(crate::diagnostic::SiteLabel {
                    site,
                    text: "this function would be stored here".to_owned(),
                });
                return blamed;
            }
            if seen.insert(caller) {
                waiting.push_back(caller);
            }
        }
    }
    error
}

struct CallSite<'a> {
    caller: &'a FunctionKey,
    call: &'a Expr,
}

/// Every call naming a definition, by the definition it names: the caller
/// and the call.
fn callers(program: &Program) -> HashMap<&FunctionKey, Vec<CallSite<'_>>> {
    let mut callers: HashMap<_, Vec<_>> = HashMap::default();
    for function in &program.functions {
        let Definition::Body(clauses) = &function.definition else {
            continue;
        };
        for expression in clauses.iter().flat_map(Clause::exprs) {
            expression.for_each_within(&mut |call| {
                if let ExprKind::DirectCall(callee, _) = &call.kind {
                    callers.entry(callee).or_default().push(CallSite {
                        caller: &function.key,
                        call,
                    });
                }
            });
        }
    }
    callers
}

/// The locals that are whole parameters, of the clause or of a lambda in it.
fn passed_locals(clause: &Clause) -> HashSet<LocalId> {
    let mut locals = HashSet::default();
    let mut pass = |patterns: &[Pattern]| {
        for pattern in patterns {
            if let Pattern::Bind(local) | Pattern::As(local, _) = pattern {
                locals.insert(*local);
            }
        }
    };
    pass(&clause.patterns);
    for expression in clause.exprs() {
        expression.for_each_within(&mut |inner| {
            if let ExprKind::Lambda(_, patterns, ..) = &inner.kind {
                pass(patterns);
            }
        });
    }
    locals
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Position {
    Call,
    Value,
}

/// Check a function value where a call may use it as its head or argument.
/// A block answers a value: a function stands in none of its lines.
fn value(
    expression: &Expr,
    position: Position,
    passed: &HashSet<LocalId>,
) -> Result<(), PassError> {
    placed(expression, position)?;
    if let (ExprKind::Local(local), TypeKind::Function(_)) =
        (&expression.kind, expression.ty.kind())
        && !passed.contains(local)
    {
        return Err(
            located(expression, "this function cannot be stored in a value")
                .label("taken out of a value here")
                .note("a function can only be passed to a call"),
        );
    }
    match &expression.kind {
        ExprKind::DirectCall(..) | ExprKind::Invoke(..) => {
            expression.try_for_each_child(|inner| value(inner, Position::Call, passed))
        }
        ExprKind::Widen(inner) => value(inner, position, passed),
        _ => expression.try_for_each_child(|inner| value(inner, Position::Value, passed)),
    }
}

/// A function, which may only go straight into a call, and never one with
/// no parameters, which is a value.
fn placed(expression: &Expr, position: Position) -> Result<(), PassError> {
    let TypeKind::Function(signature) = expression.ty.kind() else {
        return Ok(());
    };
    if signature.parameters.is_empty() {
        return Err(located(
            expression,
            "a definition with no parameters is a value, reached by its name",
        ));
    }
    if position == Position::Value {
        return Err(located(
            expression,
            "a function may only be passed straight into a call",
        )
        .note("a function cannot be bound, returned, or stored"));
    }
    Ok(())
}

fn located(expression: &Expr, message: &str) -> PassError {
    PassError::at(expression.module, expression.span, message)
}
