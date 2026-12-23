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
//! An effectful function, a named effect, a callback an effect was passed or
//! a lambda that uses either, goes only where its callee names the parameter with a `!`, so it
//! is called as an effect there and never where a pure function is free to
//! call it once, twice or not at all.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::collections::VecDeque;

use crate::ast::Arrow;
use crate::check::{CALLBACK_HELP, CALLBACK_NOTE, FUNCTION_USE_NOTE, Ty, View};

use crate::diagnostic::{Advised, PassError};
use crate::hir::LocalId;
use crate::specialize::{
    Clause, Definition, Expr, ExprKind, FunctionKey, Pattern, Program, TypeKind,
};
use crate::{ModuleId, Symbol, Symbols, typed};

/// Reject the first function value held anywhere but a call's argument,
/// and the first effectful one passed to a parameter that is no callback.
pub(crate) fn check(
    program: &Program,
    typed: &typed::Program,
    package: &[ModuleId],
    symbols: &Symbols,
) -> Result<(), PassError> {
    check_function_values(program, package)?;
    first_effect_misplaced(program, typed, symbols)
}

/// Reject the first effectful function passed to a parameter whose type does
/// not have `=>`.
fn first_effect_misplaced(
    program: &Program,
    typed: &typed::Program,
    symbols: &Symbols,
) -> Result<(), PassError> {
    // The program holds every function it calls.
    let called: HashSet<Symbol> = program.functions.iter().map(|it| it.key.name).collect();
    let declared: HashMap<Symbol, Arrows> = typed
        .functions
        .iter()
        .filter(|function| called.contains(&function.name))
        .filter_map(|function| Some((function.name, Arrows::of_function(function)?)))
        .collect();
    for function in &program.functions {
        let Definition::Body(clauses) = &function.definition else {
            continue;
        };
        for clause in clauses {
            let mut passing = Passing {
                declared: &declared,
                clause,
                symbols,
                callbacks: HashMap::default(),
            };
            if let Some(arrows) = declared.get(&function.key.name) {
                passing.bind(&clause.patterns, &arrows.parameters);
            }
            let mut found = Ok(());
            for expression in clause.exprs() {
                expression.for_each_within(&mut |inner| {
                    if found.is_ok() {
                        found = passing.call(inner);
                    }
                });
            }
            found?;
        }
    }
    Ok(())
}

/// The arrow of a function's type, and of each function it takes. A
/// parameter that is no function, or a type variable, has none: what goes
/// there is pure.
#[derive(Clone)]
struct Arrows {
    arrow: Arrow,
    parameters: Vec<Option<Self>>,
}

impl Arrows {
    fn of_type(ty: Ty) -> Option<Self> {
        let View::Function(parameters, _) = ty.view() else {
            return None;
        };
        Some(Self {
            arrow: ty.arrow(),
            parameters: parameters.iter().map(|ty| Self::of_type(*ty)).collect(),
        })
    }

    /// With no signature, a clause's `!` says which callback is an effect.
    fn of_function(function: &typed::Function) -> Option<Self> {
        let mut arrows = Self::of_type(function.scheme.ty)?;
        let typed::Definition::Body(clauses) = &function.definition else {
            return Some(arrows);
        };
        for clause in clauses {
            for (pattern, taken) in clause.patterns.iter().zip(&mut arrows.parameters) {
                if let typed::Pattern::Bind(local) = pattern
                    && clause.effects.iter().any(|effect| effect.local == *local)
                    && let Some(taken) = taken
                {
                    taken.arrow = Arrow::Effect;
                }
            }
        }
        Some(arrows)
    }

    fn parameter(arrows: Option<&Self>, at: usize) -> Option<&Self> {
        arrows?.parameters.get(at)?.as_ref()
    }

    fn is_effect(arrows: Option<&Self>) -> bool {
        arrows.is_some_and(|arrows| arrows.arrow == Arrow::Effect)
    }

    /// Whether `passed` may go where `taken` is asked for: it is pure unless
    /// an effect may go there, and takes every callback it may be handed.
    fn fits(passed: Option<&Self>, taken: Option<&Self>) -> bool {
        (Self::is_effect(taken) || !Self::is_effect(passed))
            && (0..taken.map_or(0, |taken| taken.parameters.len()))
                .all(|at| Self::fits(Self::parameter(taken, at), Self::parameter(passed, at)))
    }
}

/// The functions a clause passes on.
struct Passing<'a> {
    declared: &'a HashMap<Symbol, Arrows>,
    clause: &'a Clause,
    symbols: &'a Symbols,
    /// The callbacks the clause and its lambdas were passed.
    callbacks: HashMap<LocalId, Arrows>,
}

impl Passing<'_> {
    fn bind(&mut self, patterns: &[Pattern], taken: &[Option<Arrows>]) {
        for (pattern, taken) in patterns.iter().zip(taken) {
            if let (Pattern::Bind(local), Some(taken)) = (pattern, taken) {
                self.callbacks.insert(*local, taken.clone());
            }
        }
    }

    /// Check a call's arguments, and note what its lambdas are passed before
    /// their bodies are checked.
    fn call(&mut self, call: &Expr) -> Result<(), PassError> {
        let (callee, taking, arguments) = match &call.kind {
            ExprKind::DirectCall(key, arguments) => (
                format!("`{}`", spelled(self.symbols, key.name)),
                self.declared.get(&key.name).cloned(),
                arguments,
            ),
            ExprKind::Invoke(head, arguments, _) => (
                "this callback".to_owned(),
                self.function(head).cloned(),
                arguments,
            ),
            _ => return Ok(()),
        };
        for (at, argument) in arguments.iter().enumerate() {
            let taken = Arrows::parameter(taking.as_ref(), at);
            self.argument(&callee, argument, taken)?;
        }
        Ok(())
    }

    fn argument(
        &mut self,
        callee: &str,
        argument: &Expr,
        taken: Option<&Arrows>,
    ) -> Result<(), PassError> {
        let refused = |message: String| {
            Err(located(argument, &message)
                .note(CALLBACK_NOTE)
                .help(CALLBACK_HELP))
        };
        if let ExprKind::Lambda(_, patterns, body, _) = &argument.kind {
            if !Arrows::is_effect(taken)
                && let Some(effect) = self.effect_used(body)
            {
                let effect = spelled(self.symbols, effect);
                return refused(format!(
                    "{callee} cannot take a lambda that uses the effect `{effect}`"
                ));
            }
            return self.lambda(argument, patterns, taken);
        }
        if !Arrows::is_effect(taken)
            && let Some(effect) = self.named_effect(argument)
        {
            let effect = spelled(self.symbols, effect);
            return refused(format!("{callee} cannot take the effect `{effect}`"));
        }
        if Arrows::fits(self.function(argument), taken) {
            return Ok(());
        }
        Err(located(
            argument,
            "this function cannot take the effect it is passed",
        )
        .label(format!("{callee} passes it an effect"))
        .note(CALLBACK_NOTE))
    }

    /// A lambda names a callback with a `!` where it is passed an effect.
    fn lambda(
        &mut self,
        lambda: &Expr,
        patterns: &[Pattern],
        taken: Option<&Arrows>,
    ) -> Result<(), PassError> {
        for (at, pattern) in patterns.iter().enumerate() {
            let Pattern::Bind(local) = pattern else {
                continue;
            };
            let is_marked = self.marked(*local).is_some();
            let is_effect = Arrows::is_effect(Arrows::parameter(taken, at));
            if is_effect && !is_marked {
                return Err(
                    located(lambda, "this lambda's callback needs a `!` in its name")
                        .note("the callback's type has `=>`"),
                );
            }
            if is_marked && !is_effect {
                return Err(located(
                    lambda,
                    "this lambda's callback cannot have a `!` in its name",
                )
                .note("the callback's type has no `=>`"));
            }
        }
        if let Some(taken) = taken {
            self.bind(patterns, &taken.parameters);
        }
        Ok(())
    }

    fn function(&self, expression: &Expr) -> Option<&Arrows> {
        match &expression.kind {
            ExprKind::Function(key, _) => self.declared.get(&key.name),
            ExprKind::Local(local) => self.callbacks.get(local),
            _ => None,
        }
    }

    fn marked(&self, local: LocalId) -> Option<Symbol> {
        let mut effects = self.clause.effects.iter();
        effects
            .find(|effect| effect.local == local)
            .map(|effect| effect.name)
    }

    /// The effect `expression` names: a definition, or a callback.
    fn named_effect(&self, expression: &Expr) -> Option<Symbol> {
        match &expression.kind {
            ExprKind::Function(key, _) if self.is_effect(key) => Some(key.name),
            ExprKind::Local(local) => self.marked(*local),
            _ => None,
        }
    }

    fn is_effect(&self, key: &FunctionKey) -> bool {
        self.symbols.text(key.name).ends_with('!')
    }

    /// The first effect a lambda's body calls or passes on.
    fn effect_used(&self, body: &Expr) -> Option<Symbol> {
        let mut used = None;
        body.for_each_within(&mut |inner| {
            let effect = match &inner.kind {
                ExprKind::DirectCall(key, _) if self.is_effect(key) => Some(key.name),
                _ => self.named_effect(inner),
            };
            used = used.or(effect);
        });
        used
    }
}

/// What a definition is called where it is written: its last name.
fn spelled(symbols: &Symbols, name: Symbol) -> &str {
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

/// An error in `callee`, placed at the nearest call written in `package` if
/// the definition is outside the package or is passed the function: a generic
/// definition is wrong only for a call that passes one.
fn blamed(
    program: &Program,
    package: &[ModuleId],
    callee: &FunctionKey,
    error: PassError,
) -> PassError {
    let site = error.at;
    let is_passed_function = callee
        .signature
        .parameters
        .iter()
        .any(|ty| matches!(ty.kind(), TypeKind::Function(_)));
    if package.contains(&site.module) && !is_passed_function {
        return error;
    }
    let callers = callers(program);
    let mut seen: HashSet<_> = std::iter::once(callee).collect();
    let mut waiting = VecDeque::from([callee]);
    while let Some(callee) = waiting.pop_front() {
        for &CallSite { caller, call } in callers.get(callee).into_iter().flatten() {
            if package.contains(&call.module) {
                let mut blamed = located(call, "this call cannot pass a function").also(
                    site.module,
                    site.span,
                    "the function is used as a value here",
                );
                blamed.advice.notes = error.advice.notes;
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
                .label("this reads a function from a value")
                .note(FUNCTION_USE_NOTE),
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
            "this definition is a value, not a function",
        ));
    }
    if position == Position::Value {
        return Err(
            located(expression, "this function cannot be used as a value").note(FUNCTION_USE_NOTE),
        );
    }
    Ok(())
}

fn located(expression: &Expr, message: &str) -> PassError {
    PassError::at(expression.module, expression.span, message)
}
