//! Checks that functions are only passed to calls.
//!
//! Faun's functions are higher-order but second-class, as in Ori. A named
//! function or a lambda can be passed directly to a call, and nothing else. It
//! can't be bound with `=`, returned or stored in data. Every value is
//! therefore first-order data, and the target of every call is known.
//!
//! The check runs on the specialized program, where every type is concrete. If
//! a caller uses a function for a type variable, the error is found where the
//! generic code would store that function. If that code is in a dependency, the
//! error marks the call in the package that passed the function.
//!
//! A parameter that accepts an effect is named with a `!`, and its function
//! calls it as an effect. A pure function can be called once, twice or not at
//! all, so an effect can't be passed where a pure function is expected. An
//! effect here is a named effect, a callback that is itself an effect, or a
//! lambda that uses either.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::collections::VecDeque;

use crate::ast::Arrow;
use crate::check::{Ty, View};

use crate::diagnostic::{Message, PassError};
use crate::hir::LocalId;
use crate::specialize::{
    Clause, Definition, Expr, ExprKind, FunctionKey, Pattern, Program, TypeKind,
};
use crate::{ModuleId, Symbol, Symbols, typed};
use faun_diagnostics::functions::{self, Callee};

/// Rejects the first function value outside a call's arguments, and the first
/// effect passed to a parameter that accepts only pure functions.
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
    // `program.functions` contains every function that the program calls.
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

/// The arrow of a function's type, and the arrows of the functions it takes. A
/// parameter that isn't a function, or whose type is a variable, has none, and
/// an effect can't be passed to it.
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

    /// If a definition has no signature, only the `!` in its clauses shows that
    /// a callback is an effect.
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

    /// Returns whether the function `passed` can go to the parameter `taken`.
    /// An effect needs a parameter that accepts one.
    ///
    /// The callbacks that `taken` may be called with must fit the parameters of
    /// `passed` in the same way.
    fn fits(passed: Option<&Self>, taken: Option<&Self>) -> bool {
        (Self::is_effect(taken) || !Self::is_effect(passed))
            && (0..taken.map_or(0, |taken| taken.parameters.len()))
                .all(|at| Self::fits(Self::parameter(taken, at), Self::parameter(passed, at)))
    }
}

/// Checks the functions that one clause passes to calls.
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

    /// Checks the arguments of a call. This also records the callbacks that its
    /// lambdas take, before the bodies of those lambdas are checked.
    fn call(&mut self, call: &Expr) -> Result<(), PassError> {
        let (callee, taking, arguments) = match &call.kind {
            ExprKind::DirectCall(key, arguments) => (
                Callee::Definition(spelled(self.symbols, key.name)),
                self.declared.get(&key.name).cloned(),
                arguments,
            ),
            ExprKind::Invoke(head, arguments, _) => {
                (Callee::Callback, self.function(head).cloned(), arguments)
            }
            _ => return Ok(()),
        };
        for (at, argument) in arguments.iter().enumerate() {
            let taken = Arrows::parameter(taking.as_ref(), at);
            self.argument(callee, argument, taken)?;
        }
        Ok(())
    }

    fn argument(
        &mut self,
        callee: Callee<'_>,
        argument: &Expr,
        taken: Option<&Arrows>,
    ) -> Result<(), PassError> {
        if let ExprKind::Lambda(_, rows, body, _) = &argument.kind {
            if !Arrows::is_effect(taken)
                && let Some(effect) = self.effect_used(body)
            {
                let effect = spelled(self.symbols, effect);
                return refused(argument, functions::lambda_with_effect(callee, effect));
            }
            for row in rows {
                self.lambda(argument, &row.patterns, taken)?;
            }
            return Ok(());
        }
        if !Arrows::is_effect(taken)
            && let Some(effect) = self.named_effect(argument)
        {
            let effect = spelled(self.symbols, effect);
            return refused(argument, functions::effect_as_argument(callee, effect));
        }
        if Arrows::fits(self.function(argument), taken) {
            return Ok(());
        }
        refused(argument, functions::effect_from_callee(callee))
    }

    /// Checks that a lambda names a callback with a `!` exactly when it is
    /// passed an effect.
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
                return refused(lambda, functions::unmarked_callback());
            }
            if is_marked && !is_effect {
                return refused(lambda, functions::marked_callback());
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

/// Returns the last part of a definition's name, such as `map` for `List.map`.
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

/// Moves an error in `callee` to the nearest call in `package` that leads
/// there, if the code is outside the package.
///
/// The error also moves if `callee` is passed a function. A generic definition
/// is wrong only for the calls that pass a function to it.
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
                return functions::passed_function(call.site(), error);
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

/// Returns the calls of each definition.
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
            if let ExprKind::Lambda(_, rows, ..) = &inner.kind {
                for row in rows {
                    pass(&row.patterns);
                }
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

/// Checks the functions inside an expression. A function is allowed only as the
/// head or an argument of a call, so no line of a block can be one.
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
        return refused(expression, functions::stored_function());
    }
    match &expression.kind {
        ExprKind::DirectCall(..) | ExprKind::Invoke(..) => {
            expression.try_for_each_child(|inner| value(inner, Position::Call, passed))
        }
        ExprKind::Widen(inner) => value(inner, position, passed),
        _ => expression.try_for_each_child(|inner| value(inner, Position::Value, passed)),
    }
}

/// Rejects a function outside a call. A function without parameters is always
/// rejected, because a definition without parameters is a value.
fn placed(expression: &Expr, position: Position) -> Result<(), PassError> {
    let TypeKind::Function(signature) = expression.ty.kind() else {
        return Ok(());
    };
    if signature.parameters.is_empty() {
        return refused(expression, functions::value_as_function());
    }
    if position == Position::Value {
        return refused(expression, functions::function_as_value());
    }
    Ok(())
}

fn refused(expression: &Expr, message: Message) -> Result<(), PassError> {
    Err(message.at(expression.module, expression.span))
}
