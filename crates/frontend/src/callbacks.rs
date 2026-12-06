//! Specialize each definition for the callbacks it is handed, as Ori does.
//!
//! Functions are second class, so every function value is known where it
//! is passed: a global, a constructor, a lambda written there, or a callback
//! the caller was itself handed. A definition taking a function is made
//! once for each set of callbacks it is called with, and calling its
//! function parameter becomes a direct call of the callback. A lambda
//! becomes a definition of its own, taking what it reads from where it was
//! written ahead of its parameters; what a callback reads travels as
//! arguments in place of the function parameter, so no function value is
//! left for the program to hold.
//!
//! The call graph that remains says exactly which definition calls which:
//! in `bytes.count(|b| vowels.contains(b))` the lambda's body is called
//! directly, rather than through one `apply` shared by every function of a
//! type, so inlining and range analysis read the callback's own code.
//!
//! What cannot be made finitely is refused: a recursive call that wraps the
//! callback it was handed in a lambda of its own and hands that on, so each
//! round asks for one more definition.

// The passes over expressions are cohesive exhaustive matches, kept whole
// so a new kind of expression shows where it is missed.
#![allow(clippy::too_many_lines)]

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::collections::{BTreeMap, VecDeque};

use crate::Symbol;
use crate::context::Context;
use crate::diagnostic::{Advised, Diagnostic, PassError};
use crate::first_order as d;
use crate::hir::{LocalId, SiteId};
use crate::specialize::{
    Body, Clause, Definition, Expr, ExprKind, Function, FunctionKey, Instance, Pattern, Program,
    Signature, Type, TypeKind,
};

/// Replace every function value in `program` with the callbacks it stands
/// for, specializing each definition taking one for each set it is handed.
///
/// Return first-order IR directly. The input must have passed
/// [`crate::second_class::check`]; source sites identify lambdas even when
/// generated lambdas share a diagnostic span. Failure exposes no partial output.
pub(crate) fn lower(program: Program, cx: &Context) -> Result<d::Program, Diagnostic> {
    first_order(program).map_err(|error| cx.to_diagnostic(error))
}

fn first_order(program: Program) -> Result<d::Program, PassError> {
    let mut pass = Callbacks::new(&program);
    let mut functions = Vec::with_capacity(program.functions.len());
    for function in &program.functions {
        if takes_function(&function.key) {
            continue;
        }
        let frame = Frame::written(function.key.clone(), function);
        functions.push(pass.function(function.key.clone(), function, &frame, &[])?);
    }
    while let Some((source, callbacks, key)) = pass.queue.pop_front() {
        functions.push(pass.instance(&source, &callbacks, key)?);
    }
    Ok(d::Program {
        entry: program.entry,
        functions,
        data: program.data,
    })
}

/// What a function value is, where it is known.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Callback {
    Function(FunctionKey),
    /// A constructor, and the function type it is used at.
    Constructor(Symbol, Type),
    Lambda(Box<LambdaCallback>),
}

/// A lambda written in `owner` at `site`, for the callbacks its function
/// captures are.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct LambdaCallback {
    owner: FunctionKey,
    site: SiteId,
    callbacks: Vec<Callback>,
}

impl Callback {
    /// Whether the lambda written at `site` in `owner` is this callback or
    /// among the callbacks it holds, as a callback wrapping one it was
    /// handed is.
    fn contains_lambda(&self, owner: &FunctionKey, site: SiteId) -> bool {
        let Self::Lambda(lambda) = self else {
            return false;
        };
        (lambda.owner == *owner && lambda.site == site)
            || lambda
                .callbacks
                .iter()
                .any(|callback| callback.contains_lambda(owner, site))
    }
}

/// What a definition is made from: one written, or a lambda written in one.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Source {
    Written(FunctionKey),
    Lambda(FunctionKey, SiteId),
}

/// A lambda as written: its parameters, its body and its function type.
struct LambdaSite<'a> {
    patterns: &'a [Pattern],
    body: &'a Expr,
    ty: &'a Type,
}

/// A definition being made: the definition its body was written in, the
/// callback and carried locals of each of its function locals, and the
/// next local no one has.
struct Frame {
    owner: FunctionKey,
    functions: HashMap<LocalId, CallbackValue<LocalCapture>>,
    next: u32,
}

struct CallbackValue<T> {
    callback: Callback,
    carried: Vec<T>,
}

struct LocalCapture {
    local: LocalId,
    ty: Type,
}

impl Frame {
    fn written(owner: FunctionKey, function: &Function) -> Self {
        let mut highest = 0;
        if let Definition::Body(clauses) = &function.definition {
            for clause in clauses {
                highest = highest.max(clause_highest(clause));
            }
        }
        Self {
            owner,
            functions: HashMap::default(),
            next: highest + 1,
        }
    }

    /// A frame for another clause of the same definition.
    fn again(&self) -> Self {
        Self {
            owner: self.owner.clone(),
            functions: HashMap::default(),
            next: self.next,
        }
    }

    /// Fresh locals for what `callback` carries.
    fn carry(&mut self, callback: &Callback, lambdas: &Lambdas) -> Vec<LocalCapture> {
        carried(callback, lambdas)
            .into_iter()
            .map(|ty| {
                let local = LocalId(self.next);
                self.next += 1;
                LocalCapture { local, ty }
            })
            .collect()
    }

    /// The parameters taking what `callback` carries in place of the
    /// function `pattern` took, which names it here, if it names it.
    fn bind(
        &mut self,
        pattern: &Pattern,
        callback: &Callback,
        lambdas: &Lambdas,
        parameters: &mut Vec<Pattern>,
    ) {
        let carried = self.carry(callback, lambdas);
        if let Pattern::Bind(local) | Pattern::As(local, _) = pattern {
            parameters.extend(carried.iter().map(|capture| Pattern::Bind(capture.local)));
            self.functions.insert(
                *local,
                CallbackValue {
                    callback: callback.clone(),
                    carried,
                },
            );
        } else {
            parameters.extend(carried.iter().map(|_| Pattern::Wild));
        }
    }
}

/// What a call hands on: the callbacks among its arguments, in order, and
/// the arguments with what each carries in its place.
struct CallArguments {
    callbacks: Vec<Callback>,
    arguments: Vec<d::Expr>,
}

impl CallArguments {
    fn types(&self) -> Vec<Type> {
        self.arguments.iter().map(|each| each.ty).collect()
    }
}

type Lambdas<'a> = HashMap<(FunctionKey, SiteId), LambdaSite<'a>>;

struct Callbacks<'a> {
    functions: HashMap<&'a FunctionKey, &'a Function>,
    lambdas: Lambdas<'a>,
    instances: HashMap<(Source, Vec<Callback>), FunctionKey>,
    queue: VecDeque<(Source, Vec<Callback>, FunctionKey)>,
    next: u32,
}

impl<'a> Callbacks<'a> {
    fn new(program: &'a Program) -> Self {
        let mut lambdas = HashMap::default();
        for function in &program.functions {
            let Definition::Body(clauses) = &function.definition else {
                continue;
            };
            for clause in clauses {
                let mut found = |expression: &'a Expr| {
                    if let ExprKind::Lambda(site, patterns, body, _) = &expression.kind {
                        lambdas
                            .entry((function.key.clone(), *site))
                            .or_insert(LambdaSite {
                                patterns,
                                body,
                                ty: &expression.ty,
                            });
                    }
                };
                for expression in clause.exprs() {
                    expression.for_each_within(&mut found);
                }
            }
        }
        Self {
            functions: program
                .functions
                .iter()
                .map(|function| (&function.key, function))
                .collect(),
            lambdas,
            instances: HashMap::default(),
            queue: VecDeque::new(),
            next: 0,
        }
    }

    /// The definition `source` makes for `callbacks`, asked for once.
    fn request(
        &mut self,
        source: Source,
        callbacks: Vec<Callback>,
        signature: Signature,
    ) -> FunctionKey {
        if let Some(key) = self.instances.get(&(source.clone(), callbacks.clone())) {
            return key.clone();
        }
        self.next += 1;
        let (name, instance) = match &source {
            Source::Written(key) => (key.name, Instance::Called(self.next)),
            Source::Lambda(owner, _) => (owner.name, Instance::Lambda(self.next)),
        };
        let key = FunctionKey {
            name,
            signature,
            instance,
        };
        self.instances
            .insert((source.clone(), callbacks.clone()), key.clone());
        self.queue.push_back((source, callbacks, key.clone()));
        key
    }

    /// Make the definition `key` from `source` for `callbacks`.
    fn instance(
        &mut self,
        source: &Source,
        callbacks: &[Callback],
        key: FunctionKey,
    ) -> Result<d::Function, PassError> {
        match source {
            Source::Written(written) => {
                let function = self.functions[written];
                let frame = Frame::written(written.clone(), function);
                self.function(key, function, &frame, callbacks)
            }
            Source::Lambda(owner, site) => self.lambda(key, owner, *site, callbacks),
        }
    }

    /// `function`'s clauses as `key`, each function parameter replaced by
    /// what the next of `callbacks` carries.
    fn function(
        &mut self,
        key: FunctionKey,
        function: &Function,
        frame: &Frame,
        callbacks: &[Callback],
    ) -> Result<d::Function, PassError> {
        let written = match &function.definition {
            Definition::External(provider) => {
                return Ok(d::Function {
                    key,
                    definition: d::Definition::External(*provider),
                });
            }
            Definition::Body(clauses) => clauses,
        };
        let parameters = &function.key.signature.parameters;
        let mut clauses = Vec::with_capacity(written.len());
        for clause in written {
            let mut frame = frame.again();
            let mut provided = callbacks.iter();
            let mut patterns = Vec::with_capacity(clause.patterns.len());
            for (pattern, ty) in clause.patterns.iter().zip(parameters) {
                if matches!(ty.kind(), TypeKind::Function(..)) {
                    let callback = provided
                        .next()
                        .ok_or_else(|| internal("a callback for each function parameter"))?;
                    frame.bind(pattern, callback, &self.lambdas, &mut patterns);
                } else {
                    patterns.push(pattern.clone());
                }
            }
            clauses.push(d::Clause {
                patterns,
                // Each callback is now a direct call of the definition it was.
                effects: Vec::new(),
                guard: clause
                    .guard
                    .as_ref()
                    .map(|guard| self.expr(&mut frame, guard))
                    .transpose()?,
                body: self.body(&mut frame, &clause.body)?,
            });
        }
        Ok(d::Function {
            key,
            definition: d::Definition::Body(clauses),
        })
    }

    /// The lambda written at `site` in `owner` as `key`: what it reads from
    /// where it was written first, then its parameters, a function among
    /// either replaced by what the next of `callbacks` carries.
    fn lambda(
        &mut self,
        key: FunctionKey,
        owner: &FunctionKey,
        site: SiteId,
        callbacks: &[Callback],
    ) -> Result<d::Function, PassError> {
        let lambda = &self.lambdas[&(owner.clone(), site)];
        let (patterns, body, ty) = (lambda.patterns, lambda.body, lambda.ty);
        let captures = captures(patterns, body);
        let mut highest = expr_highest(body);
        for pattern in patterns {
            pattern.for_each_bound(&mut |local| highest = highest.max(local.0));
        }
        for LocalCapture { local, .. } in &captures {
            highest = highest.max(local.0);
        }
        let mut frame = Frame {
            owner: owner.clone(),
            functions: HashMap::default(),
            next: highest + 1,
        };
        let mut provided = callbacks.iter();
        let mut parameters = Vec::new();
        for LocalCapture { local, ty } in &captures {
            if matches!(ty.kind(), TypeKind::Function(..)) {
                let callback = provided
                    .next()
                    .ok_or_else(|| internal("a callback for each function capture"))?;
                frame.bind(
                    &Pattern::Bind(*local),
                    callback,
                    &self.lambdas,
                    &mut parameters,
                );
            } else {
                parameters.push(Pattern::Bind(*local));
            }
        }
        let TypeKind::Function(signature) = ty.kind() else {
            return Err(internal("a lambda of a function type"));
        };
        for (pattern, ty) in patterns.iter().zip(&signature.parameters) {
            if matches!(ty.kind(), TypeKind::Function(..)) {
                let callback = provided
                    .next()
                    .ok_or_else(|| internal("a callback for each function parameter"))?;
                frame.bind(pattern, callback, &self.lambdas, &mut parameters);
            } else {
                parameters.push(pattern.clone());
            }
        }
        let result = self.expr(&mut frame, body)?;
        Ok(d::Function {
            key,
            definition: d::Definition::Body(vec![d::Clause {
                patterns: parameters,
                effects: Vec::new(),
                guard: None,
                body: d::Body {
                    bindings: Vec::new(),
                    result,
                },
            }]),
        })
    }

    fn body(&mut self, frame: &mut Frame, body: &Body) -> Result<d::Body, PassError> {
        let bindings = body
            .bindings
            .iter()
            .map(|binding| {
                Ok(d::Binding {
                    pattern: binding.pattern.clone(),
                    value: self.expr(frame, &binding.value)?,
                })
            })
            .collect::<Result<_, PassError>>()?;
        Ok(d::Body {
            bindings,
            result: self.expr(frame, &body.result)?,
        })
    }

    fn exprs(&mut self, frame: &mut Frame, list: &[Expr]) -> Result<Vec<d::Expr>, PassError> {
        list.iter().map(|each| self.expr(frame, each)).collect()
    }

    fn expr(&mut self, frame: &mut Frame, expression: &Expr) -> Result<d::Expr, PassError> {
        let kind = match &expression.kind {
            ExprKind::Block(body) => d::ExprKind::Block(Box::new(self.body(frame, body)?)),
            ExprKind::Local(local) if frame.functions.contains_key(local) => {
                return Err(located(
                    expression,
                    "a function may only be passed straight into a call",
                ));
            }
            ExprKind::Function(..) | ExprKind::ConstructorFunction(..) | ExprKind::Lambda(..) => {
                return Err(located(
                    expression,
                    "a function may only be passed straight into a call",
                ));
            }
            ExprKind::Local(local) => d::ExprKind::Local(*local),
            ExprKind::Natural(magnitude) => d::ExprKind::Natural(magnitude.clone()),
            ExprKind::Bytes(bytes) => d::ExprKind::Bytes(bytes.clone()),
            ExprKind::Construct(constructor, fields) => {
                d::ExprKind::Construct(*constructor, self.exprs(frame, fields)?)
            }
            ExprKind::Record(fields) => d::ExprKind::Record(
                fields
                    .iter()
                    .map(|(name, field)| Ok((*name, self.expr(frame, field)?)))
                    .collect::<Result<_, PassError>>()?,
            ),
            ExprKind::Update(base, fields) => d::ExprKind::Update(
                Box::new(self.expr(frame, base)?),
                fields
                    .iter()
                    .map(|(name, field)| Ok((*name, self.expr(frame, field)?)))
                    .collect::<Result<_, PassError>>()?,
            ),
            ExprKind::Tuple(members) => d::ExprKind::Tuple(self.exprs(frame, members)?),
            ExprKind::Project(receiver, field) => {
                d::ExprKind::Project(Box::new(self.expr(frame, receiver)?), *field)
            }
            ExprKind::Widen(value) => d::ExprKind::Widen(Box::new(self.expr(frame, value)?)),
            ExprKind::Try(value) => d::ExprKind::Try(Box::new(self.expr(frame, value)?)),
            ExprKind::Return(value) => d::ExprKind::Return(Box::new(self.expr(frame, value)?)),
            ExprKind::Is(value, rows) => d::ExprKind::Is(
                Box::new(self.expr(frame, value)?),
                rows.iter()
                    .map(|crate::specialize::GuardedPattern { pattern, guard }| {
                        let guard = guard
                            .as_ref()
                            .map(|guard| self.expr(frame, guard))
                            .transpose()?;
                        Ok(d::GuardedPattern {
                            pattern: pattern.clone(),
                            guard,
                        })
                    })
                    .collect::<Result<_, PassError>>()?,
            ),
            ExprKind::Connective(connective, left, right) => d::ExprKind::Connective(
                *connective,
                Box::new(self.expr(frame, left)?),
                Box::new(self.expr(frame, right)?),
            ),
            ExprKind::If(condition, yes, no) => d::ExprKind::If(
                Box::new(self.expr(frame, condition)?),
                Box::new(self.expr(frame, yes)?),
                Box::new(self.expr(frame, no)?),
            ),
            ExprKind::Match(value, arms) => d::ExprKind::Match(
                Box::new(self.expr(frame, value)?),
                arms.iter()
                    .map(|arm| {
                        let rows = arm
                            .rows
                            .iter()
                            .map(|crate::specialize::GuardedPattern { pattern, guard }| {
                                let guard = guard
                                    .as_ref()
                                    .map(|guard| self.expr(frame, guard))
                                    .transpose()?;
                                Ok(d::GuardedPattern {
                                    pattern: pattern.clone(),
                                    guard,
                                })
                            })
                            .collect::<Result<_, PassError>>()?;
                        Ok(d::Arm {
                            rows,
                            body: self.expr(frame, &arm.body)?,
                        })
                    })
                    .collect::<Result<_, PassError>>()?,
            ),
            ExprKind::DirectCall(key, arguments) => self.call(frame, key, arguments)?,
            ExprKind::Invoke(head, arguments, _) => {
                let CallbackValue { callback, carried } = callback(frame, head)?;
                self.invoke(frame, callback, carried, arguments, expression.ty)?
            }
        };
        Ok(d::Expr {
            module: expression.module,
            span: expression.span,
            ty: expression.ty,
            kind,
        })
    }

    /// A call of `key`, made for the callbacks among `arguments` where it
    /// takes a function.
    fn call(
        &mut self,
        frame: &mut Frame,
        key: &FunctionKey,
        arguments: &[Expr],
    ) -> Result<d::ExprKind, PassError> {
        if !takes_function(key) {
            return Ok(d::ExprKind::DirectCall(
                key.clone(),
                self.exprs(frame, arguments)?,
            ));
        }
        let lowered = self.lower_arguments(frame, arguments)?;
        let signature = Signature {
            parameters: lowered.types(),
            result: key.signature.result,
        };
        let instance = self.request(Source::Written(key.clone()), lowered.callbacks, signature);
        Ok(d::ExprKind::DirectCall(instance, lowered.arguments))
    }

    /// Call `callback`, carrying `carried`, with `arguments`.
    fn invoke(
        &mut self,
        frame: &mut Frame,
        callback: Callback,
        carried: Vec<d::Expr>,
        arguments: &[Expr],
        result_type: Type,
    ) -> Result<d::ExprKind, PassError> {
        match callback {
            Callback::Function(key) => self.call(frame, &key, arguments),
            Callback::Constructor(constructor, _) => Ok(d::ExprKind::Construct(
                constructor,
                self.exprs(frame, arguments)?,
            )),
            Callback::Lambda(lambda) => {
                let lowered = self.lower_arguments(frame, arguments)?;
                let mut types: Vec<Type> = carried.iter().map(|each| each.ty).collect();
                types.extend(lowered.types());
                let signature = Signature {
                    parameters: types,
                    result: result_type,
                };
                let mut callbacks = lambda.callbacks;
                callbacks.extend(lowered.callbacks);
                let instance = self.request(
                    Source::Lambda(lambda.owner, lambda.site),
                    callbacks,
                    signature,
                );
                let mut passed = carried;
                passed.extend(lowered.arguments);
                Ok(d::ExprKind::DirectCall(instance, passed))
            }
        }
    }

    /// `arguments` as a call hands them: each function among them as its
    /// callback, and what it carries in its place.
    fn lower_arguments(
        &mut self,
        frame: &mut Frame,
        arguments: &[Expr],
    ) -> Result<CallArguments, PassError> {
        let mut lowered = CallArguments {
            callbacks: Vec::new(),
            arguments: Vec::with_capacity(arguments.len()),
        };
        for argument in arguments {
            if matches!(argument.ty.kind(), TypeKind::Function(..)) {
                let CallbackValue { callback, carried } = callback(frame, argument)?;
                lowered.callbacks.push(callback);
                lowered.arguments.extend(carried);
            } else {
                lowered.arguments.push(self.expr(frame, argument)?);
            }
        }
        Ok(lowered)
    }
}

/// The callback a function value is, and what it carries.
fn callback(frame: &Frame, expression: &Expr) -> Result<CallbackValue<d::Expr>, PassError> {
    let local = |LocalCapture { local, ty }: &LocalCapture| d::Expr {
        module: expression.module,
        span: expression.span,
        ty: *ty,
        kind: d::ExprKind::Local(*local),
    };
    match &expression.kind {
        ExprKind::Function(key, _) => Ok(CallbackValue {
            callback: Callback::Function(key.clone()),
            carried: Vec::new(),
        }),
        ExprKind::ConstructorFunction(constructor, _) => Ok(CallbackValue {
            callback: Callback::Constructor(*constructor, expression.ty),
            carried: Vec::new(),
        }),
        ExprKind::Local(id) => {
            let CallbackValue { callback, carried } = frame
                .functions
                .get(id)
                .ok_or_else(|| located(expression, "a function value no callback is known for"))?;
            Ok(CallbackValue {
                callback: callback.clone(),
                carried: carried.iter().map(local).collect(),
            })
        }
        ExprKind::Lambda(site, patterns, body, _) => {
            let site = *site;
            let mut callbacks = Vec::new();
            let mut carried = Vec::new();
            for capture in captures(patterns, body) {
                match frame.functions.get(&capture.local) {
                    Some(CallbackValue {
                        callback,
                        carried: captured,
                    }) => {
                        callbacks.push(callback.clone());
                        carried.extend(captured.iter().map(local));
                    }
                    None => carried.push(local(&capture)),
                }
            }
            if callbacks
                .iter()
                .any(|callback| callback.contains_lambda(&frame.owner, site))
            {
                let message = "this lambda wraps the callback it receives and passes itself as the next callback";
                return Err(located(expression, message)
                    .note("each recursive call would require another definition")
                    .help("recurse on data that says what to call instead"));
            }
            let lambda = LambdaCallback {
                owner: frame.owner.clone(),
                site,
                callbacks,
            };
            Ok(CallbackValue {
                callback: Callback::Lambda(Box::new(lambda)),
                carried,
            })
        }
        _ => Err(located(
            expression,
            "a function may only be passed straight into a call",
        )),
    }
}

/// The types of the values `callback` carries in place of a function: what
/// a lambda reads from where it was written, in order, a function among it
/// as what its own callback carries.
fn carried(callback: &Callback, lambdas: &Lambdas) -> Vec<Type> {
    let Callback::Lambda(lambda) = callback else {
        return Vec::new();
    };
    let site = &lambdas[&(lambda.owner.clone(), lambda.site)];
    let mut callbacks = lambda.callbacks.iter();
    let mut types = Vec::new();
    for LocalCapture { ty, .. } in captures(site.patterns, site.body) {
        if matches!(ty.kind(), TypeKind::Function(..)) {
            if let Some(callback) = callbacks.next() {
                types.extend(carried(callback, lambdas));
            }
        } else {
            types.push(ty);
        }
    }
    types
}

fn takes_function(key: &FunctionKey) -> bool {
    key.signature
        .parameters
        .iter()
        .any(|parameter| matches!(parameter.kind(), TypeKind::Function(_)))
}

/// The highest local `clause` names anywhere, reading or binding it.
fn clause_highest(clause: &Clause) -> u32 {
    let mut highest = 0;
    let lines = clause.body.bindings.iter().map(|binding| &binding.pattern);
    for pattern in clause.patterns.iter().chain(lines) {
        pattern.for_each_bound(&mut |local| highest = highest.max(local.0));
    }
    clause.exprs().map(expr_highest).fold(highest, u32::max)
}

/// The highest local `expression` names anywhere, reading or binding it.
fn expr_highest(expression: &Expr) -> u32 {
    let mut highest = 0;
    expression.for_each_within(&mut |inner| {
        if let ExprKind::Local(local) = inner.kind {
            highest = highest.max(local.0);
        }
        inner.for_each_bound(|local| highest = highest.max(local.0));
    });
    highest
}

fn located(expression: &Expr, message: &str) -> PassError {
    PassError::at(expression.module, expression.span, message)
}

fn internal(what: &str) -> PassError {
    PassError::from(format!("callback specialization expected {what}"))
}

/// The locals a lambda's body reads that it does not bind, each at its
/// type, in order. Locals are numbered apart across a clause, so one bound
/// anywhere in the lambda is never the one of the same number outside.
fn captures(patterns: &[Pattern], body: &Expr) -> Vec<LocalCapture> {
    let mut bound = HashSet::default();
    for pattern in patterns {
        pattern.for_each_bound(&mut |local| {
            bound.insert(local);
        });
    }
    let mut read = BTreeMap::new();
    body.for_each_within(&mut |expression| {
        if let ExprKind::Local(local) = expression.kind {
            read.entry(local).or_insert_with(|| expression.ty);
        }
        expression.for_each_bound(|local| {
            bound.insert(local);
        });
    });
    read.into_iter()
        .filter(|(local, _)| !bound.contains(local))
        .map(|(local, ty)| LocalCapture { local, ty })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preserves_empty_definitions() {
        let mut symbols = crate::Symbols::default();
        let provider = symbols.intern("provider");
        let key = |name| FunctionKey {
            name,
            signature: Signature {
                parameters: vec![Type::empty()],
                result: Type::empty(),
            },
            instance: Instance::Written,
        };
        let external = key(symbols.intern("external"));
        let defined = key(symbols.intern("defined"));
        // No clause is needed for an uninhabited parameter. This is a body,
        // not a declaration that asks a provider to supply one.
        let program = first_order(Program {
            entry: None,
            functions: vec![
                Function {
                    key: external.clone(),
                    definition: Definition::External(provider),
                },
                Function {
                    key: defined.clone(),
                    definition: Definition::Body(Vec::new()),
                },
            ],
            data: HashMap::default(),
        })
        .unwrap();
        assert!(program.entry.is_none());
        assert_eq!(program.functions.len(), 2);
        assert_eq!(program.functions[0].key, external);
        assert_eq!(program.functions[1].key, defined);
        assert!(
            matches!(program.functions[0].definition, d::Definition::External(found) if found == provider)
        );
        assert!(
            matches!(&program.functions[1].definition, d::Definition::Body(clauses) if clauses.is_empty())
        );
    }
}
