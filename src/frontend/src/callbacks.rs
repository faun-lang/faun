//! Makes a copy of each definition for each set of callbacks that it is called
//! with.
//!
//! A lambda becomes a function that takes the values it captures, followed by
//! its own parameters. A call passes the captured values in place of the
//! lambda. Inlining and range analysis can then see the function that is
//! called.
//!
//! A recursive call that wraps a callback in a new lambda each time would need
//! a copy for every level, so it is an error.

// A match over every form of expression stays in one function. Splitting it
// would need a catch-all arm, which would hide a form that was left out.
#![allow(
    clippy::too_many_lines,
    reason = "functions here predate the 40-line limit and are still to split"
)]

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::collections::{BTreeMap, VecDeque};

use crate::Symbol;
use crate::diagnostic::{ModuleSite, PassError, defect};
use crate::first_order as d;
use crate::hir::{LocalId, SiteId};
use crate::specialize::{
    Body, Clause, Definition, Expr, ExprKind, Function, FunctionKey, Instance, ParameterRow,
    Pattern, Program, Signature, Type, TypeKind,
};
use faun_diagnostics::functions::endless_lambdas;

/// Replaces each callback with direct calls of a function.
///
/// The input must have passed [`crate::second_class::check`]. Lambdas are told
/// apart by their site, because two lambdas can have the same place in the
/// source.
pub(crate) fn lower(program: Program) -> Result<d::Program, PassError> {
    Ok(lower_keeping_passed(program)?.program)
}

/// A first-order program, and what each definition without a body was passed
/// in place of callbacks: the definitions, in the order of its parameters.
pub(crate) struct Lowered {
    pub(crate) program: d::Program,
    pub(crate) passed: Passed,
}

pub(crate) type Passed = HashMap<FunctionKey, Vec<FunctionKey>>;

/// [`lower`], for a later pass that gives such definitions a body.
pub(crate) fn lower_keeping_passed(program: Program) -> Result<Lowered, PassError> {
    let lambdas = collect_lambdas(&program.functions);
    let (functions, passed) = lower_functions(&program, &lambdas)?;
    Ok(Lowered {
        program: d::Program {
            entry: program.entry,
            functions,
            data: program.data,
        },
        passed,
    })
}

fn lower_functions(
    program: &Program,
    lambdas: &Lambdas<'_>,
) -> Result<(Vec<d::Function>, Passed), PassError> {
    let mut pass = Callbacks::new(program, lambdas);
    let mut functions = Vec::with_capacity(program.functions.len());
    for function in &program.functions {
        if takes_function(&function.key) {
            continue;
        }
        let frame = Frame::written(function.key.clone(), function);
        functions.push(pass.function(function.key.clone(), function, &frame, &[])?);
    }
    while let Some((request, key)) = pass.queue.pop_front() {
        functions.push(pass.instance(&request.source, &request.callbacks, key)?);
    }
    Ok((functions, pass.passed))
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Callback {
    Function(FunctionKey),
    /// A constructor and its function type at this use.
    Constructor(Symbol, Type),
    Lambda(Box<LambdaCallback>),
}

/// A lambda is identified by the definition it is in, its site, and the
/// callbacks that it captures.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct LambdaCallback {
    owner: FunctionKey,
    site: SiteId,
    callbacks: Vec<Callback>,
}

impl Callback {
    /// Returns whether this is the lambda at `site`, or captures it. A lambda
    /// can capture a callback that was passed to its definition, and that
    /// callback can be another lambda.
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

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Source {
    Written(FunctionKey),
    Lambda(FunctionKey, SiteId),
}

struct LambdaSite<'a> {
    captures: Vec<LocalCapture>,
    rows: &'a [ParameterRow],
    body: &'a Expr,
    ty: &'a Type,
}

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

    fn lambda(owner: &FunctionKey, lambda: &LambdaSite<'_>) -> Self {
        let mut highest = expr_highest(lambda.body);
        for pattern in lambda.rows.iter().flat_map(|row| &row.patterns) {
            pattern.for_each_bound(&mut |local| highest = highest.max(local.0));
        }
        Self {
            owner: owner.clone(),
            functions: HashMap::default(),
            next: highest + 1,
        }
    }

    fn again(&self) -> Self {
        Self {
            owner: self.owner.clone(),
            functions: HashMap::default(),
            next: self.next,
        }
    }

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

    /// Replaces a function parameter with a parameter for each value that its
    /// callback captures.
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

/// The arguments of a call after its callbacks are taken out. The values that a
/// callback captures are passed in its place.
struct CallArguments {
    callbacks: Vec<Callback>,
    arguments: Vec<d::Expr>,
}

/// The parameters of a copied function. A lambda's captured values come before
/// its own parameters. Each parameter that is a function takes the next
/// callback, in the order that the call lists them.
struct Parameters<'a> {
    patterns: Vec<Pattern>,
    callbacks: std::slice::Iter<'a, Callback>,
    lambdas: &'a Lambdas<'a>,
    site: ModuleSite,
}

impl<'a> Parameters<'a> {
    fn new(callbacks: &'a [Callback], lambdas: &'a Lambdas<'a>, site: ModuleSite) -> Self {
        Self {
            patterns: Vec::new(),
            callbacks: callbacks.iter(),
            lambdas,
            site,
        }
    }

    fn bind(
        &mut self,
        frame: &mut Frame,
        pattern: &Pattern,
        ty: Type,
        missing: &'static str,
    ) -> Result<(), PassError> {
        if matches!(ty.kind(), TypeKind::Function(..)) {
            let callback = self
                .callbacks
                .next()
                .ok_or_else(|| defect(missing).at(self.site))?;
            frame.bind(pattern, callback, self.lambdas, &mut self.patterns);
        } else {
            self.patterns.push(pattern.clone());
        }
        Ok(())
    }
}

type Lambdas<'a> = HashMap<(FunctionKey, SiteId), LambdaSite<'a>>;

#[derive(Clone, PartialEq, Eq, Hash)]
struct Request {
    source: Source,
    callbacks: Vec<Callback>,
}

struct Callbacks<'a> {
    functions: HashMap<&'a FunctionKey, &'a Function>,
    lambdas: &'a Lambdas<'a>,
    instances: HashMap<Request, FunctionKey>,
    queue: VecDeque<(Request, FunctionKey)>,
    passed: Passed,
}

fn collect_lambdas(functions: &[Function]) -> Lambdas<'_> {
    let mut lambdas = HashMap::default();
    for function in functions {
        let Definition::Body(clauses) = &function.definition else {
            continue;
        };
        for clause in clauses {
            for expression in clause.exprs() {
                expression.for_each_within(&mut |expression| {
                    if let ExprKind::Lambda(site, rows, body, _) = &expression.kind {
                        lambdas
                            .entry((function.key.clone(), *site))
                            .or_insert_with(|| LambdaSite {
                                captures: captures(rows, body),
                                rows,
                                body,
                                ty: &expression.ty,
                            });
                    }
                });
            }
        }
    }
    lambdas
}

impl<'a> Callbacks<'a> {
    fn new(program: &'a Program, lambdas: &'a Lambdas<'a>) -> Self {
        Self {
            functions: program
                .functions
                .iter()
                .map(|function| (&function.key, function))
                .collect(),
            lambdas,
            instances: HashMap::default(),
            queue: VecDeque::new(),
            passed: HashMap::default(),
        }
    }

    fn direct_call(&mut self, source: Source, lowered: CallArguments, result: Type) -> d::ExprKind {
        let request = Request {
            source,
            callbacks: lowered.callbacks,
        };
        let instances = self.instances.len();
        let key = self.instances.entry(request).or_insert_with_key(|request| {
            let index = u32::try_from(instances + 1).expect("a sane instance count");
            let (name, instance) = match &request.source {
                Source::Written(key) => (key.name, Instance::Called(index)),
                Source::Lambda(owner, _) => (owner.name, Instance::Lambda(index)),
            };
            let parameters = lowered
                .arguments
                .iter()
                .map(|argument| argument.ty)
                .collect();
            let key = FunctionKey {
                name,
                signature: Signature { parameters, result },
                instance,
            };
            self.queue.push_back((request.clone(), key.clone()));
            key
        });
        d::ExprKind::DirectCall(key.clone(), lowered.arguments)
    }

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

    /// The definitions that direct calls of `callbacks` call, which are the
    /// function parameters of `function` in order.
    fn definitions_passed(
        &mut self,
        function: &Function,
        callbacks: &[Callback],
    ) -> Result<Vec<FunctionKey>, PassError> {
        let site = function.site;
        let parameters = function.key.signature.parameters.iter();
        let taken = parameters.filter_map(|ty| match ty.kind() {
            TypeKind::Function(signature) => Some(signature),
            _ => None,
        });
        let mut definitions = Vec::new();
        for (callback, signature) in callbacks.iter().zip(taken) {
            if let Callback::Function(key) = callback
                && !takes_function(key)
            {
                definitions.push(key.clone());
                continue;
            }
            let Callback::Lambda(lambda) = callback else {
                return Err(defect("a routine cannot be passed this function").at(site));
            };
            let captured = carried(callback, self.lambdas);
            let arguments = captured
                .into_iter()
                .chain(signature.parameters.iter().copied());
            let arguments = arguments.map(|ty| d::Expr {
                module: site.module,
                span: site.span,
                ty,
                kind: d::ExprKind::Local(LocalId(0)),
            });
            let lowered = CallArguments {
                callbacks: lambda.callbacks.clone(),
                arguments: arguments.collect(),
            };
            let source = Source::Lambda(lambda.owner.clone(), lambda.site);
            let d::ExprKind::DirectCall(key, _) =
                self.direct_call(source, lowered, signature.result)
            else {
                unreachable!("a direct call is one")
            };
            definitions.push(key);
        }
        Ok(definitions)
    }

    fn function(
        &mut self,
        key: FunctionKey,
        function: &Function,
        frame: &Frame,
        callbacks: &[Callback],
    ) -> Result<d::Function, PassError> {
        let written = match &function.definition {
            Definition::External(provider) => {
                if !callbacks.is_empty() {
                    let passed = self.definitions_passed(function, callbacks)?;
                    self.passed.insert(key.clone(), passed);
                }
                return Ok(d::Function {
                    key,
                    site: function.site,
                    captured: 0,
                    definition: d::Definition::External(*provider),
                });
            }
            Definition::Body(clauses) => clauses,
        };
        let parameters = &function.key.signature.parameters;
        let mut clauses = Vec::with_capacity(written.len());
        for clause in written {
            let mut frame = frame.again();
            let mut bound = Parameters::new(callbacks, self.lambdas, function.site);
            for (pattern, ty) in clause.patterns.iter().zip(parameters) {
                bound.bind(
                    &mut frame,
                    pattern,
                    *ty,
                    "a function parameter has no callback",
                )?;
            }
            clauses.push(d::Clause {
                patterns: bound.patterns,
                parameters_span: clause.parameters_span,
                // Callbacks are called directly now, so no parameter is an
                // effect.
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
            site: function.site,
            captured: 0,
            definition: d::Definition::Body(clauses),
        })
    }

    /// Makes the function for a lambda. The captured values come first, then
    /// the lambda's parameters. Where one of them is a function, the values
    /// that its callback captures are passed instead.
    fn lambda(
        &mut self,
        key: FunctionKey,
        owner: &FunctionKey,
        id: SiteId,
        callbacks: &[Callback],
    ) -> Result<d::Function, PassError> {
        let lambda = &self.lambdas[&(owner.clone(), id)];
        let (body, ty) = (lambda.body, lambda.ty);
        let site = body.site();
        let TypeKind::Function(signature) = ty.kind() else {
            return Err(defect("a lambda does not have a function type").at(site));
        };
        let mut captured = 0;
        let mut clauses = Vec::with_capacity(lambda.rows.len());
        for row in lambda.rows {
            let mut frame = Frame::lambda(owner, lambda);
            let mut bound = Parameters::new(callbacks, self.lambdas, site);
            for capture in &lambda.captures {
                bound.bind(
                    &mut frame,
                    &Pattern::Bind(capture.local),
                    capture.ty,
                    "a captured function has no callback",
                )?;
            }
            captured = bound.patterns.len();
            for (pattern, ty) in row.patterns.iter().zip(&signature.parameters) {
                bound.bind(
                    &mut frame,
                    pattern,
                    *ty,
                    "a lambda's function parameter has no callback",
                )?;
            }
            let guard = row.guard.as_ref();
            clauses.push(d::Clause {
                patterns: bound.patterns,
                parameters_span: site.span,
                effects: Vec::new(),
                guard: guard
                    .map(|guard| self.expr(&mut frame, guard))
                    .transpose()?,
                body: d::Body {
                    bindings: Vec::new(),
                    result: self.expr(&mut frame, body)?,
                },
            });
        }
        Ok(d::Function {
            key,
            site,
            captured,
            definition: d::Definition::Body(clauses),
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
                return Err(defect(FUNCTION_OUTSIDE_CALL).at(expression.site()));
            }
            ExprKind::Function(..) | ExprKind::ConstructorFunction(..) | ExprKind::Lambda(..) => {
                return Err(defect(FUNCTION_OUTSIDE_CALL).at(expression.site()));
            }
            ExprKind::Local(local) => d::ExprKind::Local(*local),
            ExprKind::Natural(magnitude) => d::ExprKind::Natural(magnitude.clone()),
            ExprKind::Bytes(bytes) => d::ExprKind::Bytes(bytes.clone()),
            ExprKind::Construct(constructor, fields) => {
                d::ExprKind::Construct(*constructor, self.exprs(frame, fields)?)
            }
            ExprKind::List(elements, rest) => d::ExprKind::List(
                self.exprs(frame, elements)?,
                rest.as_deref()
                    .map(|rest| self.expr(frame, rest).map(Box::new))
                    .transpose()?,
            ),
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
                let CallbackValue { callback, carried } = callback(frame, head, self.lambdas)?;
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
        Ok(self.direct_call(Source::Written(key.clone()), lowered, key.signature.result))
    }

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
                let mut passed = CallArguments {
                    callbacks: lambda.callbacks,
                    arguments: carried,
                };
                passed.callbacks.extend(lowered.callbacks);
                passed.arguments.extend(lowered.arguments);
                let source = Source::Lambda(lambda.owner, lambda.site);
                Ok(self.direct_call(source, passed, result_type))
            }
        }
    }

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
                let CallbackValue { callback, carried } = callback(frame, argument, self.lambdas)?;
                lowered.callbacks.push(callback);
                lowered.arguments.extend(carried);
            } else {
                lowered.arguments.push(self.expr(frame, argument)?);
            }
        }
        Ok(lowered)
    }
}

fn callback(
    frame: &Frame,
    expression: &Expr,
    lambdas: &Lambdas,
) -> Result<CallbackValue<d::Expr>, PassError> {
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
                .ok_or_else(|| defect("a function has no callback").at(expression.site()))?;
            Ok(CallbackValue {
                callback: callback.clone(),
                carried: carried.iter().map(local).collect(),
            })
        }
        ExprKind::Lambda(site, ..) => {
            let site = *site;
            let lambda = &lambdas[&(frame.owner.clone(), site)];
            let mut callbacks = Vec::new();
            let mut carried = Vec::new();
            for capture in &lambda.captures {
                match frame.functions.get(&capture.local) {
                    Some(CallbackValue {
                        callback,
                        carried: captured,
                    }) => {
                        callbacks.push(callback.clone());
                        carried.extend(captured.iter().map(local));
                    }
                    None => carried.push(local(capture)),
                }
            }
            if callbacks
                .iter()
                .any(|callback| callback.contains_lambda(&frame.owner, site))
            {
                return Err(endless_lambdas().at(expression.module, expression.span));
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
        _ => Err(defect(FUNCTION_OUTSIDE_CALL).at(expression.site())),
    }
}

/// Returns the types of the values that a callback captures. If it captures
/// another callback, that one's values are included.
fn carried(callback: &Callback, lambdas: &Lambdas) -> Vec<Type> {
    let Callback::Lambda(lambda) = callback else {
        return Vec::new();
    };
    let site = &lambdas[&(lambda.owner.clone(), lambda.site)];
    let mut callbacks = lambda.callbacks.iter();
    let mut types = Vec::new();
    for &LocalCapture { ty, .. } in &site.captures {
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

fn clause_highest(clause: &Clause) -> u32 {
    let mut highest = 0;
    let lines = clause.body.bindings.iter().map(|binding| &binding.pattern);
    for pattern in clause.patterns.iter().chain(lines) {
        pattern.for_each_bound(&mut |local| highest = highest.max(local.0));
    }
    clause.exprs().map(expr_highest).fold(highest, u32::max)
}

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

const FUNCTION_OUTSIDE_CALL: &str = "a function is used outside a call";

/// Returns the locals that a lambda reads from the code around it. No two
/// locals of a clause have the same ID, so any local that is bound anywhere in
/// the lambda can be left out.
fn captures(rows: &[ParameterRow], body: &Expr) -> Vec<LocalCapture> {
    let mut bound = HashSet::default();
    for pattern in rows.iter().flat_map(|row| &row.patterns) {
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
    fn reuses_a_callback_that_captures_another_callback_and_a_value() {
        let files = crate::scratch::Scratch::new("captures");
        let entry = files.write(
            "main.fn",
            "apply : (Nat, Nat -> Nat) -> Nat
apply(n, f) -> f(n)

twice : (Nat, Nat -> Nat) -> Nat
twice(n, f) -> apply(apply(n, f), f)

shift : (Nat, Nat -> Nat) -> Nat
shift(offset, f) -> twice(2, |n| f(n) + offset)

answer : Nat
answer = shift(3, |n| n + 1)
",
        );
        let checked = crate::checked_for_test(&entry);
        let answer = checked
            .program
            .functions
            .iter()
            .find(|function| checked.cx.symbols.text(function.name).ends_with("$$answer"))
            .unwrap();
        let specialized =
            crate::specialize::monomorphize_from_entry(&checked.program, &checked.cx, answer)
                .unwrap();
        let lowered = lower(specialized).unwrap();
        let calls = lowered
            .functions
            .iter()
            .filter(|function| {
                checked
                    .cx
                    .symbols
                    .text(function.key.name)
                    .ends_with("$$apply")
            })
            .count();
        assert_eq!(calls, 1);
        let mut captures: Vec<_> = lowered
            .functions
            .iter()
            .filter(|function| matches!(function.key.instance, Instance::Lambda(_)))
            .map(|function| function.captured)
            .collect();
        captures.sort_unstable();
        assert_eq!(captures, [0, 1]);
        assert!(
            lowered
                .functions
                .iter()
                .all(|function| !takes_function(&function.key))
        );
    }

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
        let site = ModuleSite {
            module: crate::ModuleId::new(0),
            span: crate::ast::Span::default(),
        };
        // An uninhabited parameter allows an empty body.
        let program = lower(Program {
            entry: None,
            functions: vec![
                Function {
                    key: external.clone(),
                    site,
                    captured: 0,
                    definition: Definition::External(provider),
                },
                Function {
                    key: defined.clone(),
                    site,
                    captured: 0,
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
