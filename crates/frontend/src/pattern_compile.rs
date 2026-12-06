//! Compile ordered clauses and irrefutable bindings into explicit decisions.
//!
//! This pass owns pattern normalization, guard fallthrough, numeral testing and
//! destructuring. It consumes first-order HIR and produces a program with no
//! source patterns; Barb emission only assigns backend IDs and emits decisions.

#![allow(clippy::too_many_lines)]

use crate::literal::Sign;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use num_traits::ToPrimitive;

use crate::blessed::PreludeIds;
use crate::context::Context;
use crate::declarations::Data;
use crate::diagnostic::{Diagnostic, PassError};
use crate::first_order::{self as d, Expr, ExprKind};
use crate::hir::LocalId;
use crate::specialize::{
    Connective, FunctionKey, Instance, Pattern, Signature, Split, Type, TypeKind,
};
use crate::{Symbol, Symbols};

#[derive(Clone, Debug)]
pub(crate) struct Program {
    pub(crate) entry: Option<FunctionKey>,
    pub(crate) functions: Vec<Function>,
    pub(crate) data: HashMap<Symbol, Data>,
}

#[derive(Clone, Debug)]
pub(crate) struct Function {
    pub(crate) key: FunctionKey,
    pub(crate) definition: Definition,
}

#[derive(Clone, Debug)]
pub(crate) enum Definition {
    External(Symbol),
    Body(Box<Decision>),
}

#[derive(Clone, Debug)]
pub(crate) struct Body {
    pub(crate) bindings: Vec<Binding>,
    pub(crate) result: Expr,
}

#[derive(Clone, Debug)]
pub(crate) struct Binding {
    pub(crate) unpack: Unpack,
    pub(crate) value: Bound,
}

/// What a binding binds.
#[derive(Clone, Debug)]
pub(crate) enum Bound {
    Value(Expr),
    /// `if condition then yes else no`, the condition a `Bool` worked out
    /// ahead of it and each branch a body of its own, worked out only where
    /// it is chosen.
    If {
        condition: Expr,
        yes: Box<Body>,
        no: Box<Body>,
    },
    /// `if subject is pattern then yes else no`: a decision on the subject,
    /// which is its value nought, each branch a body in it, what the
    /// pattern binds in scope in `yes`.
    Match {
        subject: Expr,
        decision: Box<Decision>,
    },
}

/// Every unpack has one possible constructor and fields in declaration order.
#[derive(Clone, Debug)]
pub(crate) enum Unpack {
    Ignore,
    Bind(LocalId),
    Fields { owner: Type, fields: Vec<Self> },
}

/// Compile every function, including ones an entry does not reach.
pub(crate) fn compile(program: d::Program, cx: &Context) -> Result<Program, Diagnostic> {
    compiled(program, &cx.prelude, &cx.symbols).map_err(|error| cx.to_diagnostic(error))
}

fn compiled(
    program: d::Program,
    prelude: &PreludeIds,
    symbols: &Symbols,
) -> Result<Program, PassError> {
    let joins = Joins::default();
    let compiler = Compiler {
        data: &program.data,
        prelude,
        symbols,
        run_out: RunOut::NonExhaustive,
        joins: &joins,
        clauses: None,
    };
    let mut functions: Vec<Function> = program
        .functions
        .into_iter()
        .map(|function| {
            let definition = match function.definition {
                d::Definition::External(provider) => Definition::External(provider),
                d::Definition::Body(clauses) => {
                    let subjects: Vec<_> = function
                        .key
                        .signature
                        .parameters
                        .iter()
                        .enumerate()
                        .map(|(index, ty)| Subject {
                            value: Value(u32::try_from(index).expect("a sane arity")),
                            ty: *ty,
                        })
                        .collect();
                    let rows = clauses
                        .into_iter()
                        .map(|clause| {
                            Ok(Row {
                                patterns: clause.patterns,
                                guard: clause.guard.map(guard_tests).unwrap_or_default(),
                                body: compiler.tail_body(clause.body, &function.key)?,
                                locals: HashMap::default(),
                            })
                        })
                        .collect::<Result<Vec<_>, PassError>>()?;
                    let mut next = u32::try_from(subjects.len()).expect("a sane arity");
                    let planning = Compiler {
                        clauses: Some(Rc::new(Clauses::of(&function.key))),
                        ..compiler.clone()
                    };
                    Definition::Body(Box::new(planning.plan(&rows, &subjects, &mut next)?))
                }
            };
            Ok(Function {
                key: function.key,
                definition,
            })
        })
        .collect::<Result<_, PassError>>()?;
    functions.extend(joins.functions.into_inner());
    Ok(Program {
        entry: program.entry,
        functions,
        data: program.data,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Value(pub(crate) u32);

struct PatternMatrix<'a> {
    rows: &'a [Row],
    subjects: &'a [Subject],
}

struct JoinContinuation {
    key: FunctionKey,
    live: Vec<(LocalId, Type)>,
}

#[derive(Clone, Debug)]
struct Subject {
    value: Value,
    ty: Type,
}

#[derive(Clone, Debug)]
struct Row {
    patterns: Vec<Pattern>,
    /// What the row's guard asks, in turn; see [`guard_tests`].
    guard: Vec<Expr>,
    body: Body,
    locals: HashMap<LocalId, Value>,
}

#[derive(Clone, Debug)]
pub(crate) enum Decision {
    Body {
        body: Body,
        locals: HashMap<LocalId, Value>,
    },
    Match {
        subject: Value,
        owner: Type,
        arms: Vec<DecisionArm>,
    },
    Record {
        subject: Value,
        owner: Type,
        fields: Vec<Value>,
        decision: Box<Self>,
    },
    /// `value` worked out by `subject` where the row's patterns have
    /// matched, as a guard's test asks of it, and what is decided of it.
    Let {
        value: Value,
        subject: Body,
        locals: HashMap<LocalId, Value>,
        decision: Box<Self>,
    },
    /// The condition is a body: a guard written as a block has its
    /// bindings, taken out ahead of its test.
    Guard {
        condition: Body,
        locals: HashMap<LocalId, Value>,
        false_constructor: Symbol,
        true_constructor: Symbol,
        otherwise: Box<Self>,
        matched: Box<Self>,
    },
    /// Whether a natural is a numeral: one test, where taking the numeral's
    /// successors off one at a time would be as many matches as it counts.
    Numeral {
        subject: Value,
        number: num_bigint::BigUint,
        equal: Box<Self>,
        otherwise: Box<Self>,
    },
    /// A list split before its last `count` elements, or before all of them
    /// where it holds fewer: `front` is `take(subject, c)` and `back` is
    /// `drop(subject, c)`, where `c` is `len(drop(subject, count))`.
    Split {
        subject: Value,
        count: usize,
        len: FunctionKey,
        take: FunctionKey,
        drop: FunctionKey,
        front: Value,
        back: Value,
        decision: Box<Self>,
    },
    /// A way no value takes, below a split of `subject`, of type `ty`; see
    /// [`RunOut::Unreachable`].
    Unreachable { subject: Value, ty: Type },
}

impl Decision {
    /// Whether this tests a natural for a numeral anywhere, the decisions
    /// in the bodies it answers among them.
    pub(crate) fn tests_numerals(&self) -> bool {
        match self {
            Self::Unreachable { .. } => false,
            Self::Body { body, .. } => body.tests_numerals(),
            Self::Numeral { .. } => true,
            Self::Match { arms, .. } => arms.iter().any(|arm| arm.decision.tests_numerals()),
            Self::Record { decision, .. } | Self::Split { decision, .. } => {
                decision.tests_numerals()
            }
            Self::Let {
                subject, decision, ..
            } => subject.tests_numerals() || decision.tests_numerals(),
            Self::Guard {
                condition,
                otherwise,
                matched,
                ..
            } => {
                condition.tests_numerals() || otherwise.tests_numerals() || matched.tests_numerals()
            }
        }
    }
}

impl Body {
    /// Whether a decision this body binds tests for a numeral.
    fn tests_numerals(&self) -> bool {
        self.bindings.iter().any(|binding| match &binding.value {
            Bound::Value(_) => false,
            Bound::If { yes, no, .. } => yes.tests_numerals() || no.tests_numerals(),
            Bound::Match { decision, .. } => decision.tests_numerals(),
        })
    }
}

#[derive(Clone, Debug)]
pub(crate) struct DecisionArm {
    pub(crate) constructor: Symbol,
    pub(crate) fields: Vec<Value>,
    pub(crate) decision: Box<Decision>,
}

/// The largest numeral a column of naturals is taken apart for rather than
/// tested against. See [`Compiler::numeral_column`].
const PEELED_NUMERALS: u8 = 8;

/// The largest numeral a column also taking successors apart is taken apart
/// for. See [`Compiler::numeral_column`].
const PEELED_SUCCESSORS: u8 = 64;

#[derive(Clone)]
struct Compiler<'a> {
    data: &'a HashMap<Symbol, Data>,
    prelude: &'a PreludeIds,
    symbols: &'a Symbols,
    run_out: RunOut,
    joins: &'a Joins,
    /// Where the rows planned are a function's own clauses; see
    /// [`Compiler::fallthrough`].
    clauses: Option<Rc<Clauses>>,
}

/// A function's clauses as they are planned: the function, and the type of
/// each value planning has taken apart, which a join point it makes is
/// handed.
struct Clauses {
    function: FunctionKey,
    types: RefCell<HashMap<Value, Type>>,
}

impl Clauses {
    fn of(function: &FunctionKey) -> Self {
        Self {
            function: function.clone(),
            types: RefCell::new(HashMap::default()),
        }
    }
}

/// The join points made while compiling, and how many there are; and the
/// locals hoisting and join points make, numbered across the whole program
/// so that none a function is handed is made again in it.
#[derive(Default)]
struct Joins {
    functions: RefCell<Vec<Function>>,
    next_join: Cell<u32>,
    hoisted: Cell<u32>,
    minted: Cell<u32>,
}

/// What a plan makes of a way no row is left for.
#[derive(Clone)]
enum RunOut {
    /// Some value matches no clause, which is refused.
    NonExhaustive,
    /// No value goes this way. Below a split of this list, the list and its
    /// end are both taken apart, and what one decides the other may test
    /// again: a list matched as `Cons` has an end that is not `Nil`. The
    /// clauses were found to cover every value before planning, so a way
    /// they leave is one of those.
    Unreachable(Subject),
}

impl Compiler<'_> {
    /// A body the function answers, made so that each branch that may
    /// leave answers it too; see [`Self::joined`].
    fn tail_body(&self, body: d::Body, key: &FunctionKey) -> Result<Body, PassError> {
        let body = d::Body {
            bindings: body
                .bindings
                .into_iter()
                .map(|binding| d::Binding {
                    pattern: binding.pattern,
                    value: tested(binding.value, self.prelude, self.symbols),
                })
                .collect(),
            result: tested(body.result, self.prelude, self.symbols),
        };
        let body = exported(self.hoisted(body));
        let body = self.joined(body, key)?;
        self.compiled(body)
    }

    /// [`hoisted`], numbering what it makes across the program.
    fn hoisted(&self, body: d::Body) -> d::Body {
        let mut fresh = self.joins.hoisted.get();
        let body = hoisted(body, &mut fresh);
        self.joins.hoisted.set(fresh);
        body
    }

    /// A local no clause has, for what a join point is handed.
    fn minted_local(&self) -> LocalId {
        let index = self.joins.minted.get();
        self.joins.minted.set(index + 1);
        LocalId((1 << 31) + index)
    }

    /// A function key for what lowering makes of `key`'s body.
    fn create_join_key(&self, key: &FunctionKey, parameters: Vec<Type>) -> FunctionKey {
        let index = self.joins.next_join.get();
        self.joins.next_join.set(index + 1);
        FunctionKey {
            name: key.name,
            signature: Signature {
                parameters,
                result: key.signature.result,
            },
            instance: Instance::Join(index),
        }
    }

    /// A hoisted body the function answers, each `if` or arms of it whose
    /// branches may leave, by `?` or `return`, made to answer the function:
    /// where lines follow it, those lines become a join point, a function
    /// of the branch's value and what they read, which each branch going
    /// on calls; a branch leaving answers the function itself. The same is
    /// made of each branch, and of the join point, in turn.
    fn joined(&self, mut body: d::Body, key: &FunctionKey) -> Result<d::Body, PassError> {
        let Some(at) = body
            .bindings
            .iter()
            .position(|binding| branches_leave(&binding.value))
        else {
            return Ok(body);
        };
        let result_type = key.signature.result;
        let rest = d::Body {
            bindings: body.bindings.split_off(at + 1),
            result: body.result,
        };
        let construct = body.bindings.pop().expect("the binding found");
        let Pattern::Bind(local) = construct.pattern else {
            unreachable!("hoisting binds each `if` and arms to a local of its own")
        };
        let last = rest.bindings.is_empty()
            && matches!(rest.result.kind, ExprKind::Local(result_local) if result_local == local);
        let join = if last {
            None
        } else {
            let live = live_in(&rest, local);
            let mut parameters = vec![construct.value.ty];
            parameters.extend(live.iter().map(|(_, ty)| *ty));
            let index = self.joins.next_join.get();
            self.joins.next_join.set(index + 1);
            let join = FunctionKey {
                name: key.name,
                signature: Signature {
                    parameters,
                    result: result_type,
                },
                instance: Instance::Join(index),
            };
            let rest = self.joined(rest, key)?;
            let locals = std::iter::once(local)
                .chain(live.iter().map(|(local, _)| *local))
                .enumerate()
                .map(|(at, local)| (local, Value(u32::try_from(at).expect("a sane arity"))))
                .collect();
            let body = self.compiled(rest)?;
            self.joins.functions.borrow_mut().push(Function {
                key: join.clone(),
                definition: Definition::Body(Box::new(Decision::Body { body, locals })),
            });
            Some(JoinContinuation { key: join, live })
        };
        let (module, span) = (construct.value.module, construct.value.span);
        let value =
            self.lower_returning_branches(construct.value, result_type, join.as_ref(), key)?;
        body.bindings.push(d::Binding {
            pattern: Pattern::Bind(local),
            value,
        });
        body.result = Expr {
            module,
            span,
            ty: result_type,
            kind: ExprKind::Local(local),
        };
        Ok(body)
    }

    /// An `if` or arms made to answer the function: each branch's body
    /// [`Self::joined`], its answer handed to `join` where there is one, and
    /// a `return` answering where it stands.
    fn lower_returning_branches(
        &self,
        construct: Expr,
        result_type: Type,
        join: Option<&JoinContinuation>,
        key: &FunctionKey,
    ) -> Result<Expr, PassError> {
        let branch = |branch: Expr| -> Result<Expr, PassError> {
            let ExprKind::Block(body) = branch.kind else {
                unreachable!("a hoisted branch must have a block body")
            };
            let mut body = *body;
            body.result = match body.result.kind {
                ExprKind::Return(value) => *value,
                kind => {
                    let result = Expr {
                        kind,
                        ..body.result
                    };
                    match join {
                        Some(JoinContinuation { key: join, live }) => {
                            let mut arguments = vec![result];
                            arguments.extend(live.iter().map(|(local, ty)| Expr {
                                module: branch.module,
                                span: branch.span,
                                ty: *ty,
                                kind: ExprKind::Local(*local),
                            }));
                            Expr {
                                module: branch.module,
                                span: branch.span,
                                ty: result_type,
                                kind: ExprKind::DirectCall(join.clone(), arguments),
                            }
                        }
                        None => result,
                    }
                }
            };
            Ok(Expr {
                module: branch.module,
                span: branch.span,
                ty: result_type,
                kind: ExprKind::Block(Box::new(self.joined(body, key)?)),
            })
        };
        let kind = match construct.kind {
            ExprKind::If(condition, yes, no) => {
                ExprKind::If(condition, Box::new(branch(*yes)?), Box::new(branch(*no)?))
            }
            ExprKind::Match(subject, arms) => ExprKind::Match(
                subject,
                arms.into_iter()
                    .map(|arm| {
                        Ok(d::Arm {
                            rows: arm.rows,
                            body: branch(arm.body)?,
                        })
                    })
                    .collect::<Result<_, PassError>>()?,
            ),
            _ => unreachable!("only an `if` or arms has branches that leave"),
        };
        Ok(Expr {
            module: construct.module,
            span: construct.span,
            ty: result_type,
            kind,
        })
    }

    fn body(&self, body: d::Body) -> Result<Body, PassError> {
        let body = d::Body {
            bindings: body
                .bindings
                .into_iter()
                .map(|binding| d::Binding {
                    pattern: binding.pattern,
                    value: tested(binding.value, self.prelude, self.symbols),
                })
                .collect(),
            result: tested(body.result, self.prelude, self.symbols),
        };
        self.compiled(hoisted(body, &mut 0))
    }

    /// `if subject is pattern then yes else no`, as a decision on the
    /// subject: each of the pattern's rows answers `yes`, and any other
    /// value `no`.
    fn test(
        &self,
        subject: Expr,
        alternatives: Vec<d::GuardedPattern>,
        yes: d::Body,
        no: d::Body,
    ) -> Result<Bound, PassError> {
        let subjects = [Subject {
            value: Value(0),
            ty: subject.ty,
        }];
        let yes = self.compiled(yes)?;
        let mut rows: Vec<Row> = alternatives
            .into_iter()
            .map(|d::GuardedPattern { pattern, guard }| Row {
                patterns: vec![pattern],
                guard: guard.into_iter().collect(),
                body: yes.clone(),
                locals: HashMap::default(),
            })
            .collect();
        rows.push(Row {
            patterns: vec![Pattern::Wild],
            guard: Vec::new(),
            body: self.compiled(no)?,
            locals: HashMap::default(),
        });
        let decision = self.plan(&rows, &subjects, &mut 1)?;
        Ok(Bound::Match {
            subject,
            decision: Box::new(decision),
        })
    }

    /// `subject is ( arms )`, as a decision on the subject: a row for each
    /// alternative of each arm, in order, each answering its arm's body.
    /// Checking found the arms cover every value.
    fn arms(&self, subject: Expr, arms: Vec<d::Arm>) -> Result<Bound, PassError> {
        let subjects = [Subject {
            value: Value(0),
            ty: subject.ty,
        }];
        let mut rows = Vec::new();
        for arm in arms {
            let ExprKind::Block(body) = arm.body.kind else {
                unreachable!("a hoisted arm must have a block body")
            };
            let body = self.compiled(*body)?;
            for d::GuardedPattern { pattern, guard } in arm.rows {
                rows.push(Row {
                    patterns: vec![pattern],
                    guard: guard.map(guard_tests).unwrap_or_default(),
                    body: body.clone(),
                    locals: HashMap::default(),
                });
            }
        }
        let decision = self.plan(&rows, &subjects, &mut 1)?;
        Ok(Bound::Match {
            subject,
            decision: Box::new(decision),
        })
    }

    /// A body [`hoisted`] already, whose `if`s each stand alone on a line,
    /// their branches hoisted too.
    fn compiled(&self, body: d::Body) -> Result<Body, PassError> {
        let bindings = body
            .bindings
            .into_iter()
            .map(|binding| {
                let unpack = self
                    .unpack(binding.pattern, binding.value.ty)
                    .map_err(|error| error.placed(binding.value.module, binding.value.span))?;
                let value = match binding.value.kind {
                    ExprKind::If(condition, yes, no) => {
                        let (ExprKind::Block(yes), ExprKind::Block(no)) = (yes.kind, no.kind)
                        else {
                            unreachable!("a hoisted branch must have a block body")
                        };
                        match condition.kind {
                            ExprKind::Is(subject, alternatives) => {
                                self.test(*subject, alternatives, *yes, *no)?
                            }
                            _ => Bound::If {
                                condition: *condition,
                                yes: Box::new(self.compiled(*yes)?),
                                no: Box::new(self.compiled(*no)?),
                            },
                        }
                    }
                    ExprKind::Match(subject, arms) => self.arms(*subject, arms)?,
                    _ => Bound::Value(binding.value),
                };
                Ok(Binding { unpack, value })
            })
            .collect::<Result<_, PassError>>()?;
        Ok(Body {
            bindings,
            result: body.result,
        })
    }

    fn unpack(&self, pattern: Pattern, ty: Type) -> Result<Unpack, PassError> {
        let fields = match (pattern, ty.kind()) {
            (Pattern::Wild, _) => return Ok(Unpack::Ignore),
            (Pattern::Bind(local), _) => return Ok(Unpack::Bind(local)),
            (Pattern::Record(named), TypeKind::Record(fields)) => {
                let mut named: HashMap<_, _> = named.into_iter().collect();
                let fields = fields
                    .iter()
                    .map(|(name, ty)| self.unpack(named.remove(name).unwrap_or(Pattern::Wild), *ty))
                    .collect::<Result<_, _>>()?;
                if !named.is_empty() {
                    return Err(error("a record pattern names a field its type lacks"));
                }
                fields
            }
            (Pattern::Product(members), TypeKind::Tuple(types)) => members
                .into_iter()
                .zip(types)
                .map(|(pattern, ty)| self.unpack(pattern, *ty))
                .collect::<Result<_, _>>()?,
            (Pattern::Constructor(constructor, patterns), TypeKind::Named(..)) => {
                let constructors = ty.constructors(self.data, self.symbols)?;
                let [(only, fields)] = constructors.as_slice() else {
                    return Err(error(format!(
                        "this binding needs a pattern that always matches, but `{}` is one of several constructors",
                        self.symbols.spelling(constructor)
                    )));
                };
                debug_assert_eq!(*only, constructor, "checking matched the constructor");
                patterns
                    .into_iter()
                    .zip(fields)
                    .map(|(pattern, ty)| self.unpack(pattern, *ty))
                    .collect::<Result<_, _>>()?
            }
            _ => {
                return Err(error(
                    "a binding takes a value apart only as names, records, tuples and a type's one constructor, which always match",
                ));
            }
        };
        Ok(Unpack::Fields { owner: ty, fields })
    }

    fn plan(
        &self,
        rows: &[Row],
        subjects: &[Subject],
        next: &mut u32,
    ) -> Result<Decision, PassError> {
        if let Some(clauses) = &self.clauses {
            let mut types = clauses.types.borrow_mut();
            for subject in subjects {
                types.entry(subject.value).or_insert_with(|| subject.ty);
            }
        }
        if rows.iter().any(|row| {
            row.patterns
                .iter()
                .any(|pattern| matches!(pattern, Pattern::As(..)))
        }) {
            let peeled: Vec<Row> = rows.iter().map(|row| named_whole(row, subjects)).collect();
            return self.plan(&peeled, subjects, next);
        }
        let Some(first) = rows.first() else {
            // A function taking `[]`, such as its structural `to_str`, has
            // no clauses because it can never be called.
            let uninhabited = subjects.iter().find(
                |subject| matches!(subject.ty.kind(), TypeKind::Variants(tags) if tags.is_empty()),
            );
            if let Some(subject) = uninhabited {
                return Ok(Decision::Unreachable {
                    subject: subject.value,
                    ty: subject.ty,
                });
            }
            return match &self.run_out {
                RunOut::NonExhaustive => Err(error("function clauses are not exhaustive")),
                RunOut::Unreachable(subject) => Ok(Decision::Unreachable {
                    subject: subject.value,
                    ty: subject.ty,
                }),
            };
        };
        let mut first = first.clone();
        if first.patterns.iter().all(irrefutable) {
            for (pattern, subject) in first.patterns.iter().zip(subjects) {
                if let Pattern::Bind(local) = pattern {
                    first.locals.insert(*local, subject.value);
                }
            }
            if first.guard.is_empty() {
                return Ok(Decision::Body {
                    body: first.body,
                    locals: first.locals,
                });
            }
            let condition = first.guard.remove(0);
            if let ExprKind::Is(subject, alternatives) = condition.kind {
                return self.let_test(
                    first,
                    *subject,
                    alternatives,
                    PatternMatrix { rows, subjects },
                    next,
                );
            }
            if matches!(condition.kind, ExprKind::Connective(Connective::Or, ..))
                && binds(&condition)
            {
                // Either side, as an `|` among a clause's patterns is: a row
                // for each, the left's tried first.
                let ExprKind::Connective(_, left, right) = condition.kind else {
                    unreachable!("matched above")
                };
                let mut either = Vec::with_capacity(rows.len() + 1);
                for side in [*left, *right] {
                    let mut row = first.clone();
                    row.guard = guard_tests(side)
                        .into_iter()
                        .chain(first.guard.iter().cloned())
                        .collect();
                    either.push(row);
                }
                either.extend(self.rest(&rows[1..], subjects)?);
                return self.plan(&either, subjects, next);
            }
            let rest = self.rest(&rows[1..], subjects)?;
            let otherwise = self.plan(&rest, subjects, next)?;
            let locals = first.locals.clone();
            let mut matching_rows = vec![first];
            matching_rows.extend(rest);
            let matched = self.plan(&matching_rows, subjects, next)?;
            let booleans = Type::named(self.prelude.bool_, Vec::new())
                .constructors(self.data, self.symbols)?;
            if booleans.len() != 2
                || booleans.iter().any(|(_, fields)| !fields.is_empty())
                || !booleans
                    .iter()
                    .any(|(name, _)| *name == self.prelude.bool_false)
                || !booleans
                    .iter()
                    .any(|(name, _)| *name == self.prelude.bool_true)
            {
                return Err(error(
                    "Bool must have fieldless False and True constructors",
                ));
            }
            let condition = self.body(d::Body {
                bindings: Vec::new(),
                result: condition,
            })?;
            return Ok(Decision::Guard {
                condition,
                locals,
                false_constructor: self.prelude.bool_false,
                true_constructor: self.prelude.bool_true,
                otherwise: Box::new(otherwise),
                matched: Box::new(matched),
            });
        }
        let column = rows
            .iter()
            .flat_map(|row| row.patterns.iter().enumerate())
            .find(|(_, pattern)| !irrefutable(pattern))
            .map(|(column, _)| column)
            .expect("a refutable pattern exists");
        let subject = &subjects[column];
        if let Some(split) = rows.iter().find_map(|row| ending(&row.patterns[column])) {
            return self.split(rows, subjects, column, split.clone(), next);
        }
        if let Some(member_types) = subject.ty.members() {
            let fields: Vec<_> = member_types
                .iter()
                .map(|_| {
                    let value = Value(*next);
                    *next = next.checked_add(1).expect("fewer than 2^32 plan values");
                    value
                })
                .collect();
            let mut specialized = Vec::with_capacity(rows.len());
            for mut row in rows.iter().cloned() {
                let normalized =
                    self.normalize_pattern(row.patterns[column].clone(), subject.ty)?;
                let replacement = match normalized {
                    Pattern::Wild => vec![Pattern::Wild; fields.len()],
                    Pattern::Bind(local) => {
                        row.locals.insert(local, subject.value);
                        vec![Pattern::Wild; fields.len()]
                    }
                    Pattern::Product(patterns) => patterns,
                    _ => unreachable!("record and tuple patterns normalize to a product"),
                };
                if replacement.len() != fields.len() {
                    return Err(error("a product pattern has the wrong field count"));
                }
                row.patterns.splice(column..=column, replacement);
                specialized.push(row);
            }
            let mut nested_subjects = subjects.to_vec();
            nested_subjects.splice(
                column..=column,
                fields
                    .iter()
                    .copied()
                    .zip(member_types)
                    .map(|(value, ty)| Subject { value, ty }),
            );
            return Ok(Decision::Record {
                subject: subject.value,
                owner: subject.ty,
                fields,
                decision: Box::new(self.plan(&specialized, &nested_subjects, next)?),
            });
        }
        if let Some(number) = self.numeral_column(rows, column, subject.ty) {
            let mut equal = Vec::new();
            let mut otherwise = Vec::new();
            for row in rows {
                match &row.patterns[column] {
                    Pattern::Number { magnitude, .. } if *magnitude == number => {
                        let mut row = row.clone();
                        row.patterns[column] = Pattern::Wild;
                        equal.push(row);
                    }
                    Pattern::Number { .. } => otherwise.push(row.clone()),
                    _ => {
                        equal.push(row.clone());
                        otherwise.push(row.clone());
                    }
                }
            }
            // Where rows below take successors apart, what a test found is
            // not known to them: a way taking `0` apart, past a test that
            // it is not `0`, is one no value goes, as the clauses were found
            // to cover every value.
            let destructured = rows
                .iter()
                .any(|row| matches!(row.patterns[column], Pattern::Constructor(..)));
            let below = if destructured {
                Self {
                    run_out: RunOut::Unreachable(subject.clone()),
                    ..self.clone()
                }
            } else {
                self.clone()
            };
            return Ok(Decision::Numeral {
                subject: subject.value,
                number,
                equal: Box::new(below.plan(&equal, subjects, next)?),
                otherwise: Box::new(below.plan(&otherwise, subjects, next)?),
            });
        }
        let constructors = subject.ty.constructors(self.data, self.symbols)?;
        let mut arms = Vec::with_capacity(constructors.len());
        for (constructor, field_types) in constructors {
            let fields: Vec<_> = field_types
                .iter()
                .map(|_| {
                    let value = Value(*next);
                    *next = next.checked_add(1).expect("fewer than 2^32 plan values");
                    value
                })
                .collect();
            let mut specialized = Vec::new();
            for mut row in rows.iter().cloned() {
                let normalized =
                    self.normalize_pattern(row.patterns[column].clone(), subject.ty)?;
                let replacement = match normalized {
                    Pattern::Wild => vec![Pattern::Wild; fields.len()],
                    Pattern::Bind(local) => {
                        row.locals.insert(local, subject.value);
                        vec![Pattern::Wild; fields.len()]
                    }
                    Pattern::Constructor(found, patterns) if found == constructor => patterns,
                    Pattern::Constructor(_, _) => continue,
                    _ => unreachable!("patterns normalize to wildcard, bind, or constructor"),
                };
                if replacement.len() != fields.len() {
                    return Err(error("constructor pattern has the wrong field count"));
                }
                row.patterns.splice(column..=column, replacement);
                specialized.push(row);
            }
            let mut arm_subjects = subjects.to_vec();
            arm_subjects.splice(
                column..=column,
                fields
                    .iter()
                    .copied()
                    .zip(field_types)
                    .map(|(value, ty)| Subject { value, ty }),
            );
            arms.push(DecisionArm {
                constructor,
                fields,
                decision: Box::new(self.plan(&specialized, &arm_subjects, next)?),
            });
        }
        Ok(Decision::Match {
            subject: subject.value,
            owner: subject.ty,
            arms,
        })
    }

    /// The rows with `first`'s guard asking `subject is alternatives`
    /// next: the subject worked out as a column of its own, which `first`
    /// matches against each alternative, its rest asked after, and every
    /// other row takes anything in. Where none matches, or what follows
    /// fails, the rows below are tried, as a guard failing is.
    fn let_test(
        &self,
        first: Row,
        subject: Expr,
        alternatives: Vec<d::GuardedPattern>,
        PatternMatrix { rows, subjects }: PatternMatrix<'_>,
        next: &mut u32,
    ) -> Result<Decision, PassError> {
        let value = Value(*next);
        *next = next.checked_add(1).expect("fewer than 2^32 plan values");
        let mut tested = subjects.to_vec();
        tested.push(Subject {
            value,
            ty: subject.ty,
        });
        let mut below = Vec::with_capacity(alternatives.len() + rows.len());
        for d::GuardedPattern { pattern, guard } in alternatives {
            let mut row = first.clone();
            row.patterns.push(pattern);
            row.guard = guard
                .into_iter()
                .chain(first.guard.iter().cloned())
                .collect();
            below.push(row);
        }
        for mut row in self.rest(&rows[1..], subjects)? {
            row.patterns.push(Pattern::Wild);
            below.push(row);
        }
        let subject = self.body(d::Body {
            bindings: Vec::new(),
            result: subject,
        })?;
        Ok(Decision::Let {
            value,
            subject,
            locals: first.locals,
            decision: Box::new(self.plan(&below, &tested, next)?),
        })
    }

    /// The rows tried where the row above them fails: themselves, or where
    /// they are a function's clauses, one row taking anything that calls a
    /// join point planned from them, handed each value matched and each
    /// one they have bound. A row's guard, a test in it, or a list's end
    /// failing has every row below it planned again on each way it fails,
    /// and each of those again, which a join point plans once. Rows no
    /// more than a catch-all are kept, as copying one copies nothing more.
    fn rest(&self, rest: &[Row], subjects: &[Subject]) -> Result<Vec<Row>, PassError> {
        let Some(clauses) = &self.clauses else {
            return Ok(rest.to_vec());
        };
        let plain = |row: &Row| row.guard.is_empty() && row.patterns.iter().all(irrefutable);
        if rest.is_empty() || matches!(rest, [only] if plain(only)) {
            return Ok(rest.to_vec());
        }
        let mut inputs: Vec<(Value, Type)> = subjects
            .iter()
            .map(|subject| (subject.value, subject.ty))
            .collect();
        let mut bound: Vec<Value> = rest
            .iter()
            .flat_map(|row| row.locals.values().copied())
            .filter(|value| !inputs.iter().any(|(inputs, _)| inputs == value))
            .collect();
        bound.sort_unstable_by_key(|value| value.0);
        bound.dedup();
        {
            let types = clauses.types.borrow();
            for value in bound {
                let ty = types
                    .get(&value)
                    .copied()
                    .ok_or_else(|| error("a value a row bound has a type"))?;
                inputs.push((value, ty));
            }
        }
        let renumbered: HashMap<Value, Value> = inputs
            .iter()
            .enumerate()
            .map(|(at, (value, _))| (*value, Value(u32::try_from(at).expect("a sane arity"))))
            .collect();
        let join_subjects: Vec<Subject> = subjects
            .iter()
            .map(|subject| Subject {
                value: renumbered[&subject.value],
                ty: subject.ty,
            })
            .collect();
        let join_rows: Vec<Row> = rest
            .iter()
            .map(|row| Row {
                locals: row
                    .locals
                    .iter()
                    .map(|(local, value)| (*local, renumbered[value]))
                    .collect(),
                ..row.clone()
            })
            .collect();
        let key = self.create_join_key(
            &clauses.function,
            inputs.iter().map(|(_, ty)| *ty).collect(),
        );
        // The rows are tried only where the rows above failed, which this
        // plan does not know: a way it leaves for no row is one the rows
        // above took, as the clauses were found to cover every value.
        let run_out = join_subjects.first().map_or_else(
            || self.run_out.clone(),
            |subject| RunOut::Unreachable(subject.clone()),
        );
        let joined = Clauses::of(&clauses.function);
        joined
            .types
            .borrow_mut()
            .extend(inputs.iter().map(|(value, ty)| (renumbered[value], *ty)));
        let planning = Self {
            clauses: Some(Rc::new(joined)),
            run_out,
            ..self.clone()
        };
        let mut next = u32::try_from(inputs.len()).expect("a sane arity");
        let decision = planning.plan(&join_rows, &join_subjects, &mut next)?;
        self.joins.functions.borrow_mut().push(Function {
            key: key.clone(),
            definition: Definition::Body(Box::new(decision)),
        });
        let (module, span) = (rest[0].body.result.module, rest[0].body.result.span);
        let mut locals = HashMap::default();
        let arguments = inputs
            .iter()
            .map(|(value, ty)| {
                let local = self.minted_local();
                locals.insert(local, *value);
                Expr {
                    module,
                    span,
                    ty: *ty,
                    kind: ExprKind::Local(local),
                }
            })
            .collect();
        let call = Expr {
            module,
            span,
            ty: clauses.function.signature.result,
            kind: ExprKind::DirectCall(key, arguments),
        };
        Ok(vec![Row {
            patterns: vec![Pattern::Wild; subjects.len()],
            guard: Vec::new(),
            body: Body {
                bindings: Vec::new(),
                result: call,
            },
            locals,
        }])
    }

    /// Split the list in `column` as `split` does, the front and back two
    /// columns more. Each row ending its list in as many elements matches
    /// them there, taking anything in the list itself; every other row is
    /// left as it was, taking anything in the two.
    fn split(
        &self,
        rows: &[Row],
        subjects: &[Subject],
        column: usize,
        split: Split,
        next: &mut u32,
    ) -> Result<Decision, PassError> {
        let subject = &subjects[column];
        let count = split.last.len();
        let mut fresh = || {
            let value = Value(*next);
            *next = next.checked_add(1).expect("fewer than 2^32 plan values");
            value
        };
        let (front, back) = (fresh(), fresh());
        // Where the first row is split here, every way its end does not
        // match goes on to the rows below it: one join point, not a copy of
        // them for each way.
        let rows = match rows.split_first() {
            Some((first, below))
                if ending(&first.patterns[column]).is_some_and(|own| own.last.len() == count) =>
            {
                let mut rows = vec![first.clone()];
                rows.extend(self.rest(below, subjects)?);
                rows
            }
            _ => rows.to_vec(),
        };
        let mut specialized = Vec::with_capacity(rows.len());
        for row in &rows {
            let mut row = row.clone();
            let (front, back) = match ending(&row.patterns[column]) {
                Some(split) if split.last.len() == count => {
                    let split = split.clone();
                    row.patterns[column] = Pattern::Wild;
                    (split.front, Pattern::List(split.last, None))
                }
                _ => (Pattern::Wild, Pattern::Wild),
            };
            row.patterns.push(front);
            row.patterns.push(back);
            specialized.push(row);
        }
        let mut split_subjects = subjects.to_vec();
        split_subjects.extend([front, back].map(|value| Subject {
            value,
            ty: subject.ty,
        }));
        let below = Self {
            run_out: RunOut::Unreachable(subject.clone()),
            ..self.clone()
        };
        Ok(Decision::Split {
            subject: subject.value,
            count,
            len: split.len,
            take: split.take,
            drop: split.drop,
            front,
            back,
            decision: Box::new(below.plan(&specialized, &split_subjects, next)?),
        })
    }

    /// The numeral a column of naturals is first tested for, where every
    /// pattern in it is a numeral or takes anything, and some numeral is
    /// past [`PEELED_NUMERALS`]: then each is one test.
    ///
    /// A small numeral is taken apart instead, a successor at a time. That
    /// is as few matches as tests, and what it says is more: past `0` a
    /// number is a successor, which a definition counting down takes apart.
    /// A column also taking successors apart is taken apart,
    /// numerals and all, since a test says nothing about what a successor
    /// holds; up to [`PEELED_SUCCESSORS`]. Past that, taking a numeral
    /// apart is a match for each successor in it, for each row, so its
    /// numerals are tested first, and the rows taking successors apart are
    /// tried on each way as rows taking anything are.
    fn numeral_column(&self, rows: &[Row], column: usize, ty: Type) -> Option<num_bigint::BigUint> {
        if ty != Type::named(self.prelude.nat, Vec::new()) {
            return None;
        }
        let mut first = None;
        let mut largest = num_bigint::BigUint::ZERO;
        let mut peeled = PEELED_NUMERALS;
        for row in rows {
            match &row.patterns[column] {
                Pattern::Number {
                    magnitude,
                    sign: Sign::Nonnegative,
                } => {
                    first.get_or_insert_with(|| magnitude.clone());
                    largest = largest.max(magnitude.clone());
                }
                Pattern::Wild | Pattern::Bind(_) => {}
                Pattern::Constructor(..) => peeled = PEELED_SUCCESSORS,
                _ => return None,
            }
        }
        first.filter(|_| largest > num_bigint::BigUint::from(peeled))
    }

    fn normalize_pattern(&self, pattern: Pattern, expected: Type) -> Result<Pattern, PassError> {
        match pattern {
            Pattern::Number { magnitude, sign } => self.number_pattern(magnitude, sign, expected),
            Pattern::Range => Err(error(
                "a range pattern is a test, which only a clause's guard makes",
            )),
            Pattern::String => Err(error(
                "a string pattern is a test, which only a clause's guard makes",
            )),
            Pattern::Ending => Err(error("this list suffix pattern requires a clause")),
            Pattern::List(elements, rest) => {
                let mut tail = rest.map_or(
                    Pattern::Constructor(self.prelude.list_nil, Vec::new()),
                    |rest| *rest,
                );
                for element in elements.into_iter().rev() {
                    tail = Pattern::Constructor(self.prelude.list_cons, vec![element, tail]);
                }
                Ok(tail)
            }
            // A field the pattern does not name is taken whatever it is.
            Pattern::Record(mut fields) => {
                let TypeKind::Record(expected) = expected.kind() else {
                    return Err(error("record pattern does not have a record type"));
                };
                if fields.iter().any(|(found, _)| {
                    !expected
                        .iter()
                        .any(|(expected_name, _)| expected_name == found)
                }) {
                    return Err(error("record pattern names a field its type lacks"));
                }
                Ok(Pattern::Product(
                    expected
                        .iter()
                        .map(|(expected_name, _)| {
                            fields
                                .iter()
                                .position(|(found, _)| found == expected_name)
                                .map_or(Pattern::Wild, |at| fields.swap_remove(at).1)
                        })
                        .collect(),
                ))
            }
            product @ Pattern::Product(_) => Ok(product),
            other => Ok(other),
        }
    }

    fn number_pattern(
        &self,
        magnitude: num_bigint::BigUint,
        sign: Sign,
        expected: Type,
    ) -> Result<Pattern, PassError> {
        let TypeKind::Named(name, arguments) = expected.kind() else {
            return Err(error("numeric pattern does not have a named type"));
        };
        if !arguments.is_empty() {
            return Err(error("numeric pattern type unexpectedly has arguments"));
        }
        if *name == self.prelude.nat {
            if sign.is_negative() {
                return Err(error("a negative pattern cannot match Nat"));
            }
            return self.natural_pattern(&magnitude);
        }
        if *name == self.prelude.int {
            let constructors = &self.data[name].constructors;
            if constructors.len() != 2 {
                return Err(error("Int must have positive and negative constructors"));
            }
            // The natural inside is a numeral too, tested where it is taken
            // apart rather than counted down here.
            if sign.is_negative() && magnitude != num_bigint::BigUint::ZERO {
                let predecessor = magnitude - 1u8;
                return Ok(Pattern::Constructor(
                    constructors[1].name,
                    vec![Pattern::Number {
                        magnitude: predecessor,
                        sign: Sign::Nonnegative,
                    }],
                ));
            }
            return Ok(Pattern::Constructor(
                constructors[0].name,
                vec![Pattern::Number {
                    magnitude,
                    sign: Sign::Nonnegative,
                }],
            ));
        }
        Err(error("a numeric pattern must infer as Nat or Int"))
    }

    fn natural_pattern(&self, magnitude: &num_bigint::BigUint) -> Result<Pattern, PassError> {
        const MAX_PATTERN_MAGNITUDE: usize = 1_024;
        let count = magnitude
            .to_usize()
            .filter(|count| *count <= MAX_PATTERN_MAGNITUDE)
            .ok_or_else(|| error("numeric pattern is too large to lower structurally"))?;
        let constructors = &self.data[&self.prelude.nat].constructors;
        if constructors.len() != 2
            || !constructors[0].fields.is_empty()
            || constructors[1].fields.len() != 1
        {
            return Err(error("Nat does not have the required zero/successor shape"));
        }
        let mut pattern = Pattern::Constructor(constructors[0].name, Vec::new());
        for _ in 0..count {
            pattern = Pattern::Constructor(constructors[1].name, vec![pattern]);
        }
        Ok(pattern)
    }
}

mod scrutinees;
use scrutinees::{binds, branches_leave, exported, guard_tests, hoisted, live_in, tested};

/// The list's end `pattern` takes apart, where it is one: alone, or as the
/// rest of a list naming no element before it.
/// `row` with each whole value its patterns name bound to its subject,
/// and taken apart by what the name stood for.
fn named_whole(row: &Row, subjects: &[Subject]) -> Row {
    let mut row = row.clone();
    for (pattern, subject) in row.patterns.iter_mut().zip(subjects) {
        while let Pattern::As(local, inner) = pattern {
            row.locals.insert(*local, subject.value);
            *pattern = std::mem::replace(&mut **inner, Pattern::Wild);
        }
    }
    row
}

fn ending(pattern: &Pattern) -> Option<&Split> {
    match pattern {
        Pattern::Split(split) => Some(split),
        Pattern::List(elements, Some(rest)) if elements.is_empty() => ending(rest),
        _ => None,
    }
}

const fn irrefutable(pattern: &Pattern) -> bool {
    matches!(pattern, Pattern::Wild | Pattern::Bind(_))
}

fn error(message: impl Into<String>) -> PassError {
    PassError::from(message.into())
}

#[cfg(test)]
mod tests;
