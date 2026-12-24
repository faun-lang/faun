//! Compile ordered clauses and bindings into explicit decisions.
//!
//! First-order HIR enters here. Decisions separate pattern tests from Barb
//! emission.

#![allow(
    clippy::too_many_lines,
    reason = "functions here predate the 40-line limit and are still to split"
)]

use crate::literal::Sign;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use num_traits::ToPrimitive;

use crate::blessed::PreludeIds;
use crate::context::Context;
use crate::declarations::Data;
use crate::diagnostic::{Defect, LocateDefect, ModuleSite, PassError, StepError, defect};
use crate::first_order::{self as d, Expr, ExprKind};
use crate::hir::LocalId;
use crate::specialize::{Connective, FunctionKey, Pattern, Signature, Split, Type, TypeKind};
use crate::{Symbol, Symbols};

#[derive(Clone, Debug)]
pub(crate) struct Program {
    pub(crate) entry: Option<FunctionKey>,
    pub(crate) functions: Vec<Function>,
    pub(crate) bodies: Bodies,
    pub(crate) data: HashMap<Symbol, Data>,
}

#[derive(Clone, Debug)]
pub(crate) struct Function {
    pub(crate) key: FunctionKey,
    pub(crate) site: ModuleSite,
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

#[derive(Clone, Debug)]
pub(crate) enum Bound {
    Value(Expr),
    If {
        condition: Expr,
        yes: Box<Body>,
        no: Box<Body>,
    },
    Match {
        subject: Expr,
        decision: Box<Decision>,
    },
}

/// Every unpack has one possible constructor and uses declaration order.
#[derive(Clone, Debug)]
pub(crate) enum Unpack {
    Ignore,
    Bind(LocalId),
    Fields { owner: Type, fields: Vec<Self> },
}

/// Compile functions even when the entry does not reach them.
pub(crate) fn compile(program: d::Program, cx: &Context) -> Result<Program, PassError> {
    let joins = Joins::default();
    let bodies = RefCell::default();
    let mut functions = Vec::with_capacity(program.functions.len());
    for function in program.functions {
        let site = function.site;
        let compiler = Compiler {
            data: &program.data,
            prelude: &cx.prelude,
            symbols: &cx.symbols,
            run_out: RunOut::NonExhaustive,
            joins: &joins,
            bodies: &bodies,
            name: function.key.name,
            clauses: None,
            steps: None,
        };
        functions.push(compiler.function(function).or_defect_at(site)?);
    }
    functions.extend(joins.take_defined());
    let mut bodies = bodies.into_inner();
    share(&functions, &mut bodies, &joins);
    functions.extend(joins.take_defined());
    Ok(Program {
        entry: program.entry,
        functions,
        bodies,
        data: program.data,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Value(pub(crate) u32);

struct PatternMatrix<'a> {
    rows: &'a [Row],
    subjects: &'a [Subject],
}

struct LiveLocal {
    local: LocalId,
    ty: Type,
}

#[derive(Clone, Copy)]
struct LetSubject {
    value: BodyId,
    ty: Type,
}

/// What a column's patterns are specialized to.
#[derive(Clone, Copy)]
enum Head {
    Product,
    Constructor(Symbol),
}

#[derive(Clone, Debug)]
struct Subject {
    value: Value,
    ty: Type,
}

#[derive(Clone, Debug)]
struct Row {
    patterns: Vec<Pattern>,
    guard: Vec<Rc<GuardTest>>,
    body: BodyId,
    locals: HashMap<LocalId, Value>,
}

/// A test of a guard, whose value is compiled once for every path.
#[derive(Debug)]
struct GuardTest {
    test: Expr,
    value: OnceCell<BodyId>,
}

/// What is left to test once a constructor no clause names has matched.
struct UnnamedRows {
    named: HashSet<Symbol>,
    rows: Vec<Row>,
    subjects: Vec<Subject>,
}

#[derive(Clone, Debug)]
pub(crate) enum Decision {
    Body {
        body: BodyId,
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
    Let {
        value: Value,
        subject: BodyId,
        locals: HashMap<LocalId, Value>,
        decision: Box<Self>,
    },
    /// A block guard's bindings must execute before its test.
    Guard {
        condition: BodyId,
        locals: HashMap<LocalId, Value>,
        otherwise: Box<Self>,
        matched: Box<Self>,
    },
    /// Use one numeral test where peeling successors would require many
    /// matches.
    Numeral {
        subject: Value,
        number: num_bigint::BigUint,
        equal: Box<Self>,
        otherwise: Box<Self>,
    },
    /// A list shorter than `count` is split before its first element.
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
    /// A failed test below a split may be impossible after the parent match.
    Unreachable { subject: Value, ty: Type },
}

#[derive(Clone, Debug)]
pub(crate) struct DecisionArm {
    pub(crate) constructor: Symbol,
    pub(crate) fields: Vec<Value>,
    pub(crate) decision: Box<Decision>,
}

/// Peeling small numerals allows range analysis to track constructor fields.
const PEELED_NUMERALS: u8 = 8;

/// In a mixed column the successor pattern already requires peeling.
const PEELED_SUCCESSORS: u8 = 64;

/// The most arms the constructors no clause names may repeat the remaining
/// tests in. Later passes specialize and merge a few copies.
const COPIED_ARMS: usize = 1_024;

/// The most steps a match in a body is planned in, where a failed test copies
/// the arms after it. Past that it becomes a function, whose clauses share
/// them.
const COPYING_STEPS: usize = 1_024;

#[derive(Clone)]
struct Compiler<'a> {
    data: &'a HashMap<Symbol, Data>,
    prelude: &'a PreludeIds,
    symbols: &'a Symbols,
    run_out: RunOut,
    joins: &'a Joins,
    bodies: &'a RefCell<Bodies>,
    /// The name of the function being compiled, and of its joins.
    name: Symbol,
    clauses: Option<&'a Clauses>,
    /// How many of [`COPYING_STEPS`] are left.
    steps: Option<&'a Cell<usize>>,
}

/// The rows of a function, which share those after a failed test in a join.
struct Clauses {
    result: Type,
    types: RefCell<HashMap<Value, Type>>,
}

mod bodies;
mod joins;
mod shared;
pub(crate) use bodies::{Bodies, BodyId};
use joins::Joins;
use shared::share;

#[derive(Clone)]
enum RunOut {
    NonExhaustive,
    /// A split can repeat a fact established before it, so a locally unmatched
    /// branch can be unreachable despite complete coverage.
    Unreachable(Subject),
}

impl Compiler<'_> {
    fn function(&self, function: d::Function) -> Result<Function, StepError> {
        let definition = match function.definition {
            d::Definition::External(provider) => Definition::External(provider),
            d::Definition::Body(clauses) => {
                let rows = self.clause_rows(clauses, &function.key)?;
                let decision = self.plan_clauses(&function.key, &rows)?;
                Definition::Body(Box::new(decision))
            }
        };
        Ok(Function {
            key: function.key,
            site: function.site,
            definition,
        })
    }

    fn clause_rows(
        &self,
        clauses: Vec<d::Clause>,
        key: &FunctionKey,
    ) -> Result<Vec<Row>, StepError> {
        clauses
            .into_iter()
            .map(|clause| {
                Ok(Row {
                    patterns: clause.patterns,
                    guard: clause.guard.map(guard_tests).unwrap_or_default(),
                    body: self.tail_body(clause.body, key)?,
                    locals: HashMap::default(),
                })
            })
            .collect()
    }

    fn plan_clauses(&self, key: &FunctionKey, rows: &[Row]) -> Result<Decision, StepError> {
        let subjects: Vec<_> = key
            .signature
            .parameters
            .iter()
            .enumerate()
            .map(|(index, ty)| Subject {
                value: Value(u32::try_from(index).expect("a sane arity")),
                ty: *ty,
            })
            .collect();
        let Signature { parameters, result } = key.signature.clone();
        self.plan_function(parameters, result, rows, &subjects)
    }

    fn normalize_tests(&self, body: d::Body) -> d::Body {
        d::Body {
            bindings: body
                .bindings
                .into_iter()
                .map(|binding| d::Binding {
                    pattern: binding.pattern,
                    value: tested(binding.value, self.prelude, self.symbols),
                })
                .collect(),
            result: tested(body.result, self.prelude, self.symbols),
        }
    }

    fn tail_body(&self, body: d::Body, key: &FunctionKey) -> Result<BodyId, StepError> {
        let body = self.normalize_tests(body);
        let body = self.joins.hoist(body, self.symbols);
        let body = exported(body);
        let body = self.joined(body, key)?;
        self.selected(body, key.signature.result)
    }

    fn value(&self, value: Expr) -> Result<BodyId, StepError> {
        let ty = value.ty;
        let body = self.normalize_tests(d::Body {
            bindings: Vec::new(),
            result: value,
        });
        self.selected(self.joins.hoist(body, self.symbols), ty)
    }

    /// Compile a body for decisions to select.
    fn selected(&self, body: d::Body, result: Type) -> Result<BodyId, StepError> {
        let body = self.compiled(body)?;
        Ok(self.bodies.borrow_mut().add(body, result))
    }

    fn test(
        &self,
        subject: Expr,
        alternatives: Vec<d::GuardedPattern>,
        yes: d::Body,
        no: d::Body,
        result: Type,
    ) -> Result<Bound, StepError> {
        let yes = self.selected(yes, result)?;
        let mut rows: Vec<Row> = alternatives
            .into_iter()
            .map(|d::GuardedPattern { pattern, guard }| Row {
                patterns: vec![pattern],
                guard: guard.map(GuardTest::new).into_iter().collect(),
                body: yes,
                locals: HashMap::default(),
            })
            .collect();
        rows.push(Row {
            patterns: vec![Pattern::Wild],
            guard: Vec::new(),
            body: self.selected(no, result)?,
            locals: HashMap::default(),
        });
        self.match_subject(subject, &rows, result)
    }

    /// Arms are already known to cover the scrutinee.
    fn arms(&self, subject: Expr, arms: Vec<d::Arm>, result: Type) -> Result<Bound, StepError> {
        let mut rows = Vec::new();
        for arm in arms {
            let ExprKind::Block(body) = arm.body.kind else {
                unreachable!("a hoisted arm must have a block body")
            };
            let body = self.selected(*body, result)?;
            for d::GuardedPattern { pattern, guard } in arm.rows {
                rows.push(Row {
                    patterns: vec![pattern],
                    guard: guard.map(guard_tests).unwrap_or_default(),
                    body,
                    locals: HashMap::default(),
                });
            }
        }
        self.match_subject(subject, &rows, result)
    }

    fn match_subject(&self, subject: Expr, rows: &[Row], result: Type) -> Result<Bound, StepError> {
        let subjects = [Subject {
            value: Value(0),
            ty: subject.ty,
        }];
        let steps = Cell::new(COPYING_STEPS);
        // A match in a clause's guard has values and rows of its own.
        let copying = Compiler {
            run_out: RunOut::NonExhaustive,
            clauses: None,
            steps: Some(&steps),
            ..self.clone()
        };
        let planned = copying.plan(rows, &subjects, &mut 1);
        if steps.get() == 0 {
            return Ok(Bound::Value(self.outlined(subject, rows, result)?));
        }
        Ok(Bound::Match {
            subject,
            decision: Box::new(planned?),
        })
    }

    fn compiled(&self, body: d::Body) -> Result<Body, StepError> {
        let bindings = body
            .bindings
            .into_iter()
            .map(|binding| {
                let (site, ty) = (binding.value.site(), binding.value.ty);
                if self
                    .names_one_of_several(&binding.pattern, binding.value.ty)
                    .or_defect_at(site)?
                {
                    return self.narrowed(binding.pattern, binding.value);
                }
                let unpack = self
                    .unpack(binding.pattern, binding.value.ty)
                    .or_defect_at(site)?;
                let value = match binding.value.kind {
                    ExprKind::If(condition, yes, no) => {
                        let (ExprKind::Block(yes), ExprKind::Block(no)) = (yes.kind, no.kind)
                        else {
                            unreachable!("a hoisted branch must have a block body")
                        };
                        match condition.kind {
                            ExprKind::Is(subject, alternatives) => self
                                .test(*subject, alternatives, *yes, *no, ty)
                                .or_defect_at(site)?,
                            _ => Bound::If {
                                condition: *condition,
                                yes: Box::new(self.compiled(*yes)?),
                                no: Box::new(self.compiled(*no)?),
                            },
                        }
                    }
                    ExprKind::Match(subject, arms) => {
                        self.arms(*subject, arms, ty).or_defect_at(site)?
                    }
                    _ => Bound::Value(binding.value),
                };
                Ok(Binding { unpack, value })
            })
            .collect::<Result<_, StepError>>()?;
        Ok(Body {
            bindings,
            result: body.result,
        })
    }

    /// Whether a binding's pattern names a constructor of a type with
    /// others. Coverage accepts that only where the others cannot be built,
    /// as `Error` of `Result(a, [])`.
    fn names_one_of_several(&self, pattern: &Pattern, ty: Type) -> Result<bool, Defect> {
        let parts: Vec<(&Pattern, Type)> = match (pattern, ty.kind()) {
            (Pattern::As(_, inner), _) => vec![(&**inner, ty)],
            (Pattern::Constructor(constructor, patterns), _) => {
                if ty.constructors(self.data, self.symbols)?.len() > 1 {
                    return Ok(true);
                }
                let fields = ty
                    .fields_of(*constructor, self.data, self.symbols)?
                    .ok_or_else(|| defect("a binding names a constructor its type lacks"))?;
                patterns.iter().zip(fields).collect()
            }
            (Pattern::Product(members), TypeKind::Tuple(types)) => {
                members.iter().zip(types.iter().copied()).collect()
            }
            (Pattern::Record(named), TypeKind::Record(fields)) => named
                .iter()
                .filter_map(|(name, pattern)| {
                    let (_, ty) = fields.iter().find(|(field, _)| field == name)?;
                    Some((pattern, *ty))
                })
                .collect(),
            _ => Vec::new(),
        };
        for (part, ty) in parts {
            if self.names_one_of_several(part, ty)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A binding compiled as an `is` with one arm, whose value is the names
    /// the pattern binds.
    fn narrowed(&self, pattern: Pattern, value: Expr) -> Result<Binding, StepError> {
        let site = value.site();
        let mut bound = Vec::new();
        self.bound_types(&pattern, value.ty, &mut bound)
            .or_defect_at(site)?;
        let local = |(local, ty): &(LocalId, Type)| Expr {
            module: value.module,
            span: value.span,
            ty: *ty,
            kind: ExprKind::Local(*local),
        };
        let (unpack, kind, ty) = match bound.as_slice() {
            [] => (
                Unpack::Ignore,
                ExprKind::Record(Vec::new()),
                Type::record(Vec::new(), self.symbols),
            ),
            [only] => (Unpack::Bind(only.0), ExprKind::Local(only.0), only.1),
            _ => {
                let ty = Type::tuple(bound.iter().map(|(_, ty)| *ty).collect());
                let fields = bound
                    .iter()
                    .map(|(local, _)| Unpack::Bind(*local))
                    .collect();
                let members = bound.iter().map(local).collect();
                (
                    Unpack::Fields { owner: ty, fields },
                    ExprKind::Tuple(members),
                    ty,
                )
            }
        };
        let result = Expr {
            module: value.module,
            span: value.span,
            ty,
            kind,
        };
        let body = Body {
            bindings: Vec::new(),
            result,
        };
        let row = Row {
            patterns: vec![pattern],
            guard: Vec::new(),
            body: self.bodies.borrow_mut().add(body, ty),
            locals: HashMap::default(),
        };
        let value = self.match_subject(value, &[row], ty).or_defect_at(site)?;
        Ok(Binding { unpack, value })
    }

    fn bound_types(
        &self,
        pattern: &Pattern,
        ty: Type,
        bound: &mut Vec<(LocalId, Type)>,
    ) -> Result<(), Defect> {
        match (pattern, ty.kind()) {
            (Pattern::Bind(local), _) => bound.push((*local, ty)),
            (Pattern::As(local, inner), _) => {
                bound.push((*local, ty));
                self.bound_types(inner, ty, bound)?;
            }
            (Pattern::Constructor(constructor, patterns), _) => {
                let fields = ty
                    .fields_of(*constructor, self.data, self.symbols)?
                    .ok_or_else(|| defect("a binding names a constructor its type lacks"))?;
                for (pattern, ty) in patterns.iter().zip(fields) {
                    self.bound_types(pattern, ty, bound)?;
                }
            }
            (Pattern::Product(members), TypeKind::Tuple(types)) => {
                for (pattern, ty) in members.iter().zip(types) {
                    self.bound_types(pattern, *ty, bound)?;
                }
            }
            (Pattern::Record(named), TypeKind::Record(fields)) => {
                for (name, pattern) in named {
                    let (_, ty) = fields
                        .iter()
                        .find(|(field, _)| field == name)
                        .ok_or_else(|| defect("a record pattern names a field its type lacks"))?;
                    self.bound_types(pattern, *ty, bound)?;
                }
            }
            (Pattern::Wild, _) => {}
            _ => return Err(defect("a binding's pattern cannot be unpacked")),
        }
        Ok(())
    }

    fn unpack(&self, pattern: Pattern, ty: Type) -> Result<Unpack, Defect> {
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
                    return Err(defect("a record pattern names a field its type lacks"));
                }
                fields
            }
            (Pattern::Product(members), TypeKind::Tuple(types)) => members
                .into_iter()
                .zip(types)
                .map(|(pattern, ty)| self.unpack(pattern, *ty))
                .collect::<Result<_, _>>()?,
            (Pattern::Constructor(constructor, patterns), _) => {
                let constructors = ty.constructors(self.data, self.symbols)?;
                let [(only, fields)] = constructors.as_slice() else {
                    return Err(defect("a binding's constructor is one of several"));
                };
                debug_assert_eq!(*only, constructor, "checking matched the constructor");
                patterns
                    .into_iter()
                    .zip(fields)
                    .map(|(pattern, ty)| self.unpack(pattern, *ty))
                    .collect::<Result<_, _>>()?
            }
            _ => {
                return Err(defect("a binding's pattern cannot be unpacked"));
            }
        };
        Ok(Unpack::Fields { owner: ty, fields })
    }

    /// Test the first row's first refutable column. A constructor's fields
    /// take its column's place, so a list's head is tested before the next
    /// cell is matched, and a failed head demands no more of the list.
    fn plan(
        &self,
        rows: &[Row],
        subjects: &[Subject],
        next: &mut u32,
    ) -> Result<Decision, StepError> {
        if let Some(steps) = self.steps {
            let left = steps.get().checked_sub(1);
            steps.set(left.ok_or_else(|| defect("a match took too many steps to plan"))?);
        }
        if let Some(clauses) = self.clauses {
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
            return self.unmatched(subjects);
        };
        let matrix = PatternMatrix { rows, subjects };
        match first
            .patterns
            .iter()
            .position(|pattern| !irrefutable(pattern))
        {
            Some(column) => self.test_column(matrix, column, next),
            None => self.matched_row(first.clone(), matrix, next),
        }
    }

    fn unmatched(&self, subjects: &[Subject]) -> Result<Decision, StepError> {
        // A function taking `[]` has no clauses because it cannot be
        // called.
        let uninhabited = subjects.iter().find(
            |subject| matches!(subject.ty.kind(), TypeKind::Variants(tags) if tags.is_empty()),
        );
        if let Some(subject) = uninhabited {
            return Ok(Decision::Unreachable {
                subject: subject.value,
                ty: subject.ty,
            });
        }
        match &self.run_out {
            RunOut::NonExhaustive => Err(defect("these clauses are not exhaustive").into()),
            RunOut::Unreachable(subject) => Ok(Decision::Unreachable {
                subject: subject.value,
                ty: subject.ty,
            }),
        }
    }

    fn matched_row(
        &self,
        mut first: Row,
        PatternMatrix { rows, subjects }: PatternMatrix<'_>,
        next: &mut u32,
    ) -> Result<Decision, StepError> {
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
        match &condition.test.kind {
            ExprKind::Is(subject, alternatives) => {
                let subject = LetSubject {
                    value: self.guard_value(&condition, subject)?,
                    ty: subject.ty,
                };
                let matrix = PatternMatrix { rows, subjects };
                self.let_test(first, subject, alternatives, matrix, next)
            }
            ExprKind::Connective(Connective::Or, left, right) if binds(&condition.test) => {
                let mut either = Vec::with_capacity(rows.len() + 1);
                for side in [left, right] {
                    let mut row = first.clone();
                    row.guard = guard_tests((**side).clone())
                        .into_iter()
                        .chain(first.guard.iter().cloned())
                        .collect();
                    either.push(row);
                }
                either.extend(self.rest(&rows[1..], subjects)?);
                self.plan(&either, subjects, next)
            }
            _ => {
                let rest = self.rest(&rows[1..], subjects)?;
                self.guard(&condition, first, rest, subjects, next)
            }
        }
    }

    fn guard(
        &self,
        condition: &GuardTest,
        first: Row,
        rest: Vec<Row>,
        subjects: &[Subject],
        next: &mut u32,
    ) -> Result<Decision, StepError> {
        let otherwise = self.plan(&rest, subjects, next)?;
        let locals = first.locals.clone();
        let mut matching_rows = vec![first];
        matching_rows.extend(rest);
        let matched = self.plan(&matching_rows, subjects, next)?;
        self.check_bool()?;
        let condition = self.guard_value(condition, &condition.test)?;
        Ok(Decision::Guard {
            condition,
            locals,
            otherwise: Box::new(otherwise),
            matched: Box::new(matched),
        })
    }

    /// `value`, the part of a guard's test evaluated first.
    fn guard_value(&self, guard: &GuardTest, value: &Expr) -> Result<BodyId, StepError> {
        if let Some(value) = guard.value.get() {
            return Ok(*value);
        }
        let value = self.value(value.clone())?;
        Ok(*guard.value.get_or_init(|| value))
    }

    fn check_bool(&self) -> Result<(), Defect> {
        let booleans =
            Type::named(self.prelude.bool_, Vec::new()).constructors(self.data, self.symbols)?;
        if booleans.len() != 2
            || booleans.iter().any(|(_, fields)| !fields.is_empty())
            || !booleans
                .iter()
                .any(|(name, _)| *name == self.prelude.bool_false)
            || !booleans
                .iter()
                .any(|(name, _)| *name == self.prelude.bool_true)
        {
            return Err(defect("`Bool` is not `[False, True]`"));
        }
        Ok(())
    }

    fn test_column(
        &self,
        PatternMatrix { rows, subjects }: PatternMatrix<'_>,
        column: usize,
        next: &mut u32,
    ) -> Result<Decision, StepError> {
        let subject = &subjects[column];
        if let Some(split) = rows.iter().find_map(|row| ending(&row.patterns[column])) {
            return self.split(rows, subjects, column, split.clone(), next);
        }
        if let Some(member_types) = subject.ty.members() {
            let fields = fresh_values(next, member_types.len());
            let specialized = self.specialized(
                &PatternMatrix { rows, subjects },
                column,
                Head::Product,
                fields.len(),
            )?;
            let nested_subjects = nested(subjects, column, &fields, member_types);
            return Ok(Decision::Record {
                subject: subject.value,
                owner: subject.ty,
                fields,
                decision: Box::new(self.plan(&specialized, &nested_subjects, next)?),
            });
        }
        if let Some(number) = self.numeral_column(rows, column, subject.ty) {
            return self.test_numeral(PatternMatrix { rows, subjects }, column, number, next);
        }
        self.match_constructors(PatternMatrix { rows, subjects }, column, next)
    }

    fn test_numeral(
        &self,
        PatternMatrix { rows, subjects }: PatternMatrix<'_>,
        column: usize,
        number: num_bigint::BigUint,
        next: &mut u32,
    ) -> Result<Decision, StepError> {
        let subject = &subjects[column];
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
        // A constructor branch contradicting an earlier numeral test is
        // unreachable.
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
        Ok(Decision::Numeral {
            subject: subject.value,
            number,
            equal: Box::new(below.plan(&equal, subjects, next)?),
            otherwise: Box::new(below.plan(&otherwise, subjects, next)?),
        })
    }

    fn match_constructors(
        &self,
        PatternMatrix { rows, subjects }: PatternMatrix<'_>,
        column: usize,
        next: &mut u32,
    ) -> Result<Decision, StepError> {
        let subject = &subjects[column];
        let constructors = subject.ty.constructors(self.data, self.symbols)?;
        let unnamed =
            self.unnamed_rows(&PatternMatrix { rows, subjects }, column, &constructors)?;
        let mut arms = Vec::with_capacity(constructors.len());
        for (constructor, field_types) in constructors {
            let fields = fresh_values(next, field_types.len());
            if let Some(unnamed) = &unnamed
                && !unnamed.named.contains(&constructor)
            {
                arms.push(DecisionArm {
                    constructor,
                    fields,
                    decision: Box::new(self.plan(&unnamed.rows, &unnamed.subjects, next)?),
                });
                continue;
            }
            let head = Head::Constructor(constructor);
            let specialized = self.specialized(
                &PatternMatrix { rows, subjects },
                column,
                head,
                fields.len(),
            )?;
            let arm_subjects = nested(subjects, column, &fields, field_types);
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

    /// The rows a constructor no clause names leaves, as a call to one join
    /// where copying them into every such arm would repeat many tests.
    fn unnamed_rows(
        &self,
        matrix: &PatternMatrix,
        column: usize,
        constructors: &[(Symbol, Vec<Type>)],
    ) -> Result<Option<UnnamedRows>, StepError> {
        let subject = &matrix.subjects[column];
        let mut named = HashSet::default();
        let mut rows = Vec::new();
        for row in matrix.rows {
            let bound = match self.normalize_pattern(row.patterns[column].clone(), subject.ty)? {
                Pattern::Constructor(constructor, _) => {
                    named.insert(constructor);
                    continue;
                }
                Pattern::Bind(local) => Some(local),
                _ => None,
            };
            let mut row = row.clone();
            row.locals.extend(bound.map(|local| (local, subject.value)));
            row.patterns.remove(column);
            rows.push(row);
        }
        let tests = rows
            .iter()
            .flat_map(|row| &row.patterns)
            .filter(|pattern| !irrefutable(pattern))
            .count();
        let tests = u32::try_from(tests).expect("fewer than 2^32 patterns");
        let arms = constructors.len() - named.len();
        if arms < 2 || arms.saturating_pow(tests) <= COPIED_ARMS {
            return Ok(None);
        }
        let mut subjects = matrix.subjects.to_vec();
        subjects.remove(column);
        let rows = self.rest(&rows, &subjects)?;
        Ok(Some(UnnamedRows {
            named,
            rows,
            subjects,
        }))
    }

    /// The rows whose pattern in `column` can match `head`, with that
    /// pattern replaced by one for each of the head's `arity` fields.
    fn specialized(
        &self,
        matrix: &PatternMatrix,
        column: usize,
        head: Head,
        arity: usize,
    ) -> Result<Vec<Row>, StepError> {
        let subject = &matrix.subjects[column];
        let mut specialized = Vec::with_capacity(matrix.rows.len());
        for row in matrix.rows {
            let pattern = self.normalize_pattern(row.patterns[column].clone(), subject.ty)?;
            let (fields, bound) = match (pattern, head) {
                (Pattern::Wild, _) => (vec![Pattern::Wild; arity], None),
                (Pattern::Bind(local), _) => (vec![Pattern::Wild; arity], Some(local)),
                (Pattern::Product(fields), Head::Product) => (fields, None),
                (Pattern::Constructor(found, fields), Head::Constructor(constructor))
                    if found == constructor =>
                {
                    (fields, None)
                }
                (Pattern::Constructor(..), Head::Constructor(_)) => continue,
                _ => unreachable!("a pattern normalizes to its type's shape"),
            };
            if fields.len() != arity {
                return Err(defect("a pattern has the wrong field count").into());
            }
            let mut row = row.clone();
            row.locals.extend(bound.map(|local| (local, subject.value)));
            row.patterns.splice(column..=column, fields);
            specialized.push(row);
        }
        Ok(specialized)
    }

    fn let_test(
        &self,
        first: Row,
        subject: LetSubject,
        alternatives: &[d::GuardedPattern],
        PatternMatrix { rows, subjects }: PatternMatrix<'_>,
        next: &mut u32,
    ) -> Result<Decision, StepError> {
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
            row.patterns.push(pattern.clone());
            row.guard = guard
                .iter()
                .map(|guard| GuardTest::new(guard.clone()))
                .chain(first.guard.iter().cloned())
                .collect();
            below.push(row);
        }
        for mut row in self.rest(&rows[1..], subjects)? {
            row.patterns.push(Pattern::Wild);
            below.push(row);
        }
        Ok(Decision::Let {
            value,
            subject: subject.value,
            locals: first.locals,
            decision: Box::new(self.plan(&below, &tested, next)?),
        })
    }

    fn split(
        &self,
        rows: &[Row],
        subjects: &[Subject],
        column: usize,
        split: Split,
        next: &mut u32,
    ) -> Result<Decision, StepError> {
        let subject = &subjects[column];
        let count = split.last.len();
        let mut fresh = || {
            let value = Value(*next);
            *next = next.checked_add(1).expect("fewer than 2^32 plan values");
            value
        };
        let (front, back) = (fresh(), fresh());
        // Share one fallback for every reason the first row's suffix may fail.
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

    /// Peeling small numerals informs range analysis. Direct tests keep large
    /// numerals from generating one branch per successor.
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

    fn normalize_pattern(&self, pattern: Pattern, expected: Type) -> Result<Pattern, Defect> {
        match pattern {
            Pattern::Number { magnitude, sign } => self.number_pattern(magnitude, sign, expected),
            Pattern::Range => Err(defect("a range pattern is outside a guard")),
            Pattern::String => Err(defect("a string pattern is outside a guard")),
            Pattern::Ending => Err(defect("a list suffix pattern is outside a clause")),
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
            // An omitted field matches any value.
            Pattern::Record(mut fields) => {
                let TypeKind::Record(expected) = expected.kind() else {
                    return Err(defect("a record pattern does not have a record type"));
                };
                if fields.iter().any(|(found, _)| {
                    !expected
                        .iter()
                        .any(|(expected_name, _)| expected_name == found)
                }) {
                    return Err(defect("a record pattern names a field its type lacks"));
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
    ) -> Result<Pattern, Defect> {
        let TypeKind::Named(name, arguments) = expected.kind() else {
            return Err(defect("a numeric pattern does not have a named type"));
        };
        if !arguments.is_empty() {
            return Err(defect("a numeric pattern's type has arguments"));
        }
        if *name == self.prelude.nat {
            if sign.is_negative() {
                return Err(defect("a negative pattern matches a `Nat`"));
            }
            return self.natural_pattern(&magnitude);
        }
        if *name == self.prelude.int {
            let constructors = &self.data[name].constructors;
            if constructors.len() != 2 {
                return Err(defect("`Int` does not have two constructors"));
            }
            // Defer the magnitude test to the constructor field so this step
            // need not count down.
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
        Err(defect("a numeric pattern is not a `Nat` or an `Int`"))
    }

    fn natural_pattern(&self, magnitude: &num_bigint::BigUint) -> Result<Pattern, Defect> {
        const MAX_PATTERN_MAGNITUDE: usize = 1_024;
        let count = magnitude
            .to_usize()
            .filter(|count| *count <= MAX_PATTERN_MAGNITUDE)
            .ok_or_else(|| defect("a numeric pattern is too large to lower structurally"))?;
        let constructors = &self.data[&self.prelude.nat].constructors;
        if constructors.len() != 2
            || !constructors[0].fields.is_empty()
            || constructors[1].fields.len() != 1
        {
            return Err(defect("`Nat` is not zero or a successor"));
        }
        let mut pattern = Pattern::Constructor(constructors[0].name, Vec::new());
        for _ in 0..count {
            pattern = Pattern::Constructor(constructors[1].name, vec![pattern]);
        }
        Ok(pattern)
    }
}

mod scrutinees;
use scrutinees::{
    binds, branches_leave, exported, free_in_body, free_in_rows, guard_tests, hoisted, live_in,
    tested,
};

impl GuardTest {
    fn new(test: Expr) -> Rc<Self> {
        Rc::new(Self {
            test,
            value: OnceCell::new(),
        })
    }
}

fn fresh_values(next: &mut u32, count: usize) -> Vec<Value> {
    let values = (0..count).map(|_| {
        let value = Value(*next);
        *next = next.checked_add(1).expect("fewer than 2^32 plan values");
        value
    });
    values.collect()
}

/// `subjects` with the one in `column` replaced by its fields.
fn nested(subjects: &[Subject], column: usize, fields: &[Value], types: Vec<Type>) -> Vec<Subject> {
    let mut nested = subjects.to_vec();
    let fields = fields.iter().copied().zip(types);
    nested.splice(
        column..=column,
        fields.map(|(value, ty)| Subject { value, ty }),
    );
    nested
}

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

#[cfg(test)]
mod tests;
