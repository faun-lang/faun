//! Share the work after early returns and failed guards in generated functions.

use super::lifted::{self, Step};
use super::lifting::hoisted;
use super::{
    Body, Clauses, Compiler, Decision, Definition, Expr, ExprKind, Function, FunctionKey, HashMap,
    LiveLocal, LocalId, ModuleSite, Pattern, Row, RunOut, StepError, Subject, Symbol, Type, Value,
    d, defect, free_in_rows, irrefutable, live_in,
};
use crate::Symbols;
use crate::specialize::{Instance, Signature};
use std::cell::{Cell, RefCell};

struct JoinContinuation {
    key: FunctionKey,
    live: Vec<LiveLocal>,
}

/// Use program-wide local numbers to prevent collisions with parameters passed
/// to joins.
#[derive(Default)]
pub(super) struct Joins {
    functions: RefCell<Vec<Function>>,
    next_join: Cell<u32>,
    hoisted: Cell<u32>,
    minted: Cell<u32>,
}

impl Joins {
    pub(super) fn hoist(&self, body: d::Body, symbols: &Symbols) -> lifted::Body {
        let mut fresh = self.hoisted.get();
        let body = hoisted(body, &mut fresh, symbols);
        self.hoisted.set(fresh);
        body
    }

    /// The joins defined since the last call.
    pub(super) fn take_defined(&self) -> Vec<Function> {
        self.functions.take()
    }

    pub(super) fn define(&self, key: FunctionKey, site: ModuleSite, decision: Decision) {
        self.functions.borrow_mut().push(Function {
            key,
            site,
            definition: Definition::Body(Box::new(decision)),
        });
    }

    fn minted_local(&self) -> LocalId {
        let index = self.minted.get();
        self.minted.set(index + 1);
        LocalId((1 << 31) + index)
    }

    pub(super) fn key(&self, name: Symbol, parameters: Vec<Type>, result: Type) -> FunctionKey {
        let index = self.next_join.get();
        self.next_join.set(index + 1);
        FunctionKey {
            name,
            signature: Signature { parameters, result },
            instance: Instance::Join(index),
        }
    }
}

/// A body that calls a join with these locals.
pub(super) fn call(key: FunctionKey, site: ModuleSite, arguments: &[LiveLocal]) -> Body {
    let arguments = arguments
        .iter()
        .map(|entry| Expr::local(site, entry.ty, entry.local))
        .collect();
    Body {
        bindings: Vec::new(),
        result: Expr {
            site,
            ty: key.signature.result,
            kind: ExprKind::DirectCall(key, arguments),
        },
    }
}

impl Clauses {
    fn inputs(&self, rest: &[Row], subjects: &[Subject]) -> Result<Vec<Subject>, StepError> {
        let mut inputs = subjects.to_vec();
        let mut bound: Vec<Value> = rest
            .iter()
            .flat_map(|row| row.locals.values().copied())
            .filter(|value| !inputs.iter().any(|entry| entry.value == *value))
            .collect();
        bound.sort_unstable_by_key(|value| value.0);
        bound.dedup();
        {
            let types = self.types.borrow();
            for value in bound {
                let ty = types
                    .get(&value)
                    .copied()
                    .ok_or_else(|| defect("a value a row binds has no type"))?;
                inputs.push(Subject { value, ty });
            }
        }
        Ok(inputs)
    }
}

impl Compiler<'_> {
    /// Share the lines after a branch through a join function. Early returns
    /// bypass the join.
    pub(super) fn joined(
        &self,
        mut body: lifted::Body,
        key: &FunctionKey,
    ) -> Result<lifted::Body, StepError> {
        let Some(at) = body
            .bindings
            .iter()
            .position(|binding| binding.value.branches_leave())
        else {
            return Ok(body);
        };
        let result_type = key.signature.result;
        let rest = lifted::Body {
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
            Some(self.continuation(rest, local, &construct.value, key)?)
        };
        let site = construct.value.site;
        let value = self.ending_function(construct.value, join.as_ref(), key)?;
        body.bindings.push(lifted::Binding {
            pattern: Pattern::Bind(local),
            value,
        });
        body.result = Expr::local(site, result_type, local);
        Ok(body)
    }

    fn continuation(
        &self,
        rest: lifted::Body,
        local: LocalId,
        value: &Step,
        key: &FunctionKey,
    ) -> Result<JoinContinuation, StepError> {
        let live = live_in(&rest, local);
        let mut parameters = vec![value.ty];
        parameters.extend(live.iter().map(|entry| entry.ty));
        let join = self.joins.key(self.name, parameters, key.signature.result);
        let rest = self.joined(rest, key)?;
        let locals = std::iter::once(local)
            .chain(live.iter().map(|entry| entry.local))
            .enumerate()
            .map(|(at, local)| (local, Value(u32::try_from(at).expect("a sane arity"))))
            .collect();
        let body = self.selected(rest, key.signature.result)?;
        self.joins
            .define(join.clone(), value.site, Decision::Body { body, locals });
        Ok(JoinContinuation { key: join, live })
    }

    /// Makes each branch of `step` end the function, by returning or by calling
    /// `join` with the value of the branch.
    fn ending_function(
        &self,
        step: Step,
        join: Option<&JoinContinuation>,
        key: &FunctionKey,
    ) -> Result<Step, StepError> {
        let site = step.site;
        let ty = key.signature.result;
        let step = step.try_map_branches(|lifted::Body { bindings, result }| {
            let result = match (result.kind, join) {
                (ExprKind::Return(value), _) => *value,
                (kind, None) => Expr { kind, ..result },
                (kind, Some(JoinContinuation { key: join, live })) => {
                    let live = live
                        .iter()
                        .map(|entry| Expr::local(site, entry.ty, entry.local));
                    let arguments = std::iter::once(Expr { kind, ..result }).chain(live);
                    Expr {
                        site,
                        ty,
                        kind: ExprKind::DirectCall(join.clone(), arguments.collect()),
                    }
                }
            };
            self.joined(lifted::Body { bindings, result }, key)
        })?;
        Ok(Step { ty, ..step })
    }

    /// Reuse one join for subsequent clauses instead of copying them after each
    /// failed guard or test.
    pub(super) fn rest(&self, rest: &[Row], subjects: &[Subject]) -> Result<Vec<Row>, StepError> {
        let Some(clauses) = self.clauses else {
            return Ok(rest.to_vec());
        };
        let plain = |row: &Row| row.guard.is_empty() && row.patterns.iter().all(irrefutable);
        if rest.is_empty() || matches!(rest, [only] if plain(only)) {
            return Ok(rest.to_vec());
        }
        let inputs = clauses.inputs(rest, subjects)?;
        let key = self.joins.key(
            self.name,
            inputs.iter().map(|entry| entry.ty).collect(),
            clauses.result,
        );
        let decision = self.fallthrough(clauses, rest, subjects, &inputs)?;
        let site = self.bodies.borrow()[rest[0].body].result.site;
        self.joins.define(key.clone(), site, decision);
        let (arguments, locals) = inputs
            .iter()
            .map(|entry| {
                let local = self.joins.minted_local();
                let argument = LiveLocal {
                    local,
                    ty: entry.ty,
                };
                (argument, (local, entry.value))
            })
            .unzip::<_, _, Vec<_>, _>();
        let call = call(key, site, &arguments);
        Ok(vec![Row {
            patterns: vec![Pattern::Wild; subjects.len()],
            guard: Vec::new(),
            body: self.bodies.borrow_mut().add(call, clauses.result),
            locals,
        }])
    }

    fn fallthrough(
        &self,
        clauses: &Clauses,
        rest: &[Row],
        subjects: &[Subject],
        inputs: &[Subject],
    ) -> Result<Decision, StepError> {
        let renumbered: HashMap<Value, Value> = inputs
            .iter()
            .enumerate()
            .map(|(at, entry)| (entry.value, Value(u32::try_from(at).expect("a sane arity"))))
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
        // Earlier rows already cover the missing case if a fallthrough plan
        // cannot see them.
        let run_out = join_subjects.first().map_or_else(
            || self.run_out.clone(),
            |subject| RunOut::Unreachable(subject.clone()),
        );
        let planning = Compiler {
            run_out,
            ..self.clone()
        };
        let parameters = inputs.iter().map(|entry| entry.ty).collect();
        planning.plan_function(parameters, clauses.result, &join_rows, &join_subjects)
    }

    /// Plan the rows of a function, whose parameters take the first values.
    pub(super) fn plan_function(
        &self,
        parameters: Vec<Type>,
        result: Type,
        rows: &[Row],
        subjects: &[Subject],
    ) -> Result<Decision, StepError> {
        let mut next = u32::try_from(parameters.len()).expect("a sane arity");
        let clauses = Clauses {
            result,
            types: RefCell::new((0..next).map(Value).zip(parameters).collect()),
        };
        let planning = Compiler {
            clauses: Some(&clauses),
            steps: None,
            ..self.clone()
        };
        planning.plan(rows, subjects, &mut next)
    }

    /// A match in a body as a call of a function, which takes what it matches
    /// and each local its rows read.
    pub(super) fn outlined(
        &self,
        subject: Expr,
        rows: &[Row],
        result: Type,
    ) -> Result<Expr, StepError> {
        let live = free_in_rows(rows, &self.bodies.borrow());
        let site = subject.site;
        let local = |entry: &LiveLocal| Expr::local(site, entry.ty, entry.local);
        let subjects = [Subject {
            value: Value(0),
            ty: subject.ty,
        }];
        let arguments: Vec<Expr> = std::iter::once(subject)
            .chain(live.iter().map(local))
            .collect();
        let parameters: Vec<Type> = arguments.iter().map(|argument| argument.ty).collect();
        let locals: HashMap<LocalId, Value> = live
            .iter()
            .map(|entry| entry.local)
            .zip((1..).map(Value))
            .collect();
        let rows: Vec<Row> = rows
            .iter()
            .map(|row| Row {
                locals: locals.clone(),
                ..row.clone()
            })
            .collect();
        let key = self.joins.key(self.name, parameters.clone(), result);
        let planning = Compiler {
            run_out: RunOut::NonExhaustive,
            ..self.clone()
        };
        let decision = planning.plan_function(parameters, result, &rows, &subjects)?;
        self.joins.define(key.clone(), site, decision);
        Ok(Expr {
            site,
            ty: result,
            kind: ExprKind::DirectCall(key, arguments),
        })
    }
}
