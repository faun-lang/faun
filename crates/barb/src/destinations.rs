//! Transitive storage origins for the result paths reported by `pieces`.
//! Only a closed path is a candidate for placement. The caller still has to
//! prove that it can reset the destination and validate the lowered storage.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::{Body, ConstantView, CtorId, Expr, Facts, FnId, Program, Range, ResultField};
use super::{SequenceOperation, TypeId, TypeShape, type_shape};

#[cfg(test)]
mod tests;

/// A result path with fresh managed storage and its possible outside sources.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DestinationResult {
    /// Empty when the whole result is contained.
    pub fields: Box<[ResultField]>,
    /// The parameters whose storage might still be reachable from this path.
    pub parameters: Box<[usize]>,
}

pub(super) fn analyze(
    program: &Program,
    facts: &Facts,
    calls: &[Vec<FnId>],
    rounds: &[Vec<FnId>],
) -> Vec<Vec<DestinationResult>> {
    let mut analysis = Analysis {
        program,
        facts,
        results: vec![None; program.functions().len()],
    };
    for round in rounds {
        analysis.solve(round, calls);
    }
    analysis
        .results
        .iter()
        .map(|value| destination_results(value.as_ref()))
        .collect()
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Sources {
    fresh: bool,
    unknown: bool,
    parameters: BTreeSet<usize>,
}

impl Sources {
    fn parameter(at: usize) -> Self {
        Self {
            parameters: BTreeSet::from([at]),
            ..Self::default()
        }
    }

    fn include(&mut self, other: Self) {
        self.fresh |= other.fresh;
        self.unknown |= other.unknown;
        self.parameters.extend(other.parameters);
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
enum Value {
    #[default]
    Never,
    Storage(Sources),
    Cases(Rc<BTreeMap<CtorId, Case>>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Case {
    allocates: bool,
    fields: Vec<Value>,
}

impl Value {
    fn static_value() -> Self {
        Self::Storage(Sources::default())
    }

    fn case(ctor: CtorId, allocates: bool, fields: Vec<Self>) -> Self {
        Self::Cases(Rc::new(BTreeMap::from([(
            ctor,
            Case { allocates, fields },
        )])))
    }

    fn sources(&self) -> Sources {
        match self {
            Self::Never => Sources::default(),
            Self::Storage(sources) => sources.clone(),
            Self::Cases(cases) => {
                let mut sources = Sources::default();
                for case in cases.values() {
                    sources.fresh |= case.allocates;
                    for field in &case.fields {
                        sources.include(field.sources());
                    }
                }
                sources
            }
        }
    }

    fn join(&mut self, other: Self) {
        match (&mut *self, other) {
            (_, Self::Never) => {}
            (left @ Self::Never, right) => *left = right,
            (Self::Cases(left), Self::Cases(right)) => {
                let cases = Rc::make_mut(left);
                for (&ctor, case) in right.iter() {
                    let left = cases.entry(ctor).or_insert_with(|| case.clone());
                    left.allocates |= case.allocates;
                    for (field, other) in left.fields.iter_mut().zip(&case.fields) {
                        field.join(other.clone());
                    }
                }
            }
            (left, right) => {
                let mut sources = left.sources();
                sources.include(right.sources());
                *left = Self::Storage(sources);
            }
        }
    }

    fn limit(&mut self, depth: usize) {
        if let Self::Cases(cases) = self {
            if depth == 0 {
                *self = Self::Storage(self.sources());
                return;
            }
            for field in Rc::make_mut(cases)
                .values_mut()
                .flat_map(|case| &mut case.fields)
            {
                field.limit(depth - 1);
            }
        }
    }

    fn substitute(&self, args: &[Self]) -> Self {
        match self {
            Self::Cases(cases) => Self::Cases(Rc::new(
                cases
                    .iter()
                    .map(|(&ctor, case)| {
                        let fields = case.fields.iter().map(|v| v.substitute(args));
                        (
                            ctor,
                            Case {
                                allocates: case.allocates,
                                fields: fields.collect(),
                            },
                        )
                    })
                    .collect(),
            )),
            Self::Never => Self::Never,
            Self::Storage(sources) => {
                let mut sources = sources.clone();
                for parameter in std::mem::take(&mut sources.parameters) {
                    sources.include(args[parameter].sources());
                }
                Self::Storage(sources)
            }
        }
    }
}

fn destination_results(value: Option<&Value>) -> Vec<DestinationResult> {
    let mut results = Vec::new();
    if let Some(value) = value {
        collect(value, &mut Vec::new(), &mut results);
    }
    results
}

fn collect(value: &Value, path: &mut Vec<ResultField>, results: &mut Vec<DestinationResult>) {
    let sources = value.sources();
    if sources.fresh && !sources.unknown {
        let closed = sources.parameters.is_empty();
        results.push(DestinationResult {
            fields: Box::from(path.as_slice()),
            parameters: sources.parameters.into_iter().collect(),
        });
        if closed {
            return;
        }
    }
    if let Value::Cases(cases) = value {
        for (&constructor, case) in cases.iter() {
            for (index, field) in case.fields.iter().enumerate() {
                path.push(ResultField { constructor, index });
                collect(field, path, results);
                path.pop();
            }
        }
    }
}

// The flat storage origins survive the limit, including every possible dependency.
const FIELD_DEPTH: usize = 4;
const RECURSION_ROUNDS: usize = 8;

struct Analysis<'a> {
    program: &'a Program,
    facts: &'a Facts,
    results: Vec<Option<Value>>,
}

impl Analysis<'_> {
    fn solve(&mut self, round: &[FnId], calls: &[Vec<FnId>]) {
        if let [id] = *round
            && !calls[id.index()].contains(&id)
        {
            self.results[id.index()] = self.function(id);
            return;
        }
        for id in round {
            self.results[id.index()] = Some(Value::Never);
        }
        for _ in 0..RECURSION_ROUNDS {
            let mut changed = false;
            for &id in round {
                let value = self.function(id);
                changed |= value != self.results[id.index()];
                self.results[id.index()] = value;
            }
            if !changed {
                return;
            }
        }
        for id in round {
            self.results[id.index()] = None;
        }
    }

    fn function(&self, id: FnId) -> Option<Value> {
        let body = self.program.function(id).body()?;
        if !self.facts.pure(id) {
            return None;
        }
        let mut locals = self
            .program
            .params(id)
            .iter()
            .enumerate()
            .map(|(at, &ty)| self.by_type(ty, || Value::Storage(Sources::parameter(at))))
            .collect();
        let mut value = self.body(body, &mut locals)?;
        value.limit(FIELD_DEPTH);
        Some(value)
    }

    fn by_type(&self, ty: TypeId, storage: impl FnOnce() -> Value) -> Value {
        if self.is_scalar(ty) {
            Value::static_value()
        } else {
            storage()
        }
    }

    fn is_scalar(&self, mut ty: TypeId) -> bool {
        for _ in 0..FIELD_DEPTH {
            match type_shape(self.program, ty) {
                TypeShape::Natural { .. } | TypeShape::Unit { .. } | TypeShape::Enumeration => {
                    return true;
                }
                TypeShape::Wrapper { field, .. } => ty = field,
                _ => return false,
            }
        }
        false
    }

    fn body(&self, body: Body, locals: &mut Vec<Value>) -> Option<Value> {
        let base = locals.len();
        for &binding in self.program.bindings(body.bindings) {
            let value = self.expression(self.program.expr(binding), locals)?;
            if value == Value::Never {
                locals.truncate(base);
                return Some(Value::Never);
            }
            locals.push(value);
        }
        let result = self.expression(self.program.expr(body.tail), locals);
        locals.truncate(base);
        result
    }

    fn expression(&self, expr: Expr, locals: &mut Vec<Value>) -> Option<Value> {
        let value = match expr {
            Expr::Atom(atom) => locals[atom.0.index()].clone(),
            Expr::Call(callee, args) => return self.call(callee, &self.arguments(args, locals)),
            Expr::Con(ctor, args) => self.construct(ctor, self.arguments(args, locals)),
            Expr::Static(id) => match self.program.constant(id).view() {
                ConstantView::Constructor(view) => {
                    let ctor = view.constructor();
                    let fields = vec![Value::static_value(); self.program.fields(ctor).len()];
                    Value::case(ctor, false, fields)
                }
                _ => Value::static_value(),
            },
            Expr::Match(on, arms) => return self.matched(on.0.index(), arms, locals),
        };
        Some(value)
    }

    fn arguments(&self, args: Range, locals: &[Value]) -> Vec<Value> {
        self.program
            .atoms(args)
            .iter()
            .map(|arg| locals[arg.0.index()].clone())
            .collect()
    }

    fn construct(&self, ctor: CtorId, fields: Vec<Value>) -> Value {
        let owner = self.program.ctor(ctor).owner;
        let shape = type_shape(self.program, owner);
        let allocates = match shape {
            TypeShape::Sequence { .. } => !fields.is_empty(),
            TypeShape::Spine { .. } | TypeShape::Sum => self
                .program
                .fields(ctor)
                .iter()
                .any(|&ty| !self.is_scalar(ty)),
            _ => false,
        };
        let mut value = Value::case(ctor, allocates, fields);
        if matches!(shape, TypeShape::Sequence { .. }) {
            return Value::Storage(value.sources());
        }
        value.limit(FIELD_DEPTH);
        self.by_type(owner, || value)
    }

    fn call(&self, callee: FnId, args: &[Value]) -> Option<Value> {
        let function = self.program.function(callee);
        if let Some(operation) = self.facts.sequence_operation(callee) {
            return Some(Self::sequence(operation, args));
        }
        if function.provider().is_some() {
            return args
                .iter()
                .all(|arg| arg.sources() == Sources::default())
                .then(|| {
                    self.by_type(function.result, || {
                        Value::Storage(Sources {
                            unknown: true,
                            ..Sources::default()
                        })
                    })
                });
        }
        Some(self.results[callee.index()].as_ref()?.substitute(args))
    }

    fn sequence(operation: SequenceOperation, args: &[Value]) -> Value {
        use SequenceOperation::{Append, Drop, Length, Prepend, Replace, ReverseOnto, Take};
        match operation {
            Length => Value::static_value(),
            Drop | Take => Value::Storage(args[0].sources()),
            Append | Prepend | ReverseOnto | Replace => {
                let mut sources = args[0].sources();
                sources.fresh = true;
                sources.include(args[args.len() - 1].sources());
                Value::Storage(sources)
            }
        }
    }

    fn matched(&self, at: usize, arms: Range, locals: &mut Vec<Value>) -> Option<Value> {
        let source = locals[at].clone();
        let base = locals.len();
        let mut result = Value::Never;
        for arm in self.program.arms(arms) {
            if let Value::Cases(cases) = &source {
                let Some(case) = cases.get(&arm.ctor) else {
                    continue;
                };
                locals.extend(case.fields.iter().cloned());
            } else {
                if source == Value::Never {
                    break;
                }
                let fields = self
                    .program
                    .fields(arm.ctor)
                    .iter()
                    .map(|&ty| self.by_type(ty, || Value::Storage(source.sources())));
                locals.extend(fields);
            }
            result.join(self.body(arm.body, locals)?);
            locals.truncate(base);
        }
        Some(result)
    }
}
