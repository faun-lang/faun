//! Transitive storage origins for the result paths reported by `pieces`.
//! Parameter-relative results require exclusive storage at the call. Uses
//! within the caller then establish where that destination can be reset.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::{
    Body, Constant, ConstantView, CtorId, Expr, ExprId, Facts, FnId, Program, Range, ResultField,
};
use super::{SequenceOperation, TypeId, TypeShape, type_shape};

mod placement;
#[cfg(test)]
mod tests;

pub use placement::{DestinationCall, Reset};
use placement::{Flow, OriginId, Reach};

/// A result path with fresh managed storage and its possible outside sources.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DestinationResult {
    /// Empty when the whole result is contained.
    pub fields: Box<[ResultField]>,
    pub storage: Containment,
}

/// Where the managed storage of a result path can live.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Containment {
    Fresh,
    /// Requires the caller to give the builder exclusive use of this parameter.
    InParameter(usize),
    /// The backing storage must outlive every use of this path.
    Borrows(usize),
    Unknown,
}

#[derive(Clone, Debug)]
pub(super) struct Destinations {
    pub(super) results: Vec<Vec<DestinationResult>>,
    pub(super) calls: Vec<DestinationCall>,
}

pub(super) fn analyze(
    program: &Program,
    facts: &Facts,
    calls: &[Vec<FnId>],
    rounds: &[Vec<FnId>],
) -> Destinations {
    let mut analysis = Analysis {
        program,
        facts,
        results: vec![None; program.functions().len()],
    };
    for round in rounds {
        analysis.solve(round, calls);
    }
    let results = analysis
        .results
        .iter()
        .map(|value| destination_results(value.as_ref()))
        .collect();
    let calls = rounds
        .iter()
        .flat_map(|round| round.iter().flat_map(|&id| analysis.placements(id, round)))
        .collect();
    Destinations { results, calls }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Sources {
    fresh: bool,
    unknown: bool,
    frozen: bool,
    borrowed: BTreeSet<usize>,
    parameters: BTreeSet<usize>,
    origins: BTreeMap<OriginId, Reach>,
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
        self.frozen |= other.frozen;
        self.borrowed.extend(other.borrowed);
        self.parameters.extend(other.parameters);
        placement::include(&mut self.origins, other.origins);
    }

    fn containment(&self) -> Containment {
        if self.unknown {
            return Containment::Unknown;
        }
        match self.parameters.len() {
            0 => Containment::Fresh,
            1 => {
                let at = self
                    .parameters
                    .iter()
                    .copied()
                    .next()
                    .expect("one parameter");
                if self.borrowed.contains(&at) {
                    Containment::Borrows(at)
                } else {
                    Containment::InParameter(at)
                }
            }
            _ => Containment::Unknown,
        }
    }

    fn borrow(mut self) -> Self {
        self.borrowed.extend(&self.parameters);
        self.project()
    }

    fn project(mut self) -> Self {
        for reach in self.origins.values_mut() {
            *reach = Reach::Member;
        }
        self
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
    origins: BTreeMap<OriginId, Reach>,
    fields: Vec<Value>,
}

impl Value {
    fn static_value() -> Self {
        Self::Storage(Sources::default())
    }

    fn case(ctor: CtorId, allocates: bool, fields: Vec<Self>) -> Self {
        Self::Cases(Rc::new(BTreeMap::from([(
            ctor,
            Case {
                allocates,
                origins: BTreeMap::new(),
                fields,
            },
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
                    placement::include(&mut sources.origins, case.origins.clone());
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
                    placement::include(&mut left.origins, case.origins.clone());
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

    fn change_reach(&mut self, target: Reach) {
        match self {
            Self::Storage(sources) => {
                for reach in sources.origins.values_mut() {
                    *reach = (*reach).max(target);
                }
            }
            Self::Cases(cases) => {
                for case in Rc::make_mut(cases).values_mut() {
                    for reach in case.origins.values_mut() {
                        *reach = (*reach).max(target);
                    }
                    for field in &mut case.fields {
                        field.change_reach(target);
                    }
                }
            }
            Self::Never => {}
        }
    }

    fn mark_construction(&mut self, origin: OriginId) {
        match self {
            Self::Storage(sources) if sources.fresh => {
                sources.origins.insert(origin, Reach::Root);
            }
            Self::Cases(cases) => {
                for case in Rc::make_mut(cases)
                    .values_mut()
                    .filter(|case| case.allocates)
                {
                    case.origins.insert(origin, Reach::Root);
                }
            }
            _ => {}
        }
    }

    fn mark(&mut self, origin: OriginId, transferred: &BTreeSet<OriginId>) {
        match self {
            Self::Cases(cases) => {
                for case in Rc::make_mut(cases).values_mut() {
                    if case.allocates || !case.origins.is_empty() {
                        case.origins.retain(|old, _| !transferred.contains(old));
                        case.origins.insert(origin, Reach::Root);
                    }
                    for field in &mut case.fields {
                        field.mark(origin, transferred);
                    }
                }
            }
            Self::Storage(sources) if sources.fresh || !sources.origins.is_empty() => {
                sources.origins.retain(|old, _| !transferred.contains(old));
                sources.origins.insert(origin, Reach::Root);
            }
            _ => {}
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
                                origins: case.origins.clone(),
                                fields: fields.collect(),
                            },
                        )
                    })
                    .collect(),
            )),
            Self::Never => Self::Never,
            Self::Storage(sources) => {
                let mut sources = sources.clone();
                let borrowed = std::mem::take(&mut sources.borrowed);
                for parameter in std::mem::take(&mut sources.parameters) {
                    let arg = args[parameter].sources();
                    sources.include(if borrowed.contains(&parameter) {
                        arg.borrow()
                    } else {
                        arg
                    });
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
    let storage = sources.containment();
    if sources.fresh || matches!(storage, Containment::Borrows(_)) {
        results.push(DestinationResult {
            fields: Box::from(path.as_slice()),
            storage,
        });
        if storage == Containment::Fresh {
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
        let mut locals = self.parameters(id);
        let mut scan = Scan {
            analysis: self,
            caller: id,
            cycle: &[],
            flow: None,
        };
        let mut value = scan.body(body, &mut locals)?;
        value.limit(FIELD_DEPTH);
        Some(value)
    }

    fn placements(&self, id: FnId, cycle: &[FnId]) -> Vec<DestinationCall> {
        let Some(body) = self.program.function(id).body() else {
            return Vec::new();
        };
        let mut locals = self.parameters(id);
        let mut scan = Scan {
            analysis: self,
            caller: id,
            cycle,
            flow: Some(Flow::default()),
        };
        let value = scan.body(body, &mut locals);
        let mut flow = scan.flow.expect("placement records uses");
        if let Some(value) = value {
            flow.returned(value.sources());
        }
        flow.finish()
    }

    fn parameters(&self, id: FnId) -> Vec<Value> {
        self.program
            .params(id)
            .iter()
            .enumerate()
            .map(|(at, &ty)| self.by_type(ty, || Value::Storage(Sources::parameter(at))))
            .collect()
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
            Drop | Take => Value::Storage(args[0].sources().borrow()),
            Append | Prepend | ReverseOnto | Replace => {
                let mut sources = args[0].sources();
                sources.fresh = true;
                sources.include(args[args.len() - 1].sources());
                Value::Storage(sources)
            }
        }
    }
}

struct Scan<'a> {
    analysis: &'a Analysis<'a>,
    caller: FnId,
    cycle: &'a [FnId],
    flow: Option<Flow>,
}

impl Scan<'_> {
    fn body(&mut self, body: Body, locals: &mut Vec<Value>) -> Option<Value> {
        let base = locals.len();
        for &binding in self.analysis.program.bindings(body.bindings) {
            let value = self.expression(binding, locals)?;
            if value == Value::Never {
                locals.truncate(base);
                return Some(Value::Never);
            }
            locals.push(value);
        }
        let result = self.expression(body.tail, locals);
        locals.truncate(base);
        result
    }

    fn expression(&mut self, expression: ExprId, locals: &mut Vec<Value>) -> Option<Value> {
        let value = match self.analysis.program.expr(expression) {
            Expr::Atom(atom) => {
                let value = &locals[atom.0.index()];
                self.observe(expression, &value.sources());
                value.clone()
            }
            Expr::Call(callee, args) => {
                let args = self.arguments(args, locals);
                return self.call(expression, callee, &args);
            }
            Expr::Con(ctor, args) => self.construct(expression, ctor, self.arguments(args, locals)),
            Expr::Static(id) => constant(self.analysis.program.constant(id), FIELD_DEPTH),
            Expr::Match(on, arms) => {
                return self.matched(expression, &locals[on.0.index()].clone(), arms, locals);
            }
        };
        Some(value)
    }

    fn arguments(&self, args: Range, locals: &[Value]) -> Vec<Value> {
        self.analysis
            .program
            .atoms(args)
            .iter()
            .map(|arg| locals[arg.0.index()].clone())
            .collect()
    }

    fn observe(&mut self, expression: ExprId, sources: &Sources) {
        if let Some(flow) = &mut self.flow {
            flow.observe(expression, sources);
        }
    }

    fn construct(&mut self, expression: ExprId, ctor: CtorId, mut fields: Vec<Value>) -> Value {
        if let Some(flow) = &mut self.flow {
            flow.observe(expression, &argument_sources(&fields));
            for field in &mut fields {
                field.change_reach(Reach::Stored);
            }
        }
        let mut value = self.analysis.construct(ctor, fields);
        if let Some(flow) = &mut self.flow {
            flow.construct(expression, &mut value);
        }
        value
    }

    fn call(&mut self, expression: ExprId, callee: FnId, args: &[Value]) -> Option<Value> {
        let normal = self.analysis.call(callee, args);
        let Some(flow) = &mut self.flow else {
            return normal;
        };
        flow.observe(expression, &argument_sources(args));
        if self.cycle.contains(&callee) {
            flow.recurse(expression, args);
            return Some(normal.unwrap_or_else(unknown));
        }
        if !self.analysis.facts.pure(callee) || normal.is_none() {
            flow.escape(args, Reset::MemberEscapes);
            let ty = self.analysis.program.function(callee).result;
            if type_shape(self.analysis.program, ty) == TypeShape::Uninhabited {
                flow.terminate(expression);
                return Some(Value::Never);
            }
            return Some(self.analysis.by_type(ty, unknown));
        }
        if normal == Some(Value::Never) {
            flow.escape(args, Reset::MemberEscapes);
            flow.terminate(expression);
            return normal;
        }
        Some(instantiate_call(
            self.analysis,
            args,
            normal?,
            flow,
            DestinationCall {
                caller: self.caller,
                callee,
                expression,
                fields: Box::new([]),
                reset: Reset::OutsideStorage,
            },
        ))
    }

    fn matched(
        &mut self,
        expression: ExprId,
        source: &Value,
        arms: Range,
        locals: &mut Vec<Value>,
    ) -> Option<Value> {
        self.observe(expression, &source.sources());
        let base = locals.len();
        let mut result = Value::Never;
        for arm in self.analysis.program.arms(arms) {
            if !self.bind_fields(arm.ctor, source, locals) {
                continue;
            }
            if let Some(flow) = &mut self.flow {
                flow.enter(expression, arm.ctor);
            }
            let answer = self.body(arm.body, locals);
            if let Some(flow) = &mut self.flow {
                flow.leave();
            }
            result.join(answer?);
            locals.truncate(base);
        }
        Some(result)
    }

    fn bind_fields(&self, ctor: CtorId, source: &Value, locals: &mut Vec<Value>) -> bool {
        match source {
            Value::Never => false,
            Value::Cases(cases) => {
                let Some(case) = cases.get(&ctor) else {
                    return false;
                };
                locals.extend(case.fields.iter().cloned());
                true
            }
            Value::Storage(sources) => {
                self.project_fields(ctor, sources, locals);
                true
            }
        }
    }
    fn project_fields(&self, ctor: CtorId, sources: &Sources, locals: &mut Vec<Value>) {
        let program = self.analysis.program;
        let owner = program.ctor(ctor).owner;
        let projected = match type_shape(program, owner) {
            TypeShape::Product { .. } | TypeShape::Wrapper { .. } => sources.clone().project(),
            _ => sources.clone().borrow(),
        };
        for &ty in program.fields(ctor) {
            locals.push(
                self.analysis
                    .by_type(ty, || Value::Storage(projected.clone())),
            );
        }
    }
}

fn constant(value: Constant<'_>, depth: usize) -> Value {
    match value.view() {
        ConstantView::Constructor(view) if depth > 0 => {
            let fields = view
                .fields()
                .into_iter()
                .map(|field| constant(field, depth - 1));
            Value::case(view.constructor(), false, fields.collect())
        }
        ConstantView::Constructor(_) => frozen(true),
        ConstantView::Spine(view) => frozen(view.length().bits() > 0),
        ConstantView::Natural(_) => Value::static_value(),
    }
}

fn frozen(frozen: bool) -> Value {
    Value::Storage(Sources {
        frozen,
        ..Sources::default()
    })
}

fn unknown() -> Value {
    Value::Storage(Sources {
        unknown: true,
        ..Sources::default()
    })
}

fn argument_sources(args: &[Value]) -> Sources {
    let mut sources = Sources::default();
    for arg in args {
        sources.include(arg.sources());
    }
    sources
}

fn instantiate_call(
    analysis: &Analysis<'_>,
    args: &[Value],
    mut normal: Value,
    flow: &mut Flow,
    call: DestinationCall,
) -> Value {
    let template = analysis.results[call.callee.index()].as_ref();
    if let Some(value) = template
        && analysis.facts.sequence_operation(call.callee).is_none()
    {
        return placement::instantiate(value, args, call, flow);
    }
    flow.construct(call.expression, &mut normal);
    normal
}
