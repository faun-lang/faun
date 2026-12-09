use std::collections::{BTreeMap, BTreeSet};

use std::rc::Rc;

use super::{Case, Containment, Sources, Value};
use crate::{CtorId, ExprId, FnId, ResultField};

crate::index::index!(pub(super) OriginId; at pub(super));

/// The lifetime of a builder's result path at one call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DestinationCall {
    pub caller: FnId,
    pub callee: FnId,
    pub expression: ExprId,
    pub fields: Box<[ResultField]>,
    pub reset: Reset,
}

/// Where the caller can reset or why it cannot own this destination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reset {
    After(ExprId),
    OnExit(ExprId),
    Returned,
    Stored,
    MemberEscapes,
    AcrossRecursion,
    AccumulatorNotFresh,
    AccumulatorShared,
    OutsideStorage,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Reach {
    #[default]
    Root,
    Stored,
    Member,
}

#[derive(Clone, Debug)]
struct Point {
    expression: ExprId,
    step: usize,
    scope: Vec<(ExprId, CtorId)>,
}

impl Point {
    fn can_follow(&self, prior: &Self) -> bool {
        self.scope
            .iter()
            .zip(&prior.scope)
            .all(|(later, earlier)| later.0 != earlier.0 || later.1 == earlier.1)
    }

    fn after(&mut self, next: &Self) {
        let depth = self
            .scope
            .iter()
            .zip(&next.scope)
            .take_while(|(a, b)| a == b)
            .count();
        self.expression = next
            .scope
            .get(depth)
            .map_or(next.expression, |(expression, _)| *expression);
        self.step = next.step;
        self.scope.truncate(depth);
    }
}

struct Origin {
    birth: usize,
    last: Point,
    escape: Option<Reset>,
    forwarded: Vec<OriginId>,
}

struct Candidate {
    call: DestinationCall,
    origin: Option<OriginId>,
    transferred: BTreeSet<OriginId>,
    step: usize,
}

#[derive(Default)]
pub(super) struct Flow {
    origins: Vec<Origin>,
    calls: Vec<Candidate>,
    scope: Vec<(ExprId, CtorId)>,
    terminating: BTreeSet<ExprId>,
    back_edges: Vec<Point>,
    step: usize,
}

impl Flow {
    pub(super) fn finish(mut self) -> Vec<DestinationCall> {
        for candidate in &self.calls {
            if let Some(origin) = candidate.origin
                && candidate.transferred.iter().any(|old| {
                    let previous = &self.origins[old.index()];
                    previous.last.step > candidate.step || previous.escape.is_some()
                })
            {
                self.origins[origin.index()].escape = Some(Reset::AccumulatorShared);
            }
        }
        let outcomes = self.outcomes();
        self.calls
            .into_iter()
            .map(|candidate| {
                let mut call = candidate.call;
                if let Some(origin) = candidate.origin {
                    call.reset = match &outcomes[origin.index()] {
                        Ok(point) if self.terminating.contains(&point.expression) => {
                            Reset::OnExit(point.expression)
                        }
                        Ok(point) => Reset::After(point.expression),
                        Err(reason) => *reason,
                    };
                }
                call
            })
            .collect()
    }

    fn outcomes(&self) -> Vec<Result<Point, Reset>> {
        let mut outcomes: Vec<Result<Point, Reset>> =
            vec![Err(Reset::OutsideStorage); self.origins.len()];
        for (index, origin) in self.origins.iter().enumerate().rev() {
            outcomes[index] = origin.escape.map_or_else(
                || {
                    let mut last = origin.last.clone();
                    for next in &origin.forwarded {
                        let Ok(point) = &outcomes[next.index()] else {
                            return Err(Reset::MemberEscapes);
                        };
                        if point.step > last.step {
                            last.after(point);
                        }
                    }
                    Ok(last)
                },
                Err,
            );
        }
        outcomes
    }

    pub(super) fn terminate(&mut self, expression: ExprId) {
        self.terminating.insert(expression);
        self.terminating
            .extend(self.scope.iter().map(|&(expression, _)| expression));
    }

    pub(super) fn recurse(&mut self, expression: ExprId, args: &[Value]) {
        self.escape(args, Reset::AcrossRecursion);
        self.terminate(expression);
        self.back_edges.push(self.point(expression));
    }

    pub(super) fn observe(&mut self, expression: ExprId, sources: &Sources) {
        self.step += 1;
        if sources.origins.is_empty() {
            return;
        }
        let point = self.point(expression);
        for &origin in sources.origins.keys() {
            let tracked = &mut self.origins[origin.index()];
            if self
                .back_edges
                .iter()
                .rev()
                .take_while(|edge| edge.step > tracked.birth)
                .any(|edge| point.can_follow(edge))
            {
                tracked.escape.get_or_insert(Reset::AcrossRecursion);
            }
            tracked.last.after(&point);
        }
    }

    pub(super) fn enter(&mut self, expression: ExprId, ctor: CtorId) {
        self.scope.push((expression, ctor));
    }

    pub(super) fn leave(&mut self) {
        self.scope.pop();
    }

    pub(super) fn returned(&mut self, sources: Sources) {
        for (id, reach) in sources.origins {
            let status = match reach {
                Reach::Root => Reset::Returned,
                Reach::Stored => Reset::Stored,
                Reach::Member => Reset::MemberEscapes,
            };
            self.origins[id.index()].escape.get_or_insert(status);
        }
    }

    pub(super) fn escape(&mut self, args: &[Value], reason: Reset) {
        for arg in args {
            for id in arg.sources().origins.keys() {
                self.origins[id.index()].escape.get_or_insert(reason);
            }
        }
    }

    pub(super) fn construct(&mut self, expression: ExprId, value: &mut Value) {
        value.mark_construction(self.allocate(expression));
    }

    pub(super) fn call(
        &mut self,
        mut call: DestinationCall,
        args: &[Value],
        value: &mut Value,
        storage: Containment,
    ) {
        let mut origin = None;
        let mut transferred = BTreeSet::new();
        match starting_origins(args, storage) {
            Ok(start) => {
                let id = self.allocate(call.expression);
                value.mark(id, &start);
                for old in &start {
                    self.origins[old.index()].forwarded.push(id);
                }
                origin = Some(id);
                transferred = start;
            }
            Err(reason) => call.reset = reason,
        }
        self.calls.push(Candidate {
            call,
            origin,
            transferred,
            step: self.step,
        });
    }

    fn allocate(&mut self, expression: ExprId) -> OriginId {
        let id = OriginId::at(self.origins.len());
        self.origins.push(Origin {
            birth: self.step,
            last: self.point(expression),
            escape: None,
            forwarded: Vec::new(),
        });
        id
    }

    fn point(&self, expression: ExprId) -> Point {
        Point {
            expression,
            step: self.step,
            scope: self.scope.clone(),
        }
    }
}

pub(super) fn include(origins: &mut BTreeMap<OriginId, Reach>, other: BTreeMap<OriginId, Reach>) {
    for (id, reach) in other {
        let previous = origins.entry(id).or_default();
        *previous = (*previous).max(reach);
    }
}

fn starting_origins(args: &[Value], storage: Containment) -> Result<BTreeSet<OriginId>, Reset> {
    match storage {
        Containment::Fresh => Ok(BTreeSet::new()),
        Containment::InParameter(at) => {
            let input = args[at].sources();
            if input.containment() != Containment::Fresh
                || input.frozen
                || input.origins.values().any(|reach| *reach == Reach::Member)
            {
                return Err(Reset::AccumulatorNotFresh);
            }
            Ok(input.origins.into_keys().collect())
        }
        Containment::Borrows(_) | Containment::Unknown => Err(Reset::OutsideStorage),
    }
}

pub(super) fn instantiate(
    template: &Value,
    args: &[Value],
    call: DestinationCall,
    flow: &mut Flow,
) -> Value {
    Instantiation {
        args,
        call,
        flow,
        path: Vec::new(),
    }
    .value(template)
}

struct Instantiation<'a> {
    args: &'a [Value],
    call: DestinationCall,
    flow: &'a mut Flow,
    path: Vec<ResultField>,
}

impl Instantiation<'_> {
    fn value(&mut self, template: &Value) -> Value {
        let sources = template.sources();
        let storage = sources.containment();
        if sources.fresh && matches!(storage, Containment::Fresh | Containment::InParameter(_)) {
            return self.candidate(template, storage);
        }
        if let Value::Cases(cases) = template {
            let before = self.flow.calls.len();
            let mut value = self.cases(cases);
            if sources.fresh && before == self.flow.calls.len() {
                self.flow.call(self.site(), self.args, &mut value, storage);
            }
            return value;
        }
        if sources.fresh {
            return self.candidate(template, storage);
        }
        template.substitute(self.args)
    }

    fn candidate(&mut self, template: &Value, storage: Containment) -> Value {
        let mut value = template.substitute(self.args);
        self.flow.call(self.site(), self.args, &mut value, storage);
        value
    }

    fn site(&self) -> DestinationCall {
        DestinationCall {
            fields: self.path.as_slice().into(),
            ..self.call.clone()
        }
    }

    fn cases(&mut self, cases: &BTreeMap<CtorId, Case>) -> Value {
        let cases = cases.iter().map(|(&ctor, case)| {
            let fields = case
                .fields
                .iter()
                .enumerate()
                .map(|(index, field)| {
                    self.path.push(ResultField {
                        constructor: ctor,
                        index,
                    });
                    let value = self.value(field);
                    self.path.pop();
                    value
                })
                .collect();
            (
                ctor,
                Case {
                    fields,
                    ..case.clone()
                },
            )
        });
        Value::Cases(Rc::new(cases.collect()))
    }
}
