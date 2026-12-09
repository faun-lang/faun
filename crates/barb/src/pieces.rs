//! Buffer identity on normally returning paths. Recursive calls substitute
//! the current summaries and each call cycle is solved from no returns.
//! A path through a back edge only contributes evidence when it can return.

use std::collections::BTreeMap;
use std::rc::Rc;

use super::{
    Atom, Body, Constant, ConstantView, CtorId, Expr, FnId, Program, Range, SequenceOperation,
};
use super::{Facts, TypeId, TypeShape, type_shape};

#[cfg(test)]
mod tests;

/// A constructor field on the path from a result to a list it stores.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResultField {
    pub constructor: CtorId,
    /// Zero-based position within the constructor.
    pub index: usize,
}

/// A list result, or field of a result, that is a slice of an argument.
/// A slice has at most as many elements as the argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReturnedPiece {
    /// Empty when the result is itself the list.
    pub fields: Box<[ResultField]>,
    /// Zero-based parameter position in Barb, before flattening its arguments.
    pub parameter: usize,
    /// The returned list has the same length as the parameter.
    pub whole: bool,
}

#[derive(Clone, Debug)]
pub(super) struct ResultStorage {
    pub(super) pieces: Vec<Vec<ReturnedPiece>>,
    pub(super) destinations: super::destinations::Destinations,
}

pub(super) fn analyze(
    program: &Program,
    sequence_operation: &dyn Fn(FnId) -> Option<SequenceOperation>,
) -> Vec<Vec<ReturnedPiece>> {
    let calls = super::calls::graph(program);
    pieces(program, sequence_operation, &super::calls::rounds(&calls))
}

pub(super) fn result_storage(program: &Program, facts: &Facts) -> ResultStorage {
    let calls = super::calls::graph(program);
    let rounds = super::calls::rounds(&calls);
    ResultStorage {
        pieces: pieces(program, &|id| facts.sequence_operation(id), &rounds),
        destinations: super::destinations::analyze(program, facts, &calls, &rounds),
    }
}

fn pieces(
    program: &Program,
    sequence_operation: &dyn Fn(FnId) -> Option<SequenceOperation>,
    rounds: &[Vec<FnId>],
) -> Vec<Vec<ReturnedPiece>> {
    let mut analysis = Analysis {
        program,
        sequence_operation,
        results: vec![Origin::Never; program.functions().len()],
    };
    for round in rounds {
        analysis.solve(round);
    }
    analysis.results.iter().map(Origin::pieces).collect()
}

#[derive(Clone, Default, PartialEq, Eq)]
enum Origin {
    #[default]
    Never,
    Unknown,
    Parameter {
        at: usize,
        whole: bool,
    },
    // A missing constructor cannot have been returned.
    Constructed(Rc<BTreeMap<CtorId, Vec<Self>>>),
}

impl Origin {
    fn constructed(ctor: CtorId, fields: Vec<Self>) -> Self {
        Self::Constructed(Rc::new(BTreeMap::from([(ctor, fields)])))
    }

    fn join(&mut self, other: Self) {
        match (&mut *self, other) {
            (_, Self::Never) => {}
            (result @ Self::Never, other) => *result = other,
            (
                Self::Parameter { at, whole },
                Self::Parameter {
                    at: other,
                    whole: full,
                },
            ) if *at == other => {
                *whole &= full;
            }
            (Self::Constructed(left), Self::Constructed(right)) => {
                let cases = Rc::make_mut(left);
                for (&ctor, fields) in right.iter() {
                    merge_fields(cases, ctor, fields);
                }
            }
            (result, _) => *result = Self::Unknown,
        }
    }

    fn buffer(&self) -> Self {
        match self {
            Self::Parameter { .. } => self.clone(),
            Self::Constructed(cases) if cases.len() == 1 => {
                match cases.first_key_value().map(|(_, fields)| fields.as_slice()) {
                    Some([field]) => field.buffer(),
                    _ => Self::Unknown,
                }
            }
            _ => Self::Unknown,
        }
    }

    fn shortened(self) -> Self {
        match self {
            Self::Parameter { at, .. } => Self::Parameter { at, whole: false },
            other => other,
        }
    }

    fn substitute(&self, args: &[Atom], locals: &[Self]) -> Self {
        match self {
            Self::Parameter { at, whole } => {
                let source = locals[args[*at].0.index()].buffer();
                if *whole { source } else { source.shortened() }
            }
            Self::Constructed(cases) => Self::Constructed(Rc::new(
                cases
                    .iter()
                    .map(|(&ctor, fields)| {
                        let fields = fields.iter().map(|f| f.substitute(args, locals)).collect();
                        (ctor, fields)
                    })
                    .collect(),
            )),
            _ => self.clone(),
        }
    }

    // Recursive fields can be unbounded. Retain fields of the first node of
    // each type on a result path, with recursive subtrees left unknown.
    fn limit(&mut self, program: &Program, path: &mut Vec<TypeId>) {
        let Self::Constructed(cases) = self else {
            return;
        };
        let (&first, _) = cases
            .first_key_value()
            .expect("a constructed value has a case");
        let ty = program.ctor(first).owner;
        if path.contains(&ty) {
            *self = Self::Unknown;
            return;
        }
        path.push(ty);
        for fields in Rc::make_mut(cases).values_mut() {
            for field in fields {
                field.limit(program, path);
            }
        }
        path.pop();
    }

    fn pieces(&self) -> Vec<ReturnedPiece> {
        let mut pieces = Vec::new();
        self.collect(&mut Vec::new(), &mut pieces);
        pieces
    }

    fn collect(&self, path: &mut Vec<ResultField>, pieces: &mut Vec<ReturnedPiece>) {
        match self {
            Self::Parameter { at, whole } => pieces.push(ReturnedPiece {
                fields: Box::from(path.as_slice()),
                parameter: *at,
                whole: *whole,
            }),
            Self::Constructed(cases) => {
                for (&constructor, fields) in cases.iter() {
                    for (index, field) in fields.iter().enumerate() {
                        path.push(ResultField { constructor, index });
                        field.collect(path, pieces);
                        path.pop();
                    }
                }
            }
            Self::Unknown | Self::Never => {}
        }
    }
}

fn merge_fields(cases: &mut BTreeMap<CtorId, Vec<Origin>>, ctor: CtorId, fields: &[Origin]) {
    match cases.entry(ctor) {
        std::collections::btree_map::Entry::Occupied(mut case) => {
            for (field, other) in case.get_mut().iter_mut().zip(fields) {
                field.join(other.clone());
            }
        }
        std::collections::btree_map::Entry::Vacant(case) => {
            case.insert(fields.to_vec());
        }
    }
}

struct Analysis<'a> {
    program: &'a Program,
    sequence_operation: &'a dyn Fn(FnId) -> Option<SequenceOperation>,
    results: Vec<Origin>,
}

impl Analysis<'_> {
    fn solve(&mut self, round: &[FnId]) {
        loop {
            let mut changed = false;
            for &id in round {
                let result = self.function(id);
                if result != self.results[id.index()] {
                    self.results[id.index()] = result;
                    changed = true;
                }
            }
            if !changed {
                return;
            }
        }
    }

    fn function(&self, id: FnId) -> Origin {
        use super::SequenceOperation::{Drop, Take};

        if matches!((self.sequence_operation)(id), Some(Drop | Take)) {
            return Origin::Parameter {
                at: 0,
                whole: false,
            };
        }
        let Some(body) = self.program.function(id).body() else {
            return Origin::Unknown;
        };
        let mut locals = self
            .program
            .params(id)
            .iter()
            .enumerate()
            .map(|(at, &ty)| self.parameter(ty, at, &mut Vec::new()))
            .collect();
        self.body(body, &mut locals)
    }

    fn parameter(&self, ty: TypeId, at: usize, path: &mut Vec<TypeId>) -> Origin {
        if path.contains(&ty) {
            return Origin::Unknown;
        }
        match type_shape(self.program, ty) {
            TypeShape::Sequence { .. } => Origin::Parameter { at, whole: true },
            TypeShape::Wrapper { constructor, field } => {
                path.push(ty);
                let source = self.parameter(field, at, path);
                path.pop();
                Origin::constructed(constructor, vec![source])
            }
            _ => Origin::Unknown,
        }
    }

    fn body(&self, body: Body, locals: &mut Vec<Origin>) -> Origin {
        let base = locals.len();
        for &binding in self.program.bindings(body.bindings) {
            let value = self.expression(binding, locals);
            if value == Origin::Never {
                locals.truncate(base);
                return Origin::Never;
            }
            locals.push(value);
        }
        let result = self.expression(body.tail, locals);
        locals.truncate(base);
        result
    }

    fn expression(&self, id: super::ExprId, locals: &mut Vec<Origin>) -> Origin {
        match self.program.expr(id) {
            Expr::Atom(atom) => locals[atom.0.index()].clone(),
            Expr::Call(callee, args) => {
                self.results[callee.index()].substitute(self.program.atoms(args), locals)
            }
            Expr::Con(ctor, args) => {
                let fields = self
                    .program
                    .atoms(args)
                    .iter()
                    .map(|a| locals[a.0.index()].clone());
                self.constructor(ctor, fields)
            }
            Expr::Static(value) => self.constant(self.program.constant(value)),
            Expr::Match(on, arms) => self.matched(on, arms, locals),
        }
    }

    fn constructor(&self, ctor: CtorId, fields: impl Iterator<Item = Origin>) -> Origin {
        let owner = self.program.ctor(ctor).owner;
        if super::sequence::sequence(self.program, owner).is_some() {
            return Origin::Unknown;
        }
        let mut value = Origin::constructed(ctor, fields.collect());
        value.limit(self.program, &mut Vec::new());
        value
    }

    fn constant(&self, value: Constant<'_>) -> Origin {
        let ConstantView::Constructor(ctor) = value.view() else {
            return Origin::Unknown;
        };
        let ctor = ctor.constructor();
        self.constructor(
            ctor,
            self.program.fields(ctor).iter().map(|_| Origin::Unknown),
        )
    }

    fn matched(&self, on: Atom, arms: Range, locals: &mut Vec<Origin>) -> Origin {
        let source = locals[on.0.index()].clone();
        let base = locals.len();
        let mut result = Origin::Never;
        for arm in self.program.arms(arms) {
            if self.bind_fields(arm.ctor, &source, locals) {
                result.join(self.body(arm.body, locals));
                locals.truncate(base);
            }
        }
        result
    }

    fn bind_fields(&self, ctor: CtorId, source: &Origin, locals: &mut Vec<Origin>) -> bool {
        if let Origin::Constructed(cases) = source {
            let Some(fields) = cases.get(&ctor) else {
                return false;
            };
            locals.extend_from_slice(fields);
            return true;
        }
        let owner = self.program.ctor(ctor).owner;
        let tail = super::sequence::sequence(self.program, owner)
            .filter(|shape| shape.push == ctor)
            .map(|shape| shape.recursive);
        locals.extend((0..self.program.fields(ctor).len()).map(|at| {
            if tail == Some(at) {
                source.clone().shortened()
            } else {
                Origin::Unknown
            }
        }));
        true
    }
}
