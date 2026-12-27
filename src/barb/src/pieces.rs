//! Find results that are slices of an argument.
//!
//! The analysis follows only paths that return. In a call cycle, it starts by
//! assuming that no call returns and repeats until the results stop changing. A
//! recursive path therefore counts only once the call in it is known to return.

use std::collections::BTreeMap;
use std::rc::Rc;

use super::partial::{self, Branch, Call, Domain};
use super::{Arm, ConstId, ConstantView, CtorId, FnId, Program, SequenceOperation};
use super::{TypeId, TypeShape, type_shape};

#[cfg(test)]
mod tests;

/// A step on the path from a result to a list stored in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResultField {
    pub constructor: CtorId,
    /// The position of the field, counted from zero.
    pub index: usize,
}

/// A list in a result that is a slice of an argument. It has at most as many
/// elements as the argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReturnedPiece {
    /// The path to the list. Empty if the result itself is the list.
    pub fields: Box<[ResultField]>,
    /// The parameter's position in Barb, counted from zero. Lowering may later
    /// flatten the parameters.
    pub parameter: usize,
    /// Whether the list has the same length as the argument.
    pub whole: bool,
}

pub(super) fn analyze(
    program: &Program,
    sequence_operation: &dyn Fn(FnId) -> Option<SequenceOperation>,
) -> Vec<Vec<ReturnedPiece>> {
    let mut analysis = Analysis {
        program,
        sequence_operation,
        results: vec![Origin::Never; program.functions().len()],
    };
    for round in program.graph().rounds.iter() {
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
    // The value was built by one of these constructors. The others were never
    // returned.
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

    fn substitute(&self, args: &[Self]) -> Self {
        match self {
            Self::Parameter { at, whole } => {
                let source = args[*at].buffer();
                if *whole { source } else { source.shortened() }
            }
            Self::Constructed(cases) => Self::Constructed(Rc::new(
                cases
                    .iter()
                    .map(|(&ctor, fields)| {
                        let fields = fields.iter().map(|f| f.substitute(args)).collect();
                        (ctor, fields)
                    })
                    .collect(),
            )),
            _ => self.clone(),
        }
    }

    // A recursive type could nest without end. If a type occurs again inside
    // its own fields, the inner value becomes unknown.
    // Sharing can also double the paths at each level of a product.
    // Charge each visited field before copying its children.
    fn limit(&mut self, program: &Program, path: &mut Vec<TypeId>, work: &mut usize) -> Option<()> {
        *work = work.checked_sub(1)?;
        let Self::Constructed(cases) = self else {
            return Some(());
        };
        let (&first, _) = cases
            .first_key_value()
            .expect("a constructed value has a case");
        let ty = program.ctor(first).owner;
        if path.contains(&ty) {
            *self = Self::Unknown;
            return Some(());
        }
        path.push(ty);
        for fields in Rc::make_mut(cases).values_mut() {
            for field in fields {
                field.limit(program, path, work)?;
            }
        }
        path.pop();
        Some(())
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
        if let [id] = *round
            && !self.program.graph().calls_itself(id)
        {
            self.results[id.index()] = self.function(id);
            return;
        }
        loop {
            let mut changed = false;
            for &id in round {
                // A failed proof is final, even if a later round could
                // traverse a smaller result within the work limit.
                if matches!(self.results[id.index()], Origin::Unknown) {
                    continue;
                }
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

    fn function(&mut self, id: FnId) -> Origin {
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
        let p = self.program;
        let args = p
            .params(id)
            .iter()
            .enumerate()
            .map(|(at, &ty)| Self::parameter(p, ty, at, &mut Vec::new()));
        partial::inspect(p, self, body, args).unwrap_or(Origin::Unknown)
    }

    fn parameter(p: &Program, ty: TypeId, at: usize, path: &mut Vec<TypeId>) -> Origin {
        if path.contains(&ty) {
            return Origin::Unknown;
        }
        match type_shape(p, ty) {
            TypeShape::Sequence { .. } => Origin::Parameter { at, whole: true },
            TypeShape::Wrapper { constructor, field } => {
                path.push(ty);
                let source = Self::parameter(p, field, at, path);
                path.pop();
                Origin::constructed(constructor, vec![source])
            }
            _ => Origin::Unknown,
        }
    }
}

impl Domain for Analysis<'_> {
    type Value = Origin;

    fn stops(value: &Origin) -> bool {
        matches!(value, Origin::Never)
    }

    fn call(&mut self, callee: FnId, args: Vec<Origin>, _: usize) -> Option<Call<Origin>> {
        Some(Call::Return(self.results[callee.index()].substitute(&args)))
    }

    fn construct(&mut self, ctor: CtorId, fields: Vec<Origin>) -> Option<Origin> {
        let owner = self.program.ctor(ctor).owner;
        if super::sequence::sequence(self.program, owner).is_some() {
            return Some(Origin::Unknown);
        }
        let mut value = Origin::constructed(ctor, fields);
        let mut work = partial::STEP_WORK;
        value.limit(self.program, &mut Vec::new(), &mut work)?;
        Some(value)
    }

    fn constant(&mut self, id: ConstId) -> Option<Origin> {
        let ConstantView::Constructor(value) = self.program.constant(id).view() else {
            return Some(Origin::Unknown);
        };
        let ctor = value.constructor();
        self.construct(ctor, vec![Origin::Unknown; self.program.fields(ctor).len()])
    }

    fn branch(&mut self, _: &Origin, _: &[Arm]) -> Option<Branch<Origin>> {
        Some(Branch::Join(Origin::Never, fields, Origin::join))
    }
}

fn fields(p: &Program, source: &Origin, ctor: CtorId) -> Option<Vec<Origin>> {
    if let Origin::Constructed(cases) = source {
        return cases.get(&ctor).cloned();
    }
    let mut fields = vec![Origin::Unknown; p.fields(ctor).len()];
    if let Some(list) = super::sequence::sequence(p, p.ctor(ctor).owner)
        && list.push == ctor
    {
        fields[list.recursive] = source.clone().shortened();
    }
    Some(fields)
}
