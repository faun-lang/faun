//! Functions that the compiler recognizes from their code.

use super::float::{Float, Format};
use super::index::Pool;
use super::{
    BitCount, CtorId, FnId, Operation, Program, Rotation, SequenceOperation, TagConversion, TypeId,
};

/// What a recognized function computes.
///
/// `add(a, b)` on `Nat` is written as a recursive function. Its meaning is
/// `Arithmetic(Operation::Add)`, so passes can treat a call to it as an addition
/// without reading its body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Meaning {
    Arithmetic(Operation),
    Sequence(SequenceOperation),
    /// An IEEE 754 operation.
    Float(Float),
    /// The conversion of a float in this format to an integer.
    Truncation(Format),
    Rotation(Rotation),
    BitCount(BitCount),
    TagConversion(TagConversion),
}

/// A function that compares two values. It returns `yes` if the comparison holds,
/// and otherwise `no`.
#[derive(Clone, Copy)]
pub(super) struct Comparison {
    pub(super) callee: FnId,
    pub(super) yes: CtorId,
    pub(super) no: CtorId,
}

/// The meaning of each function that has been recognized.
///
/// A function that was declared after the program was searched counts as not
/// recognized.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Recognised(Pool<FnId, Option<Meaning>>);

impl Recognised {
    /// A table for `functions` functions, none of them recognized yet.
    pub(super) fn none(functions: usize) -> Self {
        Self((0..functions).map(|_| None).collect())
    }

    /// Record a function that wasn't recognized before.
    pub(super) fn insert(&mut self, id: FnId, meaning: Meaning) {
        let known = self.0[id].replace(meaning);
        debug_assert_eq!(known, None, "a function has one meaning");
    }

    /// Call `meaning` on each function that isn't recognized yet, and record the
    /// results. Every call receives the table as it was before the search.
    pub(super) fn search(&mut self, meaning: impl Fn(&Self, FnId) -> Option<Meaning>) {
        let found: Vec<_> = (self.0.ids())
            .filter(|&id| !self.is_recognised(id))
            .filter_map(|id| Some((id, meaning(self, id)?)))
            .collect();
        for (id, meaning) in found {
            self.insert(id, meaning);
        }
    }

    fn meaning(&self, id: FnId) -> Option<Meaning> {
        self.0.get(id).copied().flatten()
    }

    pub(super) fn is_recognised(&self, id: FnId) -> bool {
        self.meaning(id).is_some()
    }

    /// Snapshot the function range before a pass starts adding helpers.
    pub(super) fn remaining(&self, program: &Program) -> impl Iterator<Item = FnId> + '_ {
        program.function_ids().filter(|&id| !self.is_recognised(id))
    }

    /// The recognized functions, in the order they were declared.
    pub(super) fn iter(&self) -> impl Iterator<Item = (FnId, Meaning)> {
        let functions = self.0.iter_enumerated();
        functions.filter_map(|(id, &meaning)| Some((id, meaning?)))
    }

    pub(super) fn operation(&self, id: FnId) -> Option<Operation> {
        match self.meaning(id)? {
            Meaning::Arithmetic(operation) => Some(operation),
            _ => None,
        }
    }

    pub(super) fn sequence(&self, id: FnId) -> Option<SequenceOperation> {
        match self.meaning(id)? {
            Meaning::Sequence(operation) => Some(operation),
            _ => None,
        }
    }

    pub(super) fn float(&self, id: FnId) -> Option<Float> {
        match self.meaning(id)? {
            Meaning::Float(float) => Some(float),
            _ => None,
        }
    }

    pub(super) fn truncation(&self, id: FnId) -> Option<Format> {
        match self.meaning(id)? {
            Meaning::Truncation(format) => Some(format),
            _ => None,
        }
    }

    pub(super) fn rotation(&self, id: FnId) -> Option<Rotation> {
        match self.meaning(id)? {
            Meaning::Rotation(rotation) => Some(rotation),
            _ => None,
        }
    }

    pub(super) fn bit_count(&self, id: FnId) -> Option<BitCount> {
        match self.meaning(id)? {
            Meaning::BitCount(count) => Some(count),
            _ => None,
        }
    }

    pub(super) fn tag_conversion(&self, id: FnId) -> Option<TagConversion> {
        match self.meaning(id)? {
            Meaning::TagConversion(conversion) => Some(conversion),
            _ => None,
        }
    }

    /// The first function that computes `operation` with these types.
    pub(super) fn operation_over(
        &self,
        program: &Program,
        operation: Operation,
        params: &[TypeId],
        result: TypeId,
    ) -> Option<FnId> {
        self.over(program, Meaning::Arithmetic(operation), params)
            .find(|&id| program.function(id).result == result)
    }

    /// The first function that computes `operation` with these parameters.
    pub(super) fn sequence_over(
        &self,
        program: &Program,
        operation: SequenceOperation,
        params: &[TypeId],
    ) -> Option<FnId> {
        self.over(program, Meaning::Sequence(operation), params)
            .next()
    }

    /// The first function that computes `<` on two values of type `ty`.
    pub(super) fn less_than(&self, program: &Program, ty: TypeId) -> Option<Comparison> {
        self.comparison(program, ty, |operation| match operation {
            Operation::LessThan { yes, no } => Some((yes, no)),
            _ => None,
        })
    }

    /// The first function that computes `==` on two values of type `ty`.
    pub(super) fn equality(&self, program: &Program, ty: TypeId) -> Option<Comparison> {
        self.comparison(program, ty, |operation| match operation {
            Operation::Equals { yes, no } => Some((yes, no)),
            _ => None,
        })
    }

    fn comparison(
        &self,
        program: &Program,
        ty: TypeId,
        results: impl Fn(Operation) -> Option<(CtorId, CtorId)>,
    ) -> Option<Comparison> {
        self.iter().find_map(|(callee, meaning)| {
            let Meaning::Arithmetic(operation) = meaning else {
                return None;
            };
            let (yes, no) = results(operation)?;
            (program.params(callee) == [ty, ty]).then_some(Comparison { callee, yes, no })
        })
    }

    /// The functions with these parameters and this meaning.
    pub(super) fn over(
        &self,
        program: &Program,
        wanted: Meaning,
        params: &[TypeId],
    ) -> impl Iterator<Item = FnId> {
        self.iter()
            .filter(move |&(id, meaning)| meaning == wanted && program.params(id) == params)
            .map(|(id, _)| id)
    }
}
