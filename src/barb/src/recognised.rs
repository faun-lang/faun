//! Functions that the compiler recognizes from their code.

use super::float::{Float, Format};
use super::index::Pool;
use super::{
    BitCount, FnId, Operation, Program, Rotation, SequenceOperation, TagConversion, TypeId,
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

    /// The number of functions that were searched.
    pub(super) const fn len(&self) -> usize {
        self.0.len()
    }

    /// Record a function that wasn't recognized before.
    pub(super) fn insert(&mut self, id: FnId, meaning: Meaning) {
        let known = self.0[id].replace(meaning);
        debug_assert_eq!(known, None, "a function has one meaning");
    }

    /// Record each function that `meaning` recognizes. It is called with the
    /// functions recognized before, and only for the others.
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
