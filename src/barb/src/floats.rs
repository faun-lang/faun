//! Float operations, recognized by their code.
//!
//! A float is a pattern wrapped in one-field products down to a natural,
//! and an operation on one is a definition walking that pattern bit by bit.
//! No equation says a walk like that rounds as IEEE 754 does, so Barb does
//! not try to prove it: it knows the standard's own routines by their
//! [`fingerprint`]s, written out ahead of time from the standard and checked
//! against the host's arithmetic. A definition whose code is one of them
//! is that operation; the frontend says nothing about it.

use num_bigint::BigUint;

use crate::float::{Float, Format};

use super::budget::Budget;
use super::constant::{ConstantView, OwnedConstant};
use super::evaluate::{CannotFold, Evaluation};
use super::fingerprint::fingerprint;
use super::program::single_field;
use super::{CtorId, FnId, Program, TypeId, TypeShape, type_shape};

mod known;

/// What a reference routine of the standard computes.
#[derive(Clone, Copy, Debug)]
pub(super) enum Known {
    /// An IEEE 754 operation on patterns of one format.
    Float(Float),
    /// The magnitude of a pattern's integer part, rounded toward zero, and
    /// zero where the pattern is an infinity or a NaN.
    Truncation(Format),
}

/// The constructors a pattern of `ty` is wrapped in, outermost first, and
/// the natural inside them; nothing where `ty` is not a wrapped natural.
pub(super) fn wrapped(program: &Program, mut ty: TypeId) -> Option<(Vec<CtorId>, TypeId)> {
    let mut wrappers = Vec::new();
    loop {
        if matches!(type_shape(program, ty), TypeShape::Natural { .. }) {
            return Some((wrappers, ty));
        }
        let super::SingleField { constructor, field } = single_field(program, ty)?;
        wrappers.push(constructor);
        ty = field;
    }
}

/// Record, on each definition whose code is a reference float routine,
/// the IEEE 754 operation it computes.
///
/// A candidate takes one to three values of the type it answers, a natural in
/// one or more one-field wrappers. Its [`fingerprint`] -- its code and all
/// the code it reaches, as canonicalizing left it -- is looked up among the
/// standard's own routines. A match is that routine, so it computes that
/// operation exactly as the routine does, and nothing the frontend says is
/// trusted. A definition written any other way is not recognized and
/// answers by its body.
///
/// The fact stays on the definition from here on. A recognized definition
/// is neither rewritten nor inlined, and what its helpers become under
/// rewriting still means what they meant, so the fact still holds where a
/// later fingerprint would differ.
pub(super) fn recognise(program: &mut Program) {
    if program.floats_walked() || known::KNOWN.is_empty() {
        return;
    }
    let found: Vec<_> = (0..program.functions().len())
        .map(FnId::at)
        .filter(|&id| candidate(program, id) || truncation_candidate(program, id))
        .filter_map(|id| {
            let print = fingerprint(program, id)?;
            let &(_, known) = known::KNOWN.iter().find(|(known, _)| *known == print)?;
            Some((id, known))
        })
        .collect();
    for (id, known) in found {
        match known {
            Known::Float(float)
                if candidate(program, id)
                    && float.operation.arity() == program.params(id).len()
                    && !(program.without_floats()
                        && float.operation == crate::float::Operation::ProductError) =>
            {
                program.recognise_float(id, float);
            }
            Known::Truncation(format) if truncation_candidate(program, id) => {
                program.recognise_truncation(id, format);
            }
            Known::Float(_) | Known::Truncation(_) => {}
        }
    }
}

/// Whether `id` has the shape of a truncation: a body, taking one pattern
/// in one-field wrappers and answering a natural.
fn truncation_candidate(program: &Program, id: FnId) -> bool {
    let function = program.function(id);
    function.body().is_some()
        && matches!(
            type_shape(program, function.result),
            TypeShape::Natural { .. }
        )
        && matches!(program.params(id), &[param]
            if wrapped(program, param).is_some_and(|(wrappers, _)| !wrappers.is_empty()))
}

/// Whether `id` has the shape of a float operation: a body, taking one to
/// three of the type it answers, which is a natural in one-field wrappers.
fn candidate(program: &Program, id: FnId) -> bool {
    let function = program.function(id);
    let params = program.params(id);
    function.body().is_some()
        && (1..=3).contains(&params.len())
        && params.iter().all(|&ty| ty == function.result)
        && wrapped(program, function.result).is_some_and(|(wrappers, _)| !wrappers.is_empty())
}

/// A recognized float call's answer, from its operands' patterns; nothing where an
/// operand is no pattern of the format, which the body then answers.
pub(super) fn evaluate<'a>(
    program: &Program,
    float: Float,
    result: TypeId,
    fields: impl ExactSizeIterator<Item = &'a OwnedConstant>,
    budget: &mut Budget,
) -> Option<Evaluation> {
    let mut patterns = Vec::with_capacity(fields.len());
    for field in fields {
        let mut value = field.clone();
        let natural = loop {
            match value.as_constant(program.type_info()).view() {
                ConstantView::Natural(natural) => break natural.try_u64().ok()?,
                ConstantView::Constructor(_) => {
                    let parts = value.parts(program.type_info(), budget);
                    let mut inner = match parts {
                        Ok(parts) => parts.fields,
                        Err(limit) => return Some(Err(limit.into())),
                    };
                    value = inner.pop()?;
                }
                ConstantView::Spine(_) => return None,
            }
        };
        if natural > float.format.greatest() {
            return None;
        }
        patterns.push(natural);
    }
    let (wrappers, natural) = wrapped(program, result)?;
    let mut output = OwnedConstant::number(
        program.type_info(),
        natural,
        &BigUint::from(float.calculate(&patterns)),
    );
    for &constructor in wrappers.iter().rev() {
        let fields = std::iter::once(&output);
        output = match OwnedConstant::build(program.type_info(), constructor, fields, budget) {
            Ok(output) => output,
            Err(super::constant::ConstructionError::Limit(limit)) => {
                return Some(Err(CannotFold::from(limit)));
            }
            Err(error) => panic!("invalid float result type: {error}"),
        };
    }
    Some(Ok(output))
}
