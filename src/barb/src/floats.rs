//! Recognizes float operations by a hash of their code.
//!
//! In Barb, a float is a natural that holds its bits, wrapped in one or more
//! types with a single field. The standard library implements each operation on
//! those bits in Faun. Barb has no way to prove that such code rounds as IEEE
//! 754 requires, so it compares the code with the library's own routines by
//! their [`fingerprint`]s. The table of fingerprints is generated from the
//! library, whose results are tested against the host's arithmetic.

use num_bigint::BigUint;

use crate::float::{Float, Format};

use super::budget::Budget;
use super::constant::{ConstantView, OwnedConstant};
use super::evaluate::{CannotFold, Evaluation};
use super::fingerprint::fingerprint;
use super::program::single_field;
use super::{CtorId, FnId, Program, TypeId, TypeShape, type_shape};

mod known;

/// The operation that a routine of the standard library computes.
#[derive(Clone, Copy, Debug)]
pub(super) enum Known {
    /// An IEEE 754 operation on the bits of one format.
    Float(Float),
    /// The integer part of a float's magnitude, rounded toward zero, or zero
    /// for an infinity or a NaN.
    Truncation(Format),
}

/// Returns the constructors that wrap a natural in `ty`, outermost first, and
/// the type of the natural. Returns nothing if `ty` isn't a wrapped natural.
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

/// Records the float operation that each definition computes.
///
/// A definition is recognized if its [`fingerprint`] is in the table. The
/// fingerprint covers its code and all the code it calls, after
/// canonicalization. A routine written in any other way isn't recognized and
/// runs as written.
///
/// The fact stays valid after later passes, although the fingerprint may
/// change. A recognized definition is never rewritten or inlined, and rewriting
/// its helpers doesn't change what they compute.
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

/// Returns whether `id` could be a truncation. It must have a body, take one
/// wrapped natural and return a natural.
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

/// Returns whether `id` could be a float operation. It must have a body and one
/// to three parameters of the type it returns, which is a wrapped natural.
fn candidate(program: &Program, id: FnId) -> bool {
    let function = program.function(id);
    let params = program.params(id);
    function.body().is_some()
        && (1..=3).contains(&params.len())
        && params.iter().all(|&ty| ty == function.result)
        && wrapped(program, function.result).is_some_and(|(wrappers, _)| !wrappers.is_empty())
}

/// Evaluates a call of a recognized float operation. Returns nothing if an
/// operand isn't a valid pattern of the format, and the body is then evaluated
/// instead.
pub(super) fn evaluate(
    program: &Program,
    float: Float,
    result: TypeId,
    fields: &[OwnedConstant],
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
        output = match OwnedConstant::build(program.type_info(), constructor, &[output], budget) {
            Ok(output) => output,
            Err(super::constant::ConstructionError::Limit(limit)) => {
                return Some(Err(CannotFold::from(limit)));
            }
            Err(error) => panic!("invalid float result type: {error}"),
        };
    }
    Some(Ok(output))
}
