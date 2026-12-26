//! Recognizes rotations from arithmetic on naturals, before the size of a
//! machine word is chosen.
use super::recognised::Recognised;
use super::symbolic::{self, Term};
use num_traits::ToPrimitive;

use super::{FnId, Operation, Program};

/// A left rotation of the first parameter by the second modulo `bits`. The
/// first must fit in `bits`. `Facts` checks its range before it reports the
/// rotation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rotation {
    pub bits: u16,
}

fn call(term: &Term, operation: Operation) -> Option<(&Term, &Term)> {
    match term {
        Term::Call(found, left, right) if *found == operation => Some((left, right)),
        _ => None,
    }
}

/// Returns the rotation that `id` computes, if its body has a shape that is
/// recognized.
pub(super) fn recognise(program: &Program, recognised: &Recognised, id: FnId) -> Option<Rotation> {
    if program.params(id).len() != 2 {
        return None;
    }
    let result = symbolic::evaluate(program, recognised, id, 128, 0)?;
    let (left, right) = call(&result, Operation::Add)?;
    recognize_parts(program, left, right).or_else(|| recognize_parts(program, right, left))
}

fn recognize_parts(program: &Program, low: &Term, high: &Term) -> Option<Rotation> {
    let (moved, limit) = call(low, Operation::Mod)?;
    let (other, divisor) = call(high, Operation::Div)?;
    let limit = limit.number(program)?.to_u128()?;
    if !limit.is_power_of_two() || divisor.number(program)?.to_u128()? != limit {
        return None;
    }
    let bits = u16::try_from(limit.trailing_zeros()).ok()?;
    if !matches!(bits, 8 | 16 | 32 | 64) {
        return None;
    }
    // Check both shifts against the equation. Comparing two arbitrary
    // expression trees could revisit a shared subtree exponentially often.
    for shift in [moved, other] {
        let (value, power) = call(shift, Operation::Mul)?;
        let (two, count) = call(power, Operation::Pow)?;
        let (amount, modulus) = call(count, Operation::Mod)?;
        if !matches!(value, Term::Parameter(0))
            || !matches!(amount, Term::Parameter(1))
            || two.number(program)?.to_u16()? != 2
            || modulus.number(program)?.to_u16()? != bits
        {
            return None;
        }
    }
    Some(Rotation { bits })
}
