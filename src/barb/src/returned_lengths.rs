//! Bounds for the length of a returned list, or of a list in a field of the
//! result.

use super::partial::{self, Branch, Call, Domain};
use crate::{
    Arm, Body, Bounds, ConstId, CtorId, FnId, Program, ResultField, ReturnedPiece,
    SequenceOperation, TypeId, TypeShape, recognised::Recognised, single_field, walk,
};

#[derive(Debug, Default)]
pub(super) struct Lengths {
    pub(super) cases: Vec<(usize, usize)>,
    pub(super) pieces: Vec<Piece>,
}

#[derive(Debug)]
pub(super) struct Piece {
    pub(super) field: Option<ResultField>,
    /// The index of the field among the solver's field bounds.
    slot: Option<usize>,
    argument: usize,
    length: Length,
}

/// A result field that contains the list passed as `onto`, with one element
/// appended for each step of `count`. The numbers are parameter positions, and
/// `slot` is the index of the field's bounds.
#[derive(Clone, Copy, Debug)]
pub(super) struct CountedField {
    pub(super) slot: usize,
    pub(super) onto: usize,
    pub(super) count: usize,
}

#[derive(Debug)]
enum Length {
    Whole,
    Slice,
    Plus(usize),
    /// The same as `Plus`, for a definition that only calls such a builder.
    PlusForwarded(usize),
}

impl Lengths {
    pub(super) fn builder(&self) -> Option<(usize, usize)> {
        self.pieces.iter().find_map(|piece| match piece.length {
            Length::Plus(count) => Some((piece.argument, count)),
            _ => None,
        })
    }

    pub(super) fn counted_field(&self) -> Option<CountedField> {
        self.pieces.iter().find_map(|piece| {
            let (Length::Plus(count) | Length::PlusForwarded(count)) = piece.length else {
                return None;
            };
            Some(CountedField {
                slot: piece.slot?,
                onto: piece.argument,
                count,
            })
        })
    }
}

impl Piece {
    pub(super) fn bounds(&self, inputs: &[Bounds]) -> Bounds {
        let bounds = inputs[self.argument];
        match self.length {
            Length::Plus(count) | Length::PlusForwarded(count) => bounds.plus(inputs[count]),
            Length::Slice if !bounds.is_nothing() => Bounds::new(0, bounds.high),
            _ => bounds,
        }
    }
}

pub(super) fn infer(
    program: &Program,
    slices: &[Vec<ReturnedPiece>],
    known: &Recognised,
) -> Vec<Lengths> {
    let mut results = vec![false; program.types().len()];
    let mut lengths: Vec<_> = program
        .function_ids()
        .zip(slices)
        .map(|(id, pieces)| {
            let result = program.function(id).result;
            let builder = counted(program, id, known);
            results[result.index()] |= builder.is_some();
            let pieces: Vec<_> = pieces
                .iter()
                .filter_map(|piece| simplify(program, id, result, piece))
                .chain(builder)
                .collect();
            let cases = if pieces.iter().any(|piece| piece.field.is_some()) {
                constructors(program, result)
            } else {
                Vec::new()
            };
            Lengths { cases, pieces }
        })
        .collect();
    // Only a function returning the same type as a counted builder could
    // pass its result on. Avoid interpreting unrelated definitions.
    for id in program
        .function_ids()
        .filter(|&id| results[program.function(id).result.index()])
    {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        if let Some(piece) = Proof::Forward(&lengths).check(program, body, program.params(id).len())
        {
            let stored = &mut lengths[id.index()];
            if stored.cases.is_empty() {
                stored.cases = constructors(program, program.function(id).result);
            }
            stored.pieces.push(piece);
        }
    }
    lengths
}

fn simplify(program: &Program, id: FnId, result: TypeId, piece: &ReturnedPiece) -> Option<Piece> {
    let input = program.params(id)[piece.parameter];
    if !matches!(program.bare_shape(input)?, TypeShape::Sequence { .. }) {
        return None;
    }
    let field = if transparent(program, result, &piece.fields) {
        None
    } else {
        let [field, rest @ ..] = piece.fields.as_ref() else {
            return None;
        };
        let ty = program.fields(field.constructor)[field.index];
        if !transparent(program, ty, rest) {
            return None;
        }
        Some(*field)
    };
    Some(Piece {
        field,
        slot: field.map(|field| slot(program, field)),
        argument: piece.parameter,
        length: if piece.whole {
            Length::Whole
        } else {
            Length::Slice
        },
    })
}

fn slot(program: &Program, field: ResultField) -> usize {
    crate::ranges::slot(program, field.constructor, field.index)
}

fn transparent(program: &Program, ty: TypeId, path: &[ResultField]) -> bool {
    match path {
        [] => crate::sequence::sequence(program, ty).is_some(),
        [field, rest @ ..] => {
            field.index == 0
                && single_field(program, ty).is_some_and(|inner| {
                    inner.constructor == field.constructor
                        && transparent(program, inner.field, rest)
                })
        }
    }
}

fn constructors(program: &Program, result: TypeId) -> Vec<(usize, usize)> {
    program
        .ctors(result)
        .iter()
        .enumerate()
        .map(|(tag, ctor)| {
            let tag = u32::try_from(tag).expect("constructor tag");
            (
                program.ctor_at(result, tag).index(),
                program.types_of(ctor.fields).len(),
            )
        })
        .collect()
}

/// A step must advance its spine and append exactly one element to a
/// list returned at the base case. The append can precede a branch or be
/// bound inside it. Only the value actually returned proves a length.
fn counted(p: &Program, id: FnId, known: &Recognised) -> Option<Piece> {
    let params = p.params(id);
    let input = walk::spine(p, id)?;
    let (constructor, fields) = p.expr(input.done.body.tail).construction()?;
    for (index, field) in p.atoms(fields).iter().enumerate() {
        let argument = field.0.index();
        if argument >= params.len()
            || argument == input.subject
            || crate::sequence::sequence(p, params[argument]).is_none()
        {
            continue;
        }
        let proof = Proof::Step {
            id,
            known,
            argument,
            field: ResultField { constructor, index },
            count: input.subject,
            rest: params.len() + input.recursive,
        };
        let base = params.len() + p.fields(input.step.ctor).len();
        if let Some(piece) = proof.check(p, input.step.body, base) {
            return Some(piece);
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Input(usize),
    Appended,
    Output(ResultField, usize, usize),
    Unknown,
}

enum Proof<'a> {
    Step {
        id: FnId,
        known: &'a Recognised,
        argument: usize,
        field: ResultField,
        count: usize,
        rest: usize,
    },
    Forward(&'a [Lengths]),
}

impl Proof<'_> {
    fn check(mut self, p: &Program, body: Body, base: usize) -> Option<Piece> {
        let args = (0..base).map(Value::Input);
        let Value::Output(field, argument, count) = partial::inspect(p, &mut self, body, args)?
        else {
            return None;
        };
        let length = match self {
            Self::Step { .. } => Length::Plus(count),
            Self::Forward(_) => Length::PlusForwarded(count),
        };
        Some(Piece {
            field: Some(field),
            slot: Some(slot(p, field)),
            argument,
            length,
        })
    }

    fn result(&self, callee: FnId, args: &[Value]) -> Option<Value> {
        use Value::{Appended, Input, Output};
        match *self {
            Self::Step {
                id,
                known,
                argument,
                field,
                count,
                rest,
            } => {
                if callee == id {
                    return (args[count] == Input(rest) && args[argument] == Appended)
                        .then_some(Output(field, argument, count));
                }
                (known.sequence(callee) == Some(SequenceOperation::Append)
                    && args[0] == Input(argument))
                .then_some(Appended)
            }
            Self::Forward(lengths) => lengths[callee.index()].pieces.iter().find_map(|piece| {
                let Length::Plus(count) = piece.length else {
                    return None;
                };
                let (Input(arg), Input(n)) = (args[piece.argument], args[count]) else {
                    return None;
                };
                Some(Output(piece.field?, arg, n))
            }),
        }
    }
}

impl Domain for Proof<'_> {
    type Value = Value;

    fn constant(&mut self, _: ConstId) -> Option<Value> {
        Some(Value::Unknown)
    }

    fn construct(&mut self, _: CtorId, _: Vec<Value>) -> Option<Value> {
        Some(Value::Unknown)
    }

    fn call(&mut self, callee: FnId, args: Vec<Value>, _: usize) -> Option<Call<Value>> {
        Some(Call::Return(
            self.result(callee, &args).unwrap_or(Value::Unknown),
        ))
    }

    fn branch(&mut self, _: &Value, _: &[Arm]) -> Option<Branch<Value>> {
        Some(Branch::agree(|_| Value::Unknown))
    }
}
