//! Result bounds obtained from a returned list or a list in a result field.

use crate::{Bounds, FnId, Program, ResultField, ReturnedPiece, TypeId, single_field};

#[derive(Debug, Default)]
pub(super) struct Lengths {
    pub(super) cases: Vec<(usize, usize)>,
    pub(super) pieces: Vec<Piece>,
}

#[derive(Debug)]
pub(super) struct Piece {
    pub(super) field: Option<ResultField>,
    argument: usize,
    whole: bool,
}

impl Piece {
    pub(super) fn bounds(&self, inputs: &[Bounds]) -> Bounds {
        let mut bounds = inputs[self.argument];
        if !self.whole && !bounds.is_nothing() {
            bounds.low = 0;
        }
        bounds
    }
}

pub(super) fn infer(program: &Program, slices: &[Vec<ReturnedPiece>]) -> Vec<Lengths> {
    program
        .function_ids()
        .zip(slices)
        .map(|(id, pieces)| {
            let result = program.function(id).result;
            let pieces: Vec<_> = pieces
                .iter()
                .filter_map(|piece| simplify(program, id, result, piece))
                .collect();
            let cases = if pieces.iter().any(|piece| piece.field.is_some()) {
                constructors(program, result)
            } else {
                Vec::new()
            };
            Lengths { cases, pieces }
        })
        .collect()
}

fn simplify(program: &Program, id: FnId, result: TypeId, piece: &ReturnedPiece) -> Option<Piece> {
    let input = program.params(id)[piece.parameter];
    if !is_counted_list(program, input) {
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
        argument: piece.parameter,
        whole: piece.whole,
    })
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

fn is_counted_list(program: &Program, mut ty: TypeId) -> bool {
    for _ in 0..program.types().len() {
        match single_field(program, ty) {
            Some(inner) => ty = inner.field,
            None => return crate::sequence::sequence(program, ty).is_some(),
        }
    }
    false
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
