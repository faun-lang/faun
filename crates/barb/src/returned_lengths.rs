//! Result bounds obtained from a returned list or a list in a result field.

use crate::{
    Body, Bounds, Expr, FnId, Program, ResultField, ReturnedPiece, SequenceOperation, TypeId,
    TypeShape, facts::Recognised, single_field, type_shape, walk,
};

#[derive(Debug, Default)]
pub(super) struct Lengths {
    pub(super) cases: Vec<(usize, usize)>,
    pub(super) pieces: Vec<Piece>,
}

#[derive(Debug)]
pub(super) struct Piece {
    pub(super) field: Option<ResultField>,
    argument: usize,
    length: Length,
}

#[derive(Debug)]
enum Length {
    Whole,
    Slice,
    Plus(usize),
}

impl Lengths {
    pub(super) fn builder(&self) -> Option<(usize, usize)> {
        self.pieces.iter().find_map(|piece| match piece.length {
            Length::Plus(count) => Some((piece.argument, count)),
            _ => None,
        })
    }
}

impl Piece {
    pub(super) fn bounds(&self, inputs: &[Bounds]) -> Bounds {
        let bounds = inputs[self.argument];
        match self.length {
            Length::Plus(count) => bounds.plus(inputs[count]),
            Length::Slice if !bounds.is_nothing() => Bounds { low: 0, ..bounds },
            _ => bounds,
        }
    }
}

pub(super) fn infer(
    program: &Program,
    slices: &[Vec<ReturnedPiece>],
    known: &Recognised,
) -> Vec<Lengths> {
    program
        .function_ids()
        .zip(slices)
        .map(|(id, pieces)| {
            let result = program.function(id).result;
            let pieces: Vec<_> = pieces
                .iter()
                .filter_map(|piece| simplify(program, id, result, piece))
                .chain(counted(program, id, known))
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
        length: if piece.whole {
            Length::Whole
        } else {
            Length::Slice
        },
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

// A forward map can return its output beside a fold state. Prove the
// length from the tail calls alone. Nested calls build independent lists.
fn counted(p: &Program, id: FnId, known: &Recognised) -> Option<Piece> {
    let params = p.params(id);
    let input = walk::top_match(p, p.function(id).body()?)?;
    let count = input.subject;
    let (TypeShape::Natural {
        empty,
        push,
        recursive,
    }
    | TypeShape::Sequence {
        empty,
        push,
        recursive,
        ..
    }) = type_shape(p, params[count])
    else {
        return None;
    };
    let [done, step] = walk::split_arms(p, input.arms, empty, push)?;
    let Expr::Con(constructor, fields) = p.expr(done.body.tail) else {
        return None;
    };
    let proof = Step {
        id,
        count,
        rest: params.len() + recursive,
        known,
    };
    proof.output(
        p,
        constructor,
        fields,
        step.body,
        params.len() + p.fields(push).len(),
    )
}

struct Step<'a> {
    id: FnId,
    count: usize,
    rest: usize,
    known: &'a Recognised,
}

impl Step<'_> {
    fn output(
        &self,
        p: &Program,
        constructor: crate::CtorId,
        fields: crate::Range,
        body: Body,
        base: usize,
    ) -> Option<Piece> {
        let params = p.params(self.id);
        for (index, field) in p.atoms(fields).iter().enumerate() {
            let argument = field.0.index();
            if argument >= params.len()
                || argument == self.count
                || crate::sequence::sequence(p, params[argument]).is_none()
            {
                continue;
            }
            if self.check(p, body, base, argument) {
                return Some(Piece {
                    field: Some(ResultField { constructor, index }),
                    argument,
                    length: Length::Plus(self.count),
                });
            }
        }
        None
    }

    fn check(&self, p: &Program, body: Body, base: usize, argument: usize) -> bool {
        match p.expr(body.tail) {
            Expr::Match(_, arms) => {
                let at = base + p.bindings(body.bindings).len();
                p.arms(arms)
                    .iter()
                    .all(|arm| self.check(p, arm.body, at + p.fields(arm.ctor).len(), argument))
            }
            Expr::Call(f, args) if f == self.id => {
                let args = p.atoms(args);
                let next = args[argument].0.index();
                args[self.count].0.index() == self.rest
                    && walk::bound(p, body, base, next).is_some_and(|e| match p.expr(e) {
                        Expr::Call(g, a)
                            if self.known.sequences[g.index()]
                                == Some(SequenceOperation::Append) =>
                        {
                            p.atoms(a)[0].0.index() == argument
                        }
                        _ => false,
                    })
            }
            _ => false,
        }
    }
}
