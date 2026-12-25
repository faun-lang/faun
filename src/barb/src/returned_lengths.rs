//! Bounds for the length of a returned list, or of a list in a field of the
//! result.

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
    fn same_field(&self, other: &Self) -> bool {
        let count = |piece: &Self| match piece.length {
            Length::Plus(count) | Length::PlusForwarded(count) => Some(count),
            Length::Whole | Length::Slice => None,
        };
        self.field == other.field && self.argument == other.argument && count(self) == count(other)
    }

    pub(super) fn bounds(&self, inputs: &[Bounds]) -> Bounds {
        let bounds = inputs[self.argument];
        match self.length {
            Length::Plus(count) | Length::PlusForwarded(count) => bounds.plus(inputs[count]),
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
    let mut lengths: Vec<_> = program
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
        .collect();
    for id in program.function_ids() {
        let Some(body) = program.function(id).body() else {
            continue;
        };
        if let Some(piece) = forwarded(program, body, program.params(id).len(), &lengths) {
            let stored = &mut lengths[id.index()];
            if stored.cases.is_empty() {
                stored.cases = constructors(program, program.function(id).result);
            }
            stored.pieces.push(piece);
        }
    }
    lengths
}

/// Returns the counted field if every path of a definition ends in a call of a
/// counted builder. The definition must pass its own parameters as the list and
/// the count.
fn forwarded(program: &Program, body: Body, params: usize, lengths: &[Lengths]) -> Option<Piece> {
    match program.expr(body.tail) {
        Expr::Match(_, arms) => {
            let mut common: Option<Piece> = None;
            for arm in program.arms(arms) {
                let next = forwarded(program, arm.body, params, lengths)?;
                if common
                    .as_ref()
                    .is_some_and(|piece| !piece.same_field(&next))
                {
                    return None;
                }
                common = Some(next);
            }
            common
        }
        Expr::Call(callee, args) => {
            let args = program.atoms(args);
            lengths[callee.index()].pieces.iter().find_map(|piece| {
                let Length::Plus(count) = piece.length else {
                    return None;
                };
                let argument = args[piece.argument].0.index();
                let count = args[count].0.index();
                (argument < params && count < params).then_some(Piece {
                    field: piece.field,
                    slot: piece.slot,
                    argument,
                    length: Length::PlusForwarded(count),
                })
            })
        }
        _ => None,
    }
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

// Recognizes a loop that appends one element per step and returns the list in a
// field, possibly next to other state. Only tail calls matter for the proof.
// Other recursive calls build separate lists.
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
                let field = ResultField { constructor, index };
                return Some(Piece {
                    field: Some(field),
                    slot: Some(slot(p, field)),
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
