//! Recognizes conversions between an enumeration and numbers.
//!
//! A constructor of an enumeration is stored as its position in the type.
//! `index(A1) -> 0`, `index(B1) -> 1` and so on therefore returns the number
//! that is already stored. The reverse, `at(0) -> A1`, `at(1) -> B1` and so on,
//! does the same up to the last number it names. All greater numbers give one
//! constructor.
//!
//! A definition is recognized by running its body on each case. For a number,
//! the run also checks whether increasing the input could change any
//! comparison. If none can change, the result holds for all greater inputs.

use super::partial::{self, Branch, Call, Domain};
use super::recognised::Recognised;
use super::{
    Arm, Body, ConstId, ConstantView, CtorId, FnId, Operation, Program, TypeShape, single_field,
    single_field_constant, type_shape,
};

/// The conversion that a definition computes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TagConversion {
    /// Returns the position of a constructor, counted from zero.
    Number,
    /// Returns the constructor at a position below `named`. Every other number
    /// gives the constructor at position `past`.
    Constructor { named: u32, past: u32 },
    /// Returns the same number in another natural type.
    Natural,
    /// Returns `yes` if both arguments are the same constructor, and `no`
    /// otherwise.
    Same { yes: CtorId, no: CtorId },
}

/// The fewest constructors of an enumeration that is recognized. A match on a
/// smaller one is better inlined, because each arm then shows what is known in
/// that case.
const FEWEST: usize = 8;

/// The most expressions that are evaluated for one case.
const WORK: usize = 1024;

pub(super) fn recognise(
    program: &Program,
    recognised: &Recognised,
    id: FnId,
) -> Option<TagConversion> {
    let to = program.function(id).result;
    let body = program.function(id).body()?;
    if super::arithmetic::is_conversion(program, id, recognised) {
        return Some(TagConversion::Natural);
    }
    let enumerates = |ty| {
        matches!(type_shape(program, ty), TypeShape::Enumeration)
            && program.ctors(ty).len() >= FEWEST
    };
    let from = match *program.params(id) {
        [from] => from,
        [left, right] if left == right => {
            return same(program, recognised, left, body);
        }
        _ => return None,
    };
    if enumerates(from) {
        numbers(program, recognised, from, body)
    } else if enumerates(to)
        && matches!(
            type_shape(program, super::peeled(program, from)?),
            TypeShape::Natural { .. }
        )
    {
        constructors(program, recognised, to, body)
    } else {
        None
    }
}

fn numbers(
    program: &Program,
    recognised: &Recognised,
    from: super::TypeId,
    body: Body,
) -> Option<TagConversion> {
    for tag in 0..u32::try_from(program.ctors(from).len()).ok()? {
        let mut case = Case::of(program, recognised);
        let result = case.body(body, vec![Value::Case(program.ctor_at(from, tag))])?;
        let Value::Number(Number { at, .. }) = result else {
            return None;
        };
        if at != u64::from(tag) {
            return None;
        }
    }
    Some(TagConversion::Number)
}

/// A comparison of enumerations with fewer constructors keeps its matches.
const FEWEST_COMPARED: usize = 3;

fn same(
    program: &Program,
    recognised: &Recognised,
    of: super::TypeId,
    body: Body,
) -> Option<TagConversion> {
    let count = u32::try_from(program.ctors(of).len()).ok()?;
    if !matches!(type_shape(program, of), TypeShape::Enumeration)
        || program.ctors(of).len() < FEWEST_COMPARED
    {
        return None;
    }
    let run = |left, right| {
        let passed = [left, right].map(|tag| Value::Case(program.ctor_at(of, tag)));
        match Case::of(program, recognised).body(body, passed.to_vec())? {
            Value::Case(ctor) => Some(ctor),
            Value::Number(_) => None,
        }
    };
    let (yes, no) = (run(0, 0)?, run(0, 1)?);
    let is_same = yes != no
        && (0..count).all(|left| {
            (0..count).all(|right| run(left, right) == Some(if left == right { yes } else { no }))
        });
    is_same.then_some(TagConversion::Same { yes, no })
}

fn constructors(
    program: &Program,
    recognised: &Recognised,
    to: super::TypeId,
    body: Body,
) -> Option<TagConversion> {
    for number in 0..=u32::try_from(program.ctors(to).len()).ok()? {
        let mut case = Case::of(program, recognised);
        let passed = Number {
            at: u64::from(number),
            moves: true,
        };
        let Value::Case(ctor) = case.body(body, vec![Value::Number(passed)])? else {
            return None;
        };
        let tag = program.tag(ctor);
        if !case.varies {
            // This constructor may be at its own position as well as being the
            // one for all greater numbers.
            return Some(TagConversion::Constructor {
                named: number + u32::from(tag == number),
                past: tag,
            });
        }
        if tag != number {
            return None;
        }
    }
    None
}

#[derive(Clone, Copy)]
enum Value {
    Number(Number),
    Case(CtorId),
}

/// A number in a run. `moves` is set if it is the argument, possibly less a
/// constant, so that it goes up when the argument does.
#[derive(Clone, Copy)]
struct Number {
    at: u64,
    moves: bool,
}

/// A run only needs to know whether a comparison could change. The
/// distance to that change can exceed a word even for word-sized operands.
struct Case<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    varies: bool,
}

impl<'a> Case<'a> {
    const fn of(program: &'a Program, recognised: &'a Recognised) -> Self {
        Self {
            program,
            recognised,
            varies: false,
        }
    }

    fn body(&mut self, body: Body, args: Vec<Value>) -> Option<Value> {
        partial::run(self.program, self, body, args, WORK, 0)
    }

    /// Returns the value of a constructor without fields, which is a case of an
    /// enumeration or zero.
    fn case(&self, ctor: CtorId) -> Option<Value> {
        match type_shape(self.program, self.program.ctor(ctor).owner) {
            TypeShape::Enumeration => Some(Value::Case(ctor)),
            TypeShape::Natural { empty, .. } if empty == ctor => Some(Value::Number(Number {
                at: 0,
                moves: false,
            })),
            _ => None,
        }
    }

    const fn equal(&mut self, left: Number, right: Number) -> bool {
        if left.moves != right.moves {
            let (moving, still) = if left.moves {
                (left, right)
            } else {
                (right, left)
            };
            self.varies |= moving.at <= still.at;
        }
        left.at == right.at
    }
}

impl Domain for Case<'_> {
    type Value = Value;

    fn constant(&mut self, id: ConstId) -> Option<Value> {
        let known = single_field_constant(self.program, self.program.constant(id));
        match known.view() {
            ConstantView::Natural(number) => Some(Value::Number(Number {
                at: number.try_u64().ok()?,
                moves: false,
            })),
            _ => self.case(known.constructor()),
        }
    }

    fn construct(&mut self, ctor: CtorId, fields: Vec<Value>) -> Option<Value> {
        match fields.as_slice() {
            [] => self.case(ctor),
            [field] => single_field(self.program, self.program.ctor(ctor).owner).map(|_| *field),
            _ => None,
        }
    }

    fn call(&mut self, callee: FnId, args: Vec<Value>, _: usize) -> Option<Call<Value>> {
        let [Value::Number(left), Value::Number(right)] = *args.as_slice() else {
            return None;
        };
        let (holds, yes, no) = match self.recognised.operation(callee)? {
            Operation::LessThan { yes, no } => {
                let less = left.at < right.at;
                if left.moves != right.moves {
                    self.varies |= if left.moves { less } else { !less };
                }
                (less, yes, no)
            }
            Operation::Equals { yes, no } => (self.equal(left, right), yes, no),
            _ => return None,
        };
        Some(Call::Return(Value::Case(if holds { yes } else { no })))
    }

    fn branch(&mut self, on: &Value, arms: &[Arm]) -> Option<Branch<Value>> {
        let owner = self.program.ctor(arms.first()?.ctor).owner;
        if let [only] = arms {
            single_field(self.program, owner)?;
            return Some(Branch::Take(only.ctor, vec![*on]));
        }
        let number = match *on {
            Value::Case(ctor) => return Some(Branch::Take(ctor, vec![])),
            Value::Number(number) => number,
        };
        let TypeShape::Natural { empty, push, .. } = type_shape(self.program, owner) else {
            return None;
        };
        if self.equal(
            number,
            Number {
                at: 0,
                moves: false,
            },
        ) {
            Some(Branch::Take(empty, vec![]))
        } else {
            let pred = Number {
                at: number.at - 1,
                ..number
            };
            Some(Branch::Take(push, vec![Value::Number(pred)]))
        }
    }
}

#[test]
fn a_change_beyond_the_last_word_still_counts() {
    let mut l = crate::fixture::Library::new();
    let limit = l.number(u64::MAX);
    let p = &mut l.program;
    let ty = p.declare_type("Tag");
    p.define_type(
        ty,
        &["A", "B", "C", "D", "E", "F", "G", "H"].map(|name| crate::constructor(name, &[])),
    );
    let [a, b] = [0, 1].map(|i| p.ctor_at(ty, i));
    let at = p.declare("at", &[l.nat], ty);
    p.define(at, |build, args| {
        let max = build.known(limit);
        let beyond = build.call(l.less_than, &[max, args[0]]);
        build.match_(beyond, l.bool_, |build, ctor, _| {
            build.con(if ctor == l.true_ { b } else { a }, &[])
        })
    });
    p.set_entry(at);
    assert_eq!(p.recognised().tag_conversion(at), None);
}
