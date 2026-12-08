//! Recognize an enumeration turned into numbers, or numbers into one, where
//! each constructor stands for its own place among them.
//!
//! An enumeration is held as that place, so a definition answering it case
//! by case, `index(A1) -> 0`, `index(B1) -> 1` and so on, works out what it
//! was passed. So does one going back, `at(0) -> A1`, `at(1) -> B1`, but for
//! the numbers past those it names, which all go to one constructor.
//!
//! What a definition answers is read by running its body on each case. For a
//! number, what is run on one holds up to the next it is compared with, so
//! the last run says what becomes of every number past it. Nothing is
//! recognized by its name.

use num_traits::ToPrimitive;

use super::{
    Atom, Body, ConstantView, CtorId, Expr, ExprId, FnId, Operation, Program, TypeShape,
    single_field, single_field_constant, type_shape,
};

/// What a definition computes from the places of the constructors passed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TagConversion {
    /// The place of the constructor passed, counted from zero.
    Number,
    /// The constructor at the place passed, below `named`, and the one at
    /// `past` from there on.
    Constructor { named: u32, past: u32 },
    /// The natural passed, as the same number of another natural type.
    Natural,
    /// `yes` where the two passed are the same constructor, and `no`
    /// otherwise.
    Same { yes: CtorId, no: CtorId },
}

/// An enumeration of fewer constructors is better matched where it is read,
/// which shows what is known of each case.
const FEWEST: usize = 8;

/// The most expressions read of a definition for one case.
const WORK: usize = 1024;

pub(super) fn recognize(
    program: &Program,
    operations: &[Option<Operation>],
) -> Vec<Option<TagConversion>> {
    (0..program.functions().len())
        .map(|at| {
            let id = FnId::at(at);
            if operations[at].is_some() {
                return None;
            }
            let to = program.function(id).result;
            let body = program.function(id).body()?;
            if super::arithmetic::is_conversion(program, id, operations) {
                return Some(TagConversion::Natural);
            }
            let enumerates = |ty| {
                matches!(type_shape(program, ty), TypeShape::Enumeration)
                    && program.ctors(ty).len() >= FEWEST
            };
            let from = match *program.params(id) {
                [from] => from,
                [left, right] if left == right => {
                    return same(program, operations, left, body);
                }
                _ => return None,
            };
            if enumerates(from) {
                numbers(program, operations, from, body)
            } else if enumerates(to) && counts(program, from) {
                constructors(program, operations, to, body)
            } else {
                None
            }
        })
        .collect()
}

/// Whether `ty` is a natural, or wraps one.
fn counts(program: &Program, mut ty: super::TypeId) -> bool {
    while let Some(single) = single_field(program, ty) {
        ty = single.field;
    }
    matches!(type_shape(program, ty), TypeShape::Natural { .. })
}

fn numbers(
    program: &Program,
    operations: &[Option<Operation>],
    from: super::TypeId,
    body: Body,
) -> Option<TagConversion> {
    for tag in 0..u32::try_from(program.ctors(from).len()).ok()? {
        let mut case = Case::of(program, operations);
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

/// A comparison of fewer constructors is left as its matches.
const FEWEST_COMPARED: usize = 3;

fn same(
    program: &Program,
    operations: &[Option<Operation>],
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
        match Case::of(program, operations).body(body, passed.to_vec())? {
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
    operations: &[Option<Operation>],
    to: super::TypeId,
    body: Body,
) -> Option<TagConversion> {
    for number in 0..=u32::try_from(program.ctors(to).len()).ok()? {
        let mut case = Case::of(program, operations);
        let passed = Number {
            at: u64::from(number),
            moves: true,
        };
        let Value::Case(ctor) = case.body(body, vec![Value::Number(passed)])? else {
            return None;
        };
        let tag = program.tag(ctor);
        if case.end.is_none() {
            // The last may stand for its own place as well as all past it.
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

/// A number, and whether it is the one passed less some amount, and so goes
/// up as that does.
#[derive(Clone, Copy)]
struct Number {
    at: u64,
    moves: bool,
}

/// One run of a body. `end` is how many steps up the number passed takes
/// before something in the run comes out another way, where it ever does.
struct Case<'a> {
    program: &'a Program,
    operations: &'a [Option<Operation>],
    end: Option<u64>,
    work: usize,
}

impl<'a> Case<'a> {
    const fn of(program: &'a Program, operations: &'a [Option<Operation>]) -> Self {
        Self {
            program,
            operations,
            end: None,
            work: WORK,
        }
    }

    fn body(&mut self, body: Body, mut scope: Vec<Value>) -> Option<Value> {
        for &binding in self.program.bindings(body.bindings) {
            let value = self.expr(binding, &scope)?;
            scope.push(value);
        }
        self.expr(body.tail, &scope)
    }

    fn expr(&mut self, id: ExprId, scope: &[Value]) -> Option<Value> {
        self.work = self.work.checked_sub(1)?;
        let program = self.program;
        let read = |atom: Atom| scope[atom.0.index()];
        match program.expr(id) {
            Expr::Atom(atom) => Some(read(atom)),
            Expr::Static(known) => {
                let known = single_field_constant(program, program.constant(known));
                match known.view() {
                    ConstantView::Natural(number) => Some(Value::Number(Number {
                        at: number.to_biguint().to_u64()?,
                        moves: false,
                    })),
                    _ => self.case(known.constructor()),
                }
            }
            Expr::Con(ctor, fields) => match *program.atoms(fields) {
                [] => self.case(ctor),
                [field] => single_field(program, program.ctor(ctor).owner).map(|_| read(field)),
                _ => None,
            },
            Expr::Call(callee, args) => {
                let &[left, right] = program.atoms(args) else {
                    return None;
                };
                let (Value::Number(left), Value::Number(right)) = (read(left), read(right)) else {
                    return None;
                };
                let (holds, yes, no) = match self.operations[callee.index()]? {
                    Operation::LessThan { yes, no } => (self.less(left, right), yes, no),
                    Operation::Equals { yes, no } => (self.equal(left, right), yes, no),
                    _ => return None,
                };
                Some(Value::Case(if holds { yes } else { no }))
            }
            Expr::Match(on, arms) => self.arm(read(on), program.arms(arms), scope),
        }
    }

    /// A constructor holding nothing, or zero.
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

    fn arm(&mut self, on: Value, arms: &[super::Arm], scope: &[Value]) -> Option<Value> {
        let mut scope = scope.to_vec();
        if let [only] = arms {
            single_field(self.program, self.program.ctor(only.ctor).owner)?;
            scope.push(on);
            return self.body(only.body, scope);
        }
        let taken = match on {
            Value::Case(ctor) => ctor,
            Value::Number(number) => {
                let owner = self.program.ctor(arms.first()?.ctor).owner;
                let TypeShape::Natural { empty, push, .. } = type_shape(self.program, owner) else {
                    return None;
                };
                let zero = Number {
                    at: 0,
                    moves: false,
                };
                if self.equal(number, zero) {
                    empty
                } else {
                    scope.push(Value::Number(Number {
                        at: number.at - 1,
                        ..number
                    }));
                    push
                }
            }
        };
        let arm = arms.iter().find(|arm| arm.ctor == taken)?;
        self.body(arm.body, scope)
    }

    /// Whether `left` is below `right`, noting when that changes.
    fn less(&mut self, left: Number, right: Number) -> bool {
        let less = left.at < right.at;
        match (left.moves, right.moves) {
            (true, false) if less => self.changes_in(right.at - left.at),
            (false, true) if !less => self.changes_in(left.at - right.at + 1),
            _ => {}
        }
        less
    }

    fn equal(&mut self, left: Number, right: Number) -> bool {
        let equal = left.at == right.at;
        if left.moves != right.moves {
            let (moving, still) = if left.moves {
                (left, right)
            } else {
                (right, left)
            };
            if equal {
                self.changes_in(1);
            } else if moving.at < still.at {
                self.changes_in(still.at - moving.at);
            }
        }
        equal
    }

    fn changes_in(&mut self, steps: u64) {
        self.end = Some(self.end.map_or(steps, |end| end.min(steps)));
    }
}
