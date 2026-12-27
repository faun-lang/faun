//! Partially evaluate one step of a function on symbolic lists.
//!
//! A repeat returns its accumulator at zero. At a successor it passes the
//! same element, the predecessor and one extra cell to itself. Lowering
//! can fill a buffer with copies of that element.
//!
//! A comparison can skip equal first elements if it just calls itself on
//! both tails. Equality and byte order do this. Lowering can then
//! find the common prefix with a block comparison and call the function on what
//! is left. The result is the same, because elements with identical bytes are
//! equal and the function would have skipped them too.
//!
//! Evaluate each case on fresh symbols. Stop at a recursive call and check
//! its arguments. A second call, even one with an unused result, rules out
//! the shortcut. Only comparisons may use recognized arithmetic.

use super::recognised::Recognised;
use std::cmp::Ordering;
use std::collections::HashMap;

use super::ConstId;
use super::facts::Operation;
use super::model::{Arm, Body, CtorId, FnId};
use super::partial::{self, Branch, Call, Domain};
use super::program::Program;
use super::sequence::{self, SequenceConstructors as Sequence};
use super::{TypeShape, type_shape};

/// The value that a repeating function puts in front of its sequence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Repeated {
    /// The first parameter.
    Parameter,
    /// The same known value in every round.
    Constant(ConstId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Walk {
    Prefix(Option<SequenceEquality>),
    Repeat(Repeated),
}

/// The result for equal sequences, and the results if the left one ends first,
/// the right one ends first, the left element is less, or it is greater.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SequenceEquality {
    pub equal: CtorId,
    pub different: [CtorId; 4],
}

pub(super) fn analyze(program: &Program, recognised: &Recognised) -> Vec<Option<Walk>> {
    program
        .function_ids()
        .map(|id| {
            let body = program.function(id).body()?;
            match *program.params(id) {
                [left, right] if left == right => {
                    let shape = sequence::sequence(program, left)?;
                    let proof = Proof::new(program, id, Some(recognised));
                    let element = program.fields(shape.push)[1 - shape.recursive];
                    let Value::Recursed =
                        proof
                            .clone()
                            .run(body, shape, Pair::Heads(Ordering::Equal))?
                    else {
                        return None;
                    };
                    let results = has_natural_elements(program, element)
                        .then(|| equality(&proof, body, shape))
                        .flatten();
                    Some(Walk::Prefix(results))
                }
                [element, count, list] if program.function(id).result == list => {
                    let shape = sequence::sequence(program, list)?;
                    if program.fields(shape.push)[1 - shape.recursive] != element {
                        return None;
                    }
                    let (zero, succ) = super::arithmetic::natural(program, count)?;
                    Proof::new(program, id, None)
                        .repeat(body, shape, zero, succ)
                        .map(Walk::Repeat)
                }
                _ => None,
            }
        })
        .collect()
}

fn has_natural_elements(program: &Program, mut element: super::TypeId) -> bool {
    for _ in 0..program.types().len() {
        match type_shape(program, element) {
            TypeShape::Wrapper { field, .. } => element = field,
            TypeShape::Natural { .. } => return true,
            _ => return false,
        }
    }
    false
}

fn equality(proof: &Proof<'_>, body: Body, shape: Sequence) -> Option<SequenceEquality> {
    let eval = |pair| proof.clone().run(body, shape, pair)?.tag(proof.program);
    let equal = eval(Pair::Empty)?;
    let different = [
        eval(Pair::LeftEmpty)?,
        eval(Pair::RightEmpty)?,
        eval(Pair::Heads(Ordering::Less))?,
        eval(Pair::Heads(Ordering::Greater))?,
    ];
    (!different.contains(&equal)).then_some(SequenceEquality { equal, different })
}

#[derive(Clone, Copy)]
enum Pair {
    Empty,
    LeftEmpty,
    RightEmpty,
    Heads(Ordering),
}

/// Store fields separately. Copying a symbol never copies the tree it names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Value {
    Opaque(u32),
    Tag(CtorId),
    Constant(ConstId),
    Recursed,
}

impl Value {
    fn tag(self, program: &Program) -> Option<CtorId> {
        match self {
            Self::Tag(ctor) => Some(ctor),
            Self::Constant(id) => {
                let ctor = program.constant(id).constructor();
                program.fields(ctor).is_empty().then_some(ctor)
            }
            _ => None,
        }
    }
}

#[derive(Clone)]
struct Proof<'a> {
    program: &'a Program,
    id: FnId,
    recognised: Option<&'a Recognised>,
    /// The constructor and fields of each value we built or took apart.
    known: HashMap<Value, (CtorId, Vec<Value>)>,
    /// The result of each operation by its operands. The same operation on the
    /// same values returns the same symbol.
    applied: HashMap<(FnId, Vec<Value>), Value>,
    symbols: u32,
    again: Option<Vec<Value>>,
    heads: Option<ComparedHeads>,
}

#[derive(Clone, Copy)]
struct ComparedHeads {
    left: Value,
    right: Value,
    order: Ordering,
}

impl Proof<'_> {
    fn repeat(
        mut self,
        body: Body,
        shape: Sequence,
        zero: CtorId,
        succ: CtorId,
    ) -> Option<Repeated> {
        let element = self.fresh();
        let list = self.fresh();
        let mut base = self.clone();
        let args = vec![element, Value::Tag(zero), list];
        if base.evaluate(body, args)? != list || base.again.is_some() {
            return None;
        }
        let count = self.fresh();
        let less = self.fresh();
        self.known.insert(count, (succ, vec![less]));
        let Value::Recursed = self.evaluate(body, vec![element, count, list])? else {
            return None;
        };
        let &[same, next, pushed] = self.again.as_deref()? else {
            return None;
        };
        let (ctor, fields) = self.known.get(&pushed)?;
        if same != element || next != less || *ctor != shape.push || fields[shape.recursive] != list
        {
            return None;
        }
        match fields[1 - shape.recursive] {
            value if value == element => Some(Repeated::Parameter),
            Value::Constant(id) => Some(Repeated::Constant(id)),
            _ => None,
        }
    }

    fn run(mut self, body: Body, shape: Sequence, pair: Pair) -> Option<Value> {
        let [left, right, head] = [self.fresh(), self.fresh(), self.fresh()];
        let other = match pair {
            Pair::Heads(order) if order != Ordering::Equal => {
                let right = self.fresh();
                self.heads = Some(ComparedHeads {
                    left: head,
                    right,
                    order,
                });
                right
            }
            _ => head,
        };
        let rests = [self.fresh(), self.fresh()];
        self.sequence(
            left,
            head,
            rests[0],
            shape,
            matches!(pair, Pair::Empty | Pair::LeftEmpty),
        );
        self.sequence(
            right,
            other,
            rests[1],
            shape,
            matches!(pair, Pair::Empty | Pair::RightEmpty),
        );
        let result = self.evaluate(body, vec![left, right])?;
        match (result, self.again) {
            (Value::Recursed, Some(args)) if args == rests => Some(result),
            (_, None) => Some(result),
            _ => None,
        }
    }

    fn sequence(
        &mut self,
        sequence: Value,
        head: Value,
        rest: Value,
        shape: Sequence,
        is_empty: bool,
    ) {
        let value = if is_empty {
            (shape.empty, Vec::new())
        } else {
            let mut fields = vec![head; 2];
            fields[shape.recursive] = rest;
            (shape.push, fields)
        };
        self.known.insert(sequence, value);
    }

    const fn fresh(&mut self) -> Value {
        self.symbols += 1;
        Value::Opaque(self.symbols)
    }

    fn evaluate(&mut self, body: Body, args: Vec<Value>) -> Option<Value> {
        partial::run(self.program, self, body, args, 256, 0)
    }

    /// Returns the constructor and fields of an opaque value. If no match has
    /// destructured it before, this only works for a type with one constructor,
    /// whose fields get new symbols.
    fn taken_apart(&mut self, symbol: Value, arms: &[Arm]) -> Option<(CtorId, Vec<Value>)> {
        if let Some(known) = self.known.get(&symbol) {
            return Some(known.clone());
        }
        let &[arm] = arms else {
            return None;
        };
        let count = self.program.fields(arm.ctor).len();
        let fields: Vec<_> = (0..count).map(|_| self.fresh()).collect();
        if let [field] = fields.as_slice()
            && matches!(
                type_shape(self.program, self.program.ctor(arm.ctor).owner),
                TypeShape::Wrapper { .. }
            )
            && let Some(heads) = &mut self.heads
        {
            if heads.left == symbol {
                heads.left = *field;
            } else if heads.right == symbol {
                heads.right = *field;
            }
        }
        self.known.insert(symbol, (arm.ctor, fields.clone()));
        Some((arm.ctor, fields))
    }

    fn compared(&self, args: &[Value]) -> Option<Ordering> {
        let [left, right] = args else { return None };
        if left == right {
            return Some(Ordering::Equal);
        }
        let heads = self.heads?;
        if (*left, *right) == (heads.left, heads.right) {
            Some(heads.order)
        } else if (*left, *right) == (heads.right, heads.left) {
            Some(heads.order.reverse())
        } else {
            None
        }
    }
}

impl<'a> Proof<'a> {
    fn new(program: &'a Program, id: FnId, recognised: Option<&'a Recognised>) -> Self {
        Self {
            program,
            id,
            recognised,
            known: HashMap::new(),
            applied: HashMap::new(),
            symbols: 0,
            again: None,
            heads: None,
        }
    }
}

impl Domain for Proof<'_> {
    type Value = Value;

    fn constant(&mut self, id: ConstId) -> Option<Value> {
        Some(Value::Constant(id))
    }

    fn construct(&mut self, ctor: CtorId, fields: Vec<Value>) -> Option<Value> {
        if fields.is_empty() {
            return Some(Value::Tag(ctor));
        }
        let value = self.fresh();
        self.known.insert(value, (ctor, fields));
        Some(value)
    }

    fn branch(&mut self, value: &Value, arms: &[Arm]) -> Option<Branch<Value>> {
        if let Some(tag) = value.tag(self.program) {
            return Some(Branch::Take(tag, vec![]));
        }
        if *value == Value::Recursed {
            return None;
        }
        let (ctor, fields) = self.taken_apart(*value, arms)?;
        Some(Branch::Take(ctor, fields))
    }

    fn call(&mut self, callee: FnId, args: Vec<Value>, _: usize) -> Option<Call<Value>> {
        if callee == self.id {
            return self
                .again
                .replace(args)
                .is_none()
                .then_some(Call::Return(Value::Recursed));
        }
        let operation = self.recognised?.operation(callee)?;
        if args.contains(&Value::Recursed) {
            return None;
        }
        if let Some(order) = self.compared(&args) {
            let decided = match operation {
                Operation::Equals { yes, no } => {
                    Some(if order == Ordering::Equal { yes } else { no })
                }
                Operation::LessThan { yes, no } => {
                    Some(if order == Ordering::Less { yes } else { no })
                }
                _ => None,
            };
            if let Some(ctor) = decided {
                return Some(Call::Return(Value::Tag(ctor)));
            }
        }
        let fresh = self.fresh();
        let symbol = *self.applied.entry((callee, args)).or_insert(fresh);
        Some(Call::Return(symbol))
    }
}
