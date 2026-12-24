//! Functions of two sequences that pass over their common first elements:
//! where both are nonempty and their first elements are the same value, the
//! body is the call on both rests and nothing else. Equality and byte order
//! are of this kind. Lowering drops the common prefix of the two sequences
//! found as a block comparison before the body runs, which gives the same
//! result: an element pair the comparison passes over has identical bytes,
//! so identical values, and the body would have passed over it too.
//!
//! The proof evaluates the body once on symbols, assuming the two first
//! elements are one value. It follows only matches whose constructor is
//! known and calls to recognized operations, so a skipped round can have
//! had no effect and cannot have failed to finish.

use std::cmp::Ordering;
use std::collections::HashMap;

use super::facts::Operation;
use super::model::{Atom, Body, CtorId, Expr, ExprId, FnId};
use super::program::Program;
use super::{TypeShape, type_shape};
use crate::constant::ConstantView;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Prefix {
    pub(super) skips: bool,
    pub(super) equality: Option<SequenceEquality>,
}

/// The result for equal sequences and those for the four ways to differ.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SequenceEquality {
    pub equal: CtorId,
    pub different: [CtorId; 4],
}

/// For each function, whether it passes over its two sequences' common
/// first elements.
pub(super) fn analyze(program: &Program, operations: &[Option<Operation>]) -> Vec<Prefix> {
    (0..program.functions().len())
        .map(|at| prefix(program, FnId::at(at), operations))
        .collect()
}

fn prefix(program: &Program, id: FnId, operations: &[Option<Operation>]) -> Prefix {
    let function = program.function(id);
    let (Some(body), &[left, right]) = (function.body(), program.params(id)) else {
        return Prefix::default();
    };
    let TypeShape::Sequence {
        empty,
        push,
        recursive,
        element,
    } = type_shape(program, left)
    else {
        return Prefix::default();
    };
    if left != right {
        return Prefix::default();
    }
    let shape = Sequence {
        empty,
        push,
        recursive,
    };
    let proof = Proof::new(program, id, operations);
    let skips = matches!(
        proof.clone().run(body, shape, Pair::Heads(Ordering::Equal)),
        Some(Value::Recursed)
    );
    let equality = if skips && has_natural_elements(program, element) {
        equality(&proof, body, shape)
    } else {
        None
    };
    Prefix { skips, equality }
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
    let eval = |pair| match proof.clone().run(body, shape, pair)? {
        Value::Built(ctor, fields) if fields.is_empty() => Some(ctor),
        _ => None,
    };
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
struct Sequence {
    empty: CtorId,
    push: CtorId,
    recursive: usize,
}

#[derive(Clone, Copy)]
enum Pair {
    Empty,
    LeftEmpty,
    RightEmpty,
    Heads(Ordering),
}

/// A value the body computes, as far as the proof knows it. Two opaque
/// values with one symbol are the same value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Value {
    Opaque(Symbol),
    Built(CtorId, Vec<Self>),
    /// What the call on both rests returns.
    Recursed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Symbol(u32);

#[derive(Clone)]
struct Proof<'a> {
    program: &'a Program,
    id: FnId,
    operations: &'a [Option<Operation>],
    locals: Vec<Value>,
    /// The constructor and fields of each opaque value a match took apart.
    known: HashMap<Symbol, (CtorId, Vec<Value>)>,
    /// What each operation returned for its operands, so that one operation
    /// of the same values is the same value.
    applied: HashMap<(FnId, Vec<Value>), Symbol>,
    symbols: u32,
    rests: [Symbol; 2],
    heads: Option<ComparedHeads>,
}

#[derive(Clone, Copy)]
struct ComparedHeads {
    left: Symbol,
    right: Symbol,
    order: Ordering,
}

impl Proof<'_> {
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
        self.rests = [self.fresh(), self.fresh()];
        self.sequence(
            left,
            head,
            self.rests[0],
            shape,
            matches!(pair, Pair::Empty | Pair::LeftEmpty),
        );
        self.sequence(
            right,
            other,
            self.rests[1],
            shape,
            matches!(pair, Pair::Empty | Pair::RightEmpty),
        );
        self.locals = vec![Value::Opaque(left), Value::Opaque(right)];
        self.body(body)
    }

    fn sequence(
        &mut self,
        sequence: Symbol,
        head: Symbol,
        rest: Symbol,
        shape: Sequence,
        is_empty: bool,
    ) {
        let value = if is_empty {
            (shape.empty, Vec::new())
        } else {
            let mut fields = vec![Value::Opaque(head); 2];
            fields[shape.recursive] = Value::Opaque(rest);
            (shape.push, fields)
        };
        self.known.insert(sequence, value);
    }

    const fn fresh(&mut self) -> Symbol {
        self.symbols += 1;
        Symbol(self.symbols)
    }

    fn body(&mut self, body: Body) -> Option<Value> {
        let depth = self.locals.len();
        for &binding in self.program.bindings(body.bindings) {
            let value = self.expr(binding)?;
            self.locals.push(value);
        }
        let value = self.expr(body.tail);
        self.locals.truncate(depth);
        value
    }

    fn local(&self, Atom(local): Atom) -> Value {
        self.locals[local.index()].clone()
    }

    fn expr(&mut self, id: ExprId) -> Option<Value> {
        match self.program.expr(id) {
            Expr::Atom(atom) => Some(self.local(atom)),
            Expr::Con(ctor, args) => {
                let fields = self.program.atoms(args).iter();
                Some(Value::Built(ctor, fields.map(|&a| self.local(a)).collect()))
            }
            Expr::Static(constant) => match self.program.constant(constant).view() {
                ConstantView::Constructor(view)
                    if self.program.fields(view.constructor()).is_empty() =>
                {
                    Some(Value::Built(view.constructor(), Vec::new()))
                }
                _ => Some(Value::Opaque(self.fresh())),
            },
            Expr::Call(callee, args) => {
                let args: Vec<_> = self
                    .program
                    .atoms(args)
                    .iter()
                    .map(|&a| self.local(a))
                    .collect();
                self.call(callee, args)
            }
            Expr::Match(subject, arms) => self.matched(subject, arms),
        }
    }

    fn matched(&mut self, subject: Atom, arms: super::model::Range) -> Option<Value> {
        let (ctor, fields) = match self.local(subject) {
            Value::Built(ctor, fields) => (ctor, fields),
            Value::Opaque(symbol) => self.taken_apart(symbol, arms)?,
            Value::Recursed => return None,
        };
        let arm = self
            .program
            .arms(arms)
            .iter()
            .find(|arm| arm.ctor == ctor)?;
        let depth = self.locals.len();
        self.locals.extend(fields);
        let value = self.body(arm.body);
        self.locals.truncate(depth);
        value
    }

    /// The constructor and fields of an opaque value: those a match took it
    /// apart into before, or, for a type of one constructor, fresh fields.
    fn taken_apart(
        &mut self,
        symbol: Symbol,
        arms: super::model::Range,
    ) -> Option<(CtorId, Vec<Value>)> {
        if let Some(known) = self.known.get(&symbol) {
            return Some(known.clone());
        }
        let &[arm] = self.program.arms(arms) else {
            return None;
        };
        let count = self.program.fields(arm.ctor).len();
        let fields: Vec<_> = (0..count).map(|_| Value::Opaque(self.fresh())).collect();
        if let [Value::Opaque(field)] = fields.as_slice()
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

    fn call(&mut self, callee: FnId, args: Vec<Value>) -> Option<Value> {
        if callee == self.id {
            let rests = self.rests.map(Value::Opaque);
            return (args == rests).then_some(Value::Recursed);
        }
        let operation = self.operations.get(callee.index()).copied().flatten()?;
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
                return Some(Value::Built(ctor, Vec::new()));
            }
        }
        let fresh = self.fresh();
        let symbol = *self.applied.entry((callee, args)).or_insert(fresh);
        Some(Value::Opaque(symbol))
    }

    fn compared(&self, args: &[Value]) -> Option<Ordering> {
        let [left, right] = args else { return None };
        if left == right {
            return Some(Ordering::Equal);
        }
        let (Value::Opaque(left), Value::Opaque(right)) = (left, right) else {
            return None;
        };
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
    fn new(program: &'a Program, id: FnId, operations: &'a [Option<Operation>]) -> Self {
        Self {
            program,
            id,
            operations,
            locals: Vec::new(),
            known: HashMap::new(),
            applied: HashMap::new(),
            symbols: 0,
            rests: [Symbol(0); 2],
            heads: None,
        }
    }
}
