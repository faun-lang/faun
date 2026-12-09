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

use std::collections::HashMap;

use super::facts::Operation;
use super::model::{Atom, Body, CtorId, Expr, ExprId, FnId};
use super::program::Program;
use super::{TypeShape, type_shape};
use crate::constant::ConstantView;

/// For each function, whether it passes over its two sequences' common
/// first elements.
pub(super) fn analyze(program: &Program, operations: &[Option<Operation>]) -> Vec<bool> {
    (0..program.functions().len())
        .map(|at| skips_common_prefix(program, FnId::at(at), operations))
        .collect()
}

fn skips_common_prefix(program: &Program, id: FnId, operations: &[Option<Operation>]) -> bool {
    let function = program.function(id);
    let (Some(body), &[left, right]) = (function.body(), program.params(id)) else {
        return false;
    };
    let TypeShape::Sequence {
        push, recursive, ..
    } = type_shape(program, left)
    else {
        return false;
    };
    if left != right {
        return false;
    }
    let mut proof = Proof {
        program,
        id,
        operations,
        locals: Vec::new(),
        known: HashMap::new(),
        applied: HashMap::new(),
        symbols: 0,
        rests: [Symbol(0); 2],
    };
    let [left, right, head] = [proof.fresh(), proof.fresh(), proof.fresh()];
    proof.rests = [proof.fresh(), proof.fresh()];
    for (sequence, rest) in [left, right].into_iter().zip(proof.rests) {
        let mut fields = vec![Value::Opaque(head); 2];
        fields[recursive] = Value::Opaque(rest);
        proof.known.insert(sequence, (push, fields));
    }
    proof.locals = vec![Value::Opaque(left), Value::Opaque(right)];
    matches!(proof.body(body), Some(Value::Recursed))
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
}

impl Proof<'_> {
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
        let same = matches!(&args[..], [a, b] if a == b);
        match operation {
            Operation::Equals { yes, .. } if same => Some(Value::Built(yes, Vec::new())),
            Operation::LessThan { no, .. } if same => Some(Value::Built(no, Vec::new())),
            _ => {
                let fresh = self.fresh();
                let symbol = *self.applied.entry((callee, args)).or_insert(fresh);
                Some(Value::Opaque(symbol))
            }
        }
    }
}
