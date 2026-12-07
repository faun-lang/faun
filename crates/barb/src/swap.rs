//! Taking an element out of a list and leaving another is a read and a
//! replacement.
//!
//! ```text
//! swap(list, index, value) = match list
//!   nil => (value, nil)
//!   cons(head, tail) => match index
//!     zero => (head, cons(value, tail))
//!     succ(fewer) =>
//!       (found, rest) = swap(tail, fewer, value)
//!       (found, cons(head, rest))
//! ```
//!
//! uses each element once, so a program may write it over open files and
//! other values it may not copy. Once that is checked the list can be read
//! twice, so it is written here with the operations that walk nothing:
//!
//! ```text
//! swap(list, index, value) = match drop(list, index)
//!   nil => (value, list)
//!   cons(found, _) => (found, replace(list, index, value))
//! ```
//!
//! Nothing is recognized by name, as for the operations themselves.

use super::inplace::Operations;
use super::sequence::{SequenceConstructors, sequence};
use super::walk::{split_arms, top_match};
use super::{
    Arm, Atom, Body, CtorId, Expr, ExprId, FnId, Local, Program, TypeId, TypeShape, type_shape,
};

pub(crate) fn swaps(program: &mut Program) {
    let found: Vec<_> = (0..program.functions().len())
        .map(FnId::at)
        .filter_map(|id| Some((id, Swap::of(program, id)?)))
        .collect();
    let recognised = program.recognised().clone();
    for (id, swap) in found {
        if let Some(operations) = Operations::for_list(program, &recognised, swap.list)
            && operations.count == program.params(id)[1]
        {
            swap.write(program, id, operations);
        }
    }
}

struct Swap {
    list: TypeId,
    shape: SequenceConstructors,
    pair: CtorId,
    /// Which field of the pair is the list.
    rest: usize,
}

impl Swap {
    fn of(program: &Program, id: FnId) -> Option<Self> {
        let &[list, count, value] = program.params(id) else {
            return None;
        };
        let shape = sequence(program, list)?;
        let TypeShape::Product { constructor: pair } =
            type_shape(program, program.function(id).result)
        else {
            return None;
        };
        let rest = match *program.fields(pair) {
            [first, second] if [first, second] == [value, list] => 1,
            [first, second] if [first, second] == [list, value] => 0,
            _ => return None,
        };
        let swap = Self {
            list,
            shape,
            pair,
            rest,
        };
        let body = program.function(id).body()?;
        swap.walks(program, id, body, count).then_some(swap)
    }

    /// Whether `body` is the walk above. The parameters are its locals
    /// nought to two, and each arm's fields and bindings the next.
    fn walks(&self, program: &Program, id: FnId, body: Body, count: TypeId) -> bool {
        const VALUE: usize = 2;
        let TypeShape::Natural {
            empty: zero,
            push: succ,
            ..
        } = type_shape(program, count)
        else {
            return false;
        };
        let Some(top) = top_match(program, body).filter(|top| top.subject == 0) else {
            return false;
        };
        let Some([nil, cons]) = split_arms(program, top.arms, self.shape.empty, self.shape.push)
        else {
            return false;
        };
        let recursive = self.shape.recursive;
        let (head, tail) = (4 - recursive, 3 + recursive);
        let Some([done, step]) = top_match(program, cons.body)
            .filter(|index| index.subject == 1)
            .and_then(|index| split_arms(program, index.arms, zero, succ))
        else {
            return false;
        };
        self.leaves_empty(program, nil, VALUE)
            && self.pairs(program, done, 5, head, |pushed| {
                self.pushes(program, pushed, VALUE, tail)
            })
            && self.steps(program, id, step, [head, tail, VALUE])
    }

    /// Whether an arm is the value passed and an empty list.
    fn leaves_empty(&self, program: &Program, arm: Arm, value: usize) -> bool {
        let is_empty = |expr: ExprId| match program.expr(expr) {
            Expr::Con(ctor, _) => ctor == self.shape.empty,
            Expr::Static(known) => program.constant(known).constructor() == self.shape.empty,
            _ => false,
        };
        let same = arm.body.bindings.is_empty() && self.is_pair(program, arm.body.tail, value, 0);
        same || self.pairs(program, arm, 3, value, is_empty)
    }

    /// Whether the last arm swaps in the tail and puts the head back.
    fn steps(
        &self,
        program: &Program,
        id: FnId,
        arm: Arm,
        [head, tail, value]: [usize; 3],
    ) -> bool {
        let &[again] = program.bindings(arm.body.bindings) else {
            return false;
        };
        let swaps = matches!(
            program.expr(again),
            Expr::Call(callee, args)
                if callee == id && program.atoms(args) == [tail, 5, value].map(local)
        );
        let Expr::Match(subject, arms) = program.expr(arm.body.tail) else {
            return false;
        };
        let &[apart] = program.arms(arms) else {
            return false;
        };
        let (found, rest) = (8 - self.rest, 7 + self.rest);
        swaps
            && subject == local(6)
            && self.pairs(program, apart, 9, found, |pushed| {
                self.pushes(program, pushed, head, rest)
            })
    }

    /// Whether an arm binds a list at `level` and is the pair of `first` and
    /// it.
    fn pairs(
        &self,
        program: &Program,
        arm: Arm,
        level: usize,
        first: usize,
        list: impl Fn(ExprId) -> bool,
    ) -> bool {
        matches!(*program.bindings(arm.body.bindings), [bound] if list(bound))
            && self.is_pair(program, arm.body.tail, first, level)
    }

    fn is_pair(&self, program: &Program, expr: ExprId, first: usize, list: usize) -> bool {
        builds(program, expr, self.pair, self.rest, first, list)
    }

    fn pushes(&self, program: &Program, expr: ExprId, head: usize, tail: usize) -> bool {
        builds(
            program,
            expr,
            self.shape.push,
            self.shape.recursive,
            head,
            tail,
        )
    }

    fn write(&self, program: &mut Program, id: FnId, operations: Operations) {
        program.define(id, |b, args| {
            let (whole, index, value) = (args[0], args[1], args[2]);
            let pair = |b: &mut super::Builder, first, list| {
                let fields = if self.rest == 0 {
                    [list, first]
                } else {
                    [first, list]
                };
                b.con(self.pair, &fields)
            };
            let from = b.call(operations.drop, &[whole, index]);
            b.match_(from, self.list, |b, ctor, fields| {
                if ctor == self.shape.empty {
                    return pair(b, value, whole);
                }
                let written = b.call(operations.replace, &[whole, index, value]);
                pair(b, fields[1 - self.shape.recursive], written)
            })
        });
    }
}

fn local(at: usize) -> Atom {
    Atom(Local::at(at))
}

/// Whether `expr` is `ctor` of two locals, `list` its field `place`.
fn builds(
    program: &Program,
    expr: ExprId,
    ctor: CtorId,
    place: usize,
    first: usize,
    list: usize,
) -> bool {
    let mut expected = [first, list].map(local);
    if place == 0 {
        expected.reverse();
    }
    matches!(program.expr(expr), Expr::Con(built, fields) if built == ctor && program.atoms(fields) == expected)
}
