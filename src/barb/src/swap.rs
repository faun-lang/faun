//! Rewrites a recursive replacement in a list to use the list operations.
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
//! `swap` returns the element at `index` and the list with `value` in its
//! place. The library's `List.replace` is written this way. It uses each
//! element once, so it also works for values that a program may not copy, such
//! as open files.
//!
//! That rule applies only to source code. Barb may read the list twice, so this
//! pass writes the definition without a loop:
//!
//! ```text
//! found = match drop(list, index)
//!   nil => value
//!   cons(head, _) => head
//! (found, replace(list, index, value))
//! ```
//!
//! The definition is recognized by its body, so its name doesn't matter.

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
    /// The position of the list in the pair.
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

    /// Returns whether `body` is the recursive `swap` above. Locals 0 to 2 are
    /// the parameters. The fields and bindings of each arm come next.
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

    /// Returns whether an arm returns the pair of `value` and an empty list.
    fn leaves_empty(&self, program: &Program, arm: Arm, value: usize) -> bool {
        let is_empty = |expr: ExprId| program.constructor_of(expr) == Some(self.shape.empty);
        let same = arm.body.bindings.is_empty() && self.is_pair(program, arm.body.tail, value, 0);
        same || self.pairs(program, arm, 3, value, is_empty)
    }

    /// Returns whether an arm swaps in the tail and puts the head back in
    /// front.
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

    /// Returns whether an arm binds a list at `level` that `list` accepts, and
    /// returns the pair of `first` and that list.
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
            let from = b.call(operations.drop, &[whole, index]);
            let found = b.match_(from, self.list, |_, ctor, fields| {
                if ctor == self.shape.empty {
                    value
                } else {
                    fields[1 - self.shape.recursive]
                }
            });
            // If the index is out of bounds, `replace` returns the list
            // unchanged. Calling it outside the match lets a later pass see
            // that the list is overwritten.
            let written = b.call(operations.replace, &[whole, index, value]);
            let mut fields = [found, written];
            if self.rest == 0 {
                fields.reverse();
            }
            b.con(self.pair, &fields)
        });
    }
}

fn local(at: usize) -> Atom {
    Atom(Local::at(at))
}

/// Returns whether `expr` constructs `ctor` from the locals `first` and `list`,
/// with `list` as field `place`.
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
