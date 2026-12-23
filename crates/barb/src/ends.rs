//! Which definitions are seen to end, whatever they are passed.
//!
//! What is found out about a loop's result holds only if the loop ends
//! ([computation](../../../docs/language/computation.md)). Machine IR reads a
//! range in place of a result, so there a loop that nothing reads may still
//! decide what runs, and is left out only where it is seen to end. No pass
//! over Barb does so. One that did would have to ask the same.
//!
//! A definition ends where what it calls does, and where it calls itself
//! only with less to do. Some parameter then shrinks, to the rest of a list,
//! a lower number or a piece of a tree, or counts up to a bound that stays
//! the same. Where only some calls do that, no other call may undo it, and
//! the others have to end for a parameter of their own. Definitions that call
//! each other are not looked into. Where a loop does end but is not seen to,
//! the cost is the work of one that nothing reads.

use num_bigint::BigUint;

use super::facts::Recognised;
use super::{
    Arm, Atom, Body, ConstantView, CtorId, Expr, ExprId, FnId, Operation, Program, Range,
    SequenceOperation,
};

/// What of a definition is seen to end, whatever it is passed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Ends {
    pub(super) whole: bool,
    /// Its own recursion, where what else it calls ends.
    pub(super) recursion: bool,
}

/// By definition, given what each calls, and the rounds that makes.
pub(super) fn ends(
    program: &Program,
    recognised: &Recognised,
    calls: &[Vec<FnId>],
    rounds: &[Vec<FnId>],
) -> Vec<Ends> {
    let mut ends = vec![Ends::default(); calls.len()];
    // Each round comes after every round it calls into.
    for round in rounds {
        let &[id] = &round[..] else {
            continue;
        };
        let calls = &calls[id.index()];
        let recursion = recognised.is_recognised(id)
            || !calls.contains(&id)
            || descends(program, recognised, id);
        let mut others = calls.iter().filter(|&&callee| callee != id);
        let whole = recognised.is_recognised(id)
            || recursion && others.all(|callee| ends[callee.index()].whole);
        ends[id.index()] = Ends { whole, recursion };
    }
    ends
}

/// How a value compares with a parameter: a number by what it is, and any
/// other value by how many constructors it is built from.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Size {
    NoLarger,
    Smaller,
}

#[derive(Clone, Copy, Default)]
struct Known {
    /// The parameter it is no larger than.
    within: Option<(usize, Size)>,
    /// The parameter it is as long as.
    length_of: Option<usize>,
    /// Not zero, or not empty.
    some: bool,
    written: Option<ExprId>,
}

/// What a call passes for each parameter, first by how it shrinks and then by
/// how far it is below its bound.
type Passed = Vec<Option<Size>>;

struct Descent<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    id: FnId,
    /// Which parameters every call so far passes on as they are.
    constant: Vec<bool>,
    /// Which parameters every call so far passes on as long as they are.
    as_long: Vec<bool>,
    /// Each local that is no higher than another on this path.
    ordered: Vec<(Atom, Bound)>,
    calls: Vec<Passed>,
}

#[derive(Clone, Copy)]
enum Bound {
    Value(Atom),
    LengthOf(Atom),
}

fn descends(program: &Program, recognised: &Recognised, id: FnId) -> bool {
    let body = program.function(id).body().expect("it calls itself");
    let count = program.params(id).len();
    let mut descent = Descent {
        program,
        recognised,
        id,
        constant: vec![true; count],
        as_long: vec![true; count],
        ordered: Vec::new(),
        calls: Vec::new(),
    };
    // A later call can change what an earlier one was compared with.
    loop {
        let before = (descent.constant.clone(), descent.as_long.clone());
        descent.calls.clear();
        let own = (0..count).map(|at| Known {
            within: Some((at, Size::NoLarger)),
            length_of: Some(at),
            ..Known::default()
        });
        descent.body(body, &mut own.collect());
        if before == (descent.constant.clone(), descent.as_long.clone()) {
            break;
        }
    }
    let mut calls = descent.calls;
    while let Some(first) = calls.first() {
        let shrinking = (0..first.len()).find(|&at| {
            calls.iter().all(|call| call[at].is_some())
                && calls.iter().any(|call| call[at] == Some(Size::Smaller))
        });
        let Some(at) = shrinking else {
            return false;
        };
        calls.retain(|call| call[at] != Some(Size::Smaller));
    }
    true
}

impl Descent<'_> {
    /// The parameter that the result is no larger than.
    fn body(&mut self, body: Body, locals: &mut Vec<Known>) -> Option<(usize, Size)> {
        let outer = locals.len();
        for &binding in self.program.bindings(body.bindings) {
            let within = self.expression(binding, locals);
            locals.push(Known {
                within,
                length_of: self.length_of(binding, locals),
                written: Some(binding),
                ..Known::default()
            });
        }
        let within = self.expression(body.tail, locals);
        locals.truncate(outer);
        within
    }

    fn expression(&mut self, id: ExprId, locals: &mut Vec<Known>) -> Option<(usize, Size)> {
        match self.program.expr(id) {
            Expr::Atom(atom) => locals[atom.0.index()].within,
            Expr::Static(_) | Expr::Con(..) => None,
            Expr::Call(callee, args) if callee == self.id => {
                self.again(args, locals);
                None
            }
            Expr::Call(callee, args) => self.shrunk(callee, args, locals),
            Expr::Match(on, arms) => {
                let arms = self.program.arms(arms).iter();
                let results: Vec<_> = arms.map(|arm| self.arm(on, arm, locals)).collect();
                let first = results.first().copied().flatten()?;
                results.iter().try_fold(first, |(at, size), &other| {
                    let (other, smaller) = other.filter(|&(other, _)| other == at)?;
                    let size = if smaller == Size::Smaller {
                        size
                    } else {
                        smaller
                    };
                    Some((other, size))
                })
            }
        }
    }

    fn arm(&mut self, on: Atom, arm: &Arm, locals: &mut Vec<Known>) -> Option<(usize, Size)> {
        let (outer, ordered) = (locals.len(), self.ordered.len());
        let some = self.learned(on, arm.ctor, locals);
        let before = some.map(|at| std::mem::replace(&mut locals[at].some, true));
        let within = locals[on.0.index()].within;
        let field = Known {
            within: within.map(|(at, _)| (at, Size::Smaller)),
            ..Known::default()
        };
        locals.resize(outer + self.program.fields(arm.ctor).len(), field);
        let within = self.body(arm.body, locals);
        locals.truncate(outer);
        self.ordered.truncate(ordered);
        if let (Some(at), Some(before)) = (some, before) {
            locals[at].some = before;
        }
        within
    }

    /// Note a call of the definition by itself.
    fn again(&mut self, args: Range, locals: &[Known]) {
        let args = self.program.atoms(args);
        for (at, arg) in args.iter().enumerate() {
            self.constant[at] &= arg.0.index() == at;
            self.as_long[at] &= locals[arg.0.index()].length_of == Some(at);
        }
        let shrinks = args.iter().enumerate().map(|(at, arg)| {
            let (of, size) = locals[arg.0.index()].within?;
            (of == at).then_some(size)
        });
        let nears = args.iter().enumerate().map(|(at, &arg)| {
            if arg.0.index() == at {
                return Some(Size::NoLarger);
            }
            let own = Atom(super::Local::at(at));
            let bounded = self
                .ordered
                .iter()
                .any(|&(low, high)| low == own && self.is_constant(high, locals));
            (bounded && self.raises(arg, own, locals)).then_some(Size::Smaller)
        });
        self.calls.push(shrinks.chain(nears).collect());
    }

    /// The parameter that `id` is as long as.
    fn length_of(&self, id: ExprId, locals: &[Known]) -> Option<usize> {
        let list = match self.program.expr(id) {
            Expr::Atom(list) => list,
            Expr::Call(callee, args) if self.is(callee, SequenceOperation::Replace) => {
                self.program.atoms(args)[0]
            }
            _ => return None,
        };
        locals[list.0.index()].length_of
    }

    fn is(&self, callee: FnId, operation: SequenceOperation) -> bool {
        self.recognised.sequences[callee.index()] == Some(operation)
    }

    /// Whether `value` is `own` and more.
    fn raises(&self, value: Atom, own: Atom, locals: &[Known]) -> bool {
        let (callee, args) = match self.written(value, locals) {
            Some(Expr::Call(callee, args)) => (callee, args),
            // The number after `own`.
            Some(Expr::Con(_, args)) => return *self.program.atoms(args) == [own],
            _ => return false,
        };
        self.recognised.operations[callee.index()] == Some(Operation::Add)
            && matches!(*self.program.atoms(args), [first, second]
                if first == own && self.is_some(second, locals)
                    || second == own && self.is_some(first, locals))
    }

    /// Whether `bound` is the same in every call.
    fn is_constant(&self, bound: Bound, locals: &[Known]) -> bool {
        let value = match bound {
            Bound::Value(value) => value,
            Bound::LengthOf(list) => {
                let of = locals[list.0.index()].length_of;
                return of.is_some_and(|at| self.as_long[at]);
            }
        };
        if let Some(&constant) = self.constant.get(value.0.index()) {
            return constant;
        }
        match self.written(value, locals) {
            Some(Expr::Static(_)) => true,
            Some(Expr::Call(callee, args)) => {
                let args = self.program.atoms(args);
                let length = |&list: &Atom| self.is_constant(Bound::LengthOf(list), locals);
                self.is(callee, SequenceOperation::Length) && args.iter().all(length)
                    || self.recognised.is_recognised(callee)
                        && args
                            .iter()
                            .all(|&arg| self.is_constant(Bound::Value(arg), locals))
            }
            _ => false,
        }
    }

    /// The parameter that what a recognized call returns is no larger than.
    fn shrunk(&self, callee: FnId, args: Range, locals: &[Known]) -> Option<(usize, Size)> {
        let removes = match self.recognised.sequences[callee.index()] {
            Some(SequenceOperation::Drop) => true,
            Some(SequenceOperation::Take) => false,
            Some(_) => return None,
            None => match self.recognised.operations[callee.index()]? {
                Operation::Monus => true,
                Operation::Div => {
                    let by = self.natural(self.program.atoms(args)[1], locals);
                    by.is_some_and(|by| by > BigUint::from(1_u8))
                }
                Operation::Mod | Operation::And => false,
                _ => return None,
            },
        };
        let &[of, by] = self.program.atoms(args) else {
            return None;
        };
        let (at, size) = locals[of.0.index()].within?;
        let less = removes && locals[of.0.index()].some && self.is_some(by, locals);
        Some((at, if less { Size::Smaller } else { size }))
    }

    /// The local that is not zero or empty where a match on `on` takes
    /// `ctor`. What the match compared is ordered from here on.
    fn learned(&mut self, on: Atom, ctor: CtorId, locals: &[Known]) -> Option<usize> {
        let owner = self.program.ctor(ctor).owner;
        let steps = self.program.fields(ctor).contains(&owner);
        let Some(Expr::Call(callee, args)) = self.written(on, locals) else {
            return steps.then_some(on.0.index());
        };
        if steps {
            if self.is(callee, SequenceOperation::Drop) {
                let &[list, at] = self.program.atoms(args) else {
                    return None;
                };
                self.ordered.push((at, Bound::LengthOf(list)));
            }
            return Some(on.0.index());
        }
        let operation = self.recognised.operations[callee.index()]?;
        let &[first, second] = self.program.atoms(args) else {
            return None;
        };
        if let Operation::LessThan { yes, .. } = operation {
            let (low, high) = if ctor == yes {
                (first, second)
            } else {
                (second, first)
            };
            self.ordered.push((low, Bound::Value(high)));
        }
        let some = self.not_zero(operation, [first, second], ctor, locals)?;
        // A list whose length is not zero is not empty.
        match self.written(some, locals) {
            Some(Expr::Call(callee, args)) if self.is(callee, SequenceOperation::Length) => {
                Some(self.program.atoms(args)[0].0.index())
            }
            _ => Some(some.0.index()),
        }
    }

    /// Which of the two operands compared is not zero, as the comparison
    /// would not have returned `result`.
    fn not_zero(
        &self,
        operation: Operation,
        [first, second]: [Atom; 2],
        result: CtorId,
        locals: &[Known],
    ) -> Option<Atom> {
        let differs = |a: Option<BigUint>, b: Option<BigUint>| {
            let of_zero = a.zip(b).and_then(|(a, b)| operation.compare(&a, &b));
            of_zero.is_some_and(|of_zero| of_zero != result)
        };
        let [a, b] = [first, second].map(|atom| self.natural(atom, locals));
        if differs(Some(BigUint::ZERO), b) {
            Some(first)
        } else {
            differs(a, Some(BigUint::ZERO)).then_some(second)
        }
    }

    fn is_some(&self, value: Atom, locals: &[Known]) -> bool {
        locals[value.0.index()].some
            || self
                .natural(value, locals)
                .is_some_and(|value| value != BigUint::ZERO)
    }

    fn natural(&self, value: Atom, locals: &[Known]) -> Option<BigUint> {
        let Expr::Static(constant) = self.written(value, locals)? else {
            return None;
        };
        match self.program.constant(constant).view() {
            ConstantView::Natural(value) => Some(value.to_biguint()),
            _ => None,
        }
    }

    fn written(&self, value: Atom, locals: &[Known]) -> Option<Expr> {
        Some(self.program.expr(locals[value.0.index()].written?))
    }
}
