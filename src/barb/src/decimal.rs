//! Recognize functions that write a number in decimal, before list operations
//! are lowered.

use crate::{Atom, Body, CtorId, Expr, ExprId, Facts, FnId, Operation, Program, TypeShape};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Input,
    Seed,
    Condition,
    Quotient,
    Remainder,
    Constant(u64),
    Character,
    Byte,
    Piece,
}

impl Facts {
    /// Returns whether `function` puts the decimal digits of its first argument
    /// before the list in its second.
    #[must_use]
    pub fn prepends_decimal(&self, program: &Program, function: FnId) -> bool {
        prepends_decimal(program, self, function)
    }
}

fn prepends_decimal(program: &Program, facts: &Facts, function: FnId) -> bool {
    let [number, seed] = program.params(function) else {
        return false;
    };
    if *seed != program.function(function).result
        || !matches!(
            crate::type_shape(program, *number),
            TypeShape::Natural { .. }
        )
    {
        return false;
    }
    let TypeShape::Sequence {
        push,
        element,
        recursive,
        ..
    } = crate::type_shape(program, *seed)
    else {
        return false;
    };
    let Some(crate::SingleField {
        constructor: byte,
        field,
    }) = crate::single_field(program, element)
    else {
        return false;
    };
    if field != *number {
        return false;
    }
    let decimal = Decimal {
        program,
        facts,
        function,
        push,
        byte,
        recursive,
    };
    decimal.proves()
}

struct Decimal<'a> {
    program: &'a Program,
    facts: &'a Facts,
    function: FnId,
    push: CtorId,
    byte: CtorId,
    recursive: usize,
}

impl Decimal<'_> {
    fn proves(&self) -> bool {
        let Some(body) = self.program.function(self.function).body() else {
            return false;
        };
        let Expr::Match(on, arms) = self.program.expr(body.tail) else {
            return false;
        };
        let &[ten, test] = self.program.bindings(body.bindings) else {
            return false;
        };
        let Expr::Call(compare, args) = self.program.expr(test) else {
            return false;
        };
        let Some(Operation::LessThan { yes, no }) = self.facts.operation(compare) else {
            return false;
        };
        let arms = self.program.arms(arms);
        if on.0.index() != 3
            || self.constant(ten) != Some(10)
            || !indices(self.program.atoms(args), [0, 2])
            || arms.len() != 2
        {
            return false;
        }
        arms.iter().all(|arm| {
            self.program.fields(arm.ctor).is_empty()
                && match arm.ctor {
                    tag if tag == yes => self.step(arm.body, Step::Last),
                    tag if tag == no => self.step(arm.body, Step::More),
                    _ => false,
                }
        })
    }

    fn step(&self, body: Body, step: Step) -> bool {
        let mut values = vec![
            Value::Input,
            Value::Seed,
            Value::Constant(10),
            Value::Condition,
        ];
        for &expr in self.program.bindings(body.bindings) {
            let Some(value) = self.binding(expr, &values, step) else {
                return false;
            };
            values.push(value);
        }
        match step {
            Step::Last => self.binding(body.tail, &values, step) == Some(Value::Piece),
            Step::More => {
                let Expr::Call(callee, args) = self.program.expr(body.tail) else {
                    return false;
                };
                let &[quotient, piece] = self.program.atoms(args) else {
                    return false;
                };
                callee == self.function
                    && values[quotient.0.index()] == Value::Quotient
                    && values[piece.0.index()] == Value::Piece
            }
        }
    }

    fn binding(&self, expr: ExprId, values: &[Value], step: Step) -> Option<Value> {
        let read = |atom: Atom| values[atom.0.index()];
        match self.program.expr(expr) {
            Expr::Atom(atom) => Some(read(atom)),
            Expr::Static(_) => Some(Value::Constant(self.constant(expr)?)),
            Expr::Call(callee, args) => {
                let &[left, right] = self.program.atoms(args) else {
                    return None;
                };
                arithmetic(self.facts.operation(callee)?, read(left), read(right), step)
            }
            Expr::Con(ctor, args) if ctor == self.byte => {
                let &[value] = self.program.atoms(args) else {
                    return None;
                };
                (read(value) == Value::Character).then_some(Value::Byte)
            }
            Expr::Con(ctor, args) if ctor == self.push => {
                let args = self.program.atoms(args);
                (read(args[self.recursive]) == Value::Seed
                    && read(args[1 - self.recursive]) == Value::Byte)
                    .then_some(Value::Piece)
            }
            _ => None,
        }
    }

    fn constant(&self, expr: ExprId) -> Option<u64> {
        let Expr::Static(id) = self.program.expr(expr) else {
            return None;
        };
        let crate::ConstantView::Natural(number) = self.program.constant(id).view() else {
            return None;
        };
        number.try_u64().ok()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Step {
    Last,
    More,
}

fn arithmetic(op: Operation, left: Value, right: Value, step: Step) -> Option<Value> {
    use Value::{Character, Constant, Input, Quotient, Remainder};
    let digit = if step == Step::Last { Input } else { Remainder };
    match (op, left, right) {
        (Operation::Div, Input, Constant(10)) => Some(Quotient),
        (Operation::Mod, Input, Constant(10)) => Some(Remainder),
        (Operation::Mod, Character, Constant(256)) => Some(Character),
        (Operation::Mod, value, Constant(256)) if value == digit => Some(value),
        (Operation::Add, value, Constant(48)) | (Operation::Add, Constant(48), value)
            if value == digit =>
        {
            Some(Character)
        }
        _ => None,
    }
}

fn indices<const N: usize>(atoms: &[Atom], expected: [usize; N]) -> bool {
    atoms.iter().map(|atom| atom.0.index()).eq(expected)
}
