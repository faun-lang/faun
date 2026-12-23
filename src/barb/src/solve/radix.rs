//! Count the elements of a list built by repeated division in a fixed radix.

use crate::Bounds;
use crate::facts::{Operation, SequenceOperation};
use crate::numeric::{Block, Built, Call, Evaluation, Function, Kind, Numeric, Term, Test, Var};

#[derive(Clone, Copy)]
pub(super) struct Radix(u64);

impl Radix {
    pub(super) fn learn(numeric: &Numeric) -> Vec<Option<Self>> {
        numeric
            .functions
            .iter()
            .enumerate()
            .map(|(id, function)| recognize(id, function))
            .collect()
    }

    pub(super) fn length(self, values: &[Bounds]) -> Bounds {
        let [number, suffix] = values else {
            return Bounds::ANY;
        };
        if number.is_nothing() {
            return Bounds::NOTHING;
        }
        let digits = Bounds {
            low: self.digits(number.low),
            high: number.high.map(|high| self.digits(high)),
        };
        digits.plus(*suffix)
    }

    const fn digits(self, mut number: u64) -> u64 {
        let mut digits = 1;
        while number >= self.0 {
            number /= self.0;
            digits += 1;
        }
        digits
    }
}

fn recognize(id: usize, function: &Function) -> Option<Radix> {
    let [true, true] = function.counts.as_slice() else {
        return None;
    };
    let Evaluation::Body(body) = &function.evaluation else {
        return None;
    };
    let Kind::Match { on, arms, .. } = &body.tail.kind else {
        return None;
    };
    let [_, _] = arms.as_slice() else { return None };
    let roots = Bindings::root(body);
    let guard = roots.call(*on)?;
    let comparison = guard.recognition.arithmetic?;
    let Operation::LessThan { .. } = comparison.operation else {
        return None;
    };
    let [0, limit] = guard.args.as_slice() else {
        return None;
    };
    let limit = roots.exact(*limit).filter(|&n| n >= 2)?;
    let arm = |tag| {
        let branch = arms
            .iter()
            .find(|arm| matches!(arm.test, Test::Tag(found) if found == tag))?;
        branch.fields.is_empty().then(|| roots.in_arm(&branch.body))
    };
    let base = arm(comparison.tags.yes)?;
    let step = arm(comparison.tags.no)?;
    (adds_one(&base.body.tail) && recurs(id, step, limit)).then_some(Radix(limit))
}

fn adds_one(term: &Term) -> bool {
    match &term.kind {
        Kind::Build {
            args,
            built: Built::Push(rest),
            ..
        } => args[*rest] == 1,
        Kind::Call(call) => {
            call.recognition.sequence == Some(SequenceOperation::Append)
                && call.args.first() == Some(&1)
        }
        _ => false,
    }
}

fn recurs(id: usize, step: Bindings<'_>, radix: u64) -> bool {
    let Kind::Call(call) = &step.body.tail.kind else {
        return false;
    };
    let [number, suffix] = call.args.as_slice() else {
        return false;
    };
    if call.callee != id || !step.term(*suffix).is_some_and(adds_one) {
        return false;
    }
    let Some(divide) = step.call(*number) else {
        return false;
    };
    let [0, divisor] = divide.args.as_slice() else {
        return false;
    };
    divide
        .recognition
        .arithmetic
        .is_some_and(|op| op.operation == Operation::Div)
        && step.exact(*divisor) == Some(radix)
}

#[derive(Clone, Copy)]
struct Bindings<'a> {
    roots: &'a Block,
    body: &'a Block,
}

impl<'a> Bindings<'a> {
    const fn root(body: &'a Block) -> Self {
        Self { roots: body, body }
    }

    const fn in_arm(self, body: &'a Block) -> Self {
        Self { body, ..self }
    }

    fn term(self, var: Var) -> Option<&'a Term> {
        let at = var.checked_sub(2)?;
        if let Some(found) = self.roots.statements.get(at) {
            return Some(&found.term);
        }
        self.body
            .statements
            .get(at - self.roots.statements.len())
            .map(|stmt| &stmt.term)
    }

    fn call(self, var: Var) -> Option<&'a Call> {
        match &self.term(var)?.kind {
            Kind::Call(call) => Some(call),
            _ => None,
        }
    }

    fn exact(self, var: Var) -> Option<u64> {
        match self.term(var)?.kind {
            Kind::Const {
                exact: Some(exact), ..
            } => u64::try_from(exact).ok(),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_digits_at_decimal_boundaries() {
        let bound = |number, suffix| Radix(10).length(&[number, suffix]);
        assert_eq!(bound(Bounds::at(0), Bounds::at(0)), Bounds::at(1));
        assert_eq!(
            bound(
                Bounds {
                    low: 99,
                    high: Some(100)
                },
                Bounds::at(2)
            ),
            Bounds {
                low: 4,
                high: Some(5)
            }
        );
        assert_eq!(
            bound(Bounds::ANY, Bounds::at(0)),
            Bounds { low: 1, high: None }
        );
    }
}
