//! Length bounds for separator joins verified against their recursive edges.

use crate::Bounds;
use crate::facts::SequenceOperation;
use crate::numeric::{
    Arm, Block, Built, Evaluation, Field, Function, Kind, Numeric, Term, Test, Var,
};

const ACCUMULATOR: u8 = 1;
const SEPARATOR: u8 = 2;
const ELEMENT: u8 = 4;

#[derive(Clone, Copy)]
pub(super) struct Join {
    slot: usize,
    started: u64,
}

impl Join {
    pub(super) const fn slot(self) -> usize {
        self.slot
    }

    pub(super) fn learn(numeric: &Numeric) -> Vec<Option<Self>> {
        numeric
            .functions
            .iter()
            .enumerate()
            .map(|(id, function)| recognize(id, function))
            .collect()
    }

    pub(super) fn length(
        self,
        inputs: &[Bounds],
        fields: &[Option<Bounds>],
        elements: Option<Bounds>,
    ) -> Bounds {
        let [count, accumulator, separator, started] = inputs else {
            return Bounds::ANY;
        };
        if inputs.iter().any(|bound| bound.is_nothing()) || started.high.is_none_or(|high| high > 1)
        {
            return Bounds::ANY;
        }
        let elements = elements
            .or(fields[self.slot])
            .filter(|bounds| !bounds.is_nothing())
            .unwrap_or(Bounds::ANY);
        let bounds = if count.low == 0 {
            *accumulator
        } else {
            Bounds::NOTHING
        };
        let count = count.and(Bounds { low: 1, high: None });
        if count.is_nothing() {
            return bounds;
        }
        let content = count.times(elements);
        let add = |flag: u64| started.low <= flag && started.high.is_some_and(|high| flag <= high);
        let mut result = bounds;
        if add(self.started) {
            result = result.or(accumulator.plus(content).plus(count.times(*separator)));
        }
        if add(1 - self.started) {
            result = result.or(content.plus(count.down().times(*separator)));
        }
        result
    }
}

fn recognize(id: usize, function: &Function) -> Option<Join> {
    let [true, true, true, _] = function.counts.as_slice() else {
        return None;
    };
    let Evaluation::Body(body) = &function.evaluation else {
        return None;
    };
    let Kind::Match { on: 0, arms, .. } = &body.tail.kind else {
        return None;
    };
    let [first, second] = arms.as_slice() else {
        return None;
    };
    let (empty, push) = if matches!(first.test, Test::Empty) {
        (first, second)
    } else {
        (second, first)
    };
    let Test::Step(rest) = push.test else {
        return None;
    };
    if !matches!(empty.test, Test::Empty) || !empty.fields.is_empty() || push.fields.len() != 2 {
        return None;
    }
    let Field::Slot { slot, .. } = push.fields[1 - rest].field else {
        return None;
    };
    [0, 1]
        .into_iter()
        .find(|&warm| verifies(id, body, empty, push, warm))
        .map(|started| Join { slot, started })
}

fn verifies(id: usize, root: &Block, empty: &Arm, push: &Arm, warm: u64) -> bool {
    let check = |flag| {
        let mut proof = Proof {
            id,
            scope: vec![
                Value::Unknown,
                Value::Sum(ACCUMULATOR),
                Value::Sum(SEPARATOR),
                Value::Constant(flag),
            ],
        };
        for statement in &root.statements {
            let value = proof.value(&statement.term);
            proof.scope.push(value);
        }
        let base = proof.block(&empty.body);
        let Test::Step(rest) = push.test else {
            return false;
        };
        let mut fields = [Value::Sum(ELEMENT); 2];
        fields[rest] = Value::Rest;
        proof.scope.extend(fields);
        let accumulated = if flag == warm {
            ACCUMULATOR | SEPARATOR | ELEMENT
        } else {
            ELEMENT
        };
        base == Value::Sum(ACCUMULATOR)
            && proof.block(&push.body)
                == (Value::Recur {
                    accumulated,
                    flag: warm,
                })
    };
    check(warm) && check(1 - warm)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    Unknown,
    Rest,
    Constant(u64),
    Sum(u8),
    Recur { accumulated: u8, flag: u64 },
}

struct Proof {
    id: usize,
    scope: Vec<Value>,
}

impl Proof {
    fn block(&mut self, body: &Block) -> Value {
        let level = self.scope.len();
        for statement in &body.statements {
            let value = self.value(&statement.term);
            self.scope.push(value);
        }
        let value = self.value(&body.tail);
        self.scope.truncate(level);
        value
    }

    fn value(&mut self, term: &Term) -> Value {
        match &term.kind {
            Kind::Copy(at) => self.scope[*at],
            Kind::Const { value, .. } if value.high == Some(value.low) => {
                Value::Constant(value.low)
            }
            Kind::Build {
                args,
                built: Built::Wrap,
                ..
            } => self.scope[args[0]],
            Kind::Call(call) => {
                let args: Vec<_> = call.args.iter().map(|&at| self.scope[at]).collect();
                if call.callee == self.id {
                    return recur(&args);
                }
                let joined = matches!(
                    call.recognition.sequence,
                    Some(SequenceOperation::Prepend | SequenceOperation::ReverseOnto)
                );
                if joined
                    && let [Value::Sum(left), Value::Sum(right)] = args.as_slice()
                    && left & right == 0
                {
                    return Value::Sum(left | right);
                }
                Value::Unknown
            }
            Kind::Match { on, arms, .. } => self.matched(*on, arms),
            _ => Value::Unknown,
        }
    }

    fn matched(&mut self, on: Var, arms: &[Arm]) -> Value {
        let source = self.scope[on];
        if let [arm] = arms
            && matches!(arm.test, Test::Wrapper)
            && arm.fields.len() == 1
        {
            self.scope.push(source);
            let value = self.block(&arm.body);
            self.scope.pop();
            return value;
        }
        let Value::Constant(tag) = source else {
            return Value::Unknown;
        };
        arms.iter()
            .find(|arm| arm.fields.is_empty() && matches!(arm.test, Test::Tag(case) if case == tag))
            .map_or(Value::Unknown, |arm| self.block(&arm.body))
    }
}

const fn recur(args: &[Value]) -> Value {
    match args {
        [
            Value::Rest,
            Value::Sum(accumulated),
            Value::Sum(SEPARATOR),
            Value::Constant(flag),
        ] => Value::Recur {
            accumulated: *accumulated,
            flag: *flag,
        },
        _ => Value::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn charges_separators_only_between_new_pieces() {
        let join = Join {
            slot: 0,
            started: 1,
        };
        let fields = [Some(Bounds::at(3))];
        let bound =
            |n, started| join.length(&[n, Bounds::at(9), Bounds::at(2), started], &fields, None);
        assert_eq!(bound(Bounds::at(0), Bounds::at(0)), Bounds::at(9));
        assert_eq!(bound(Bounds::at(1), Bounds::at(0)), Bounds::at(3));
        assert_eq!(bound(Bounds::at(4), Bounds::at(0)), Bounds::at(18));
        assert_eq!(bound(Bounds::at(4), Bounds::at(1)), Bounds::at(29));
        assert!(bound(Bounds::ANY, Bounds::at(0)).high.is_none());
    }
}
