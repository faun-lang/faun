//! A parameter read as a float travels in a vector register and leaves
//! the general ones to the rest. What neither has room for goes on the stack.
//! The function entry and every call use the same parameter order.

use std::borrow::Cow;

use faun_machine::ir::{Program, ValueId, float_reads};

use super::Machine;

#[derive(Debug)]
pub(super) struct Arguments {
    /// Indices in calling order. Empty when they are already in order.
    order: Box<[usize]>,
    floats: usize,
    pub(super) stacked: usize,
}

impl Arguments {
    pub(super) fn of<M: Machine>(program: &Program) -> Vec<Self> {
        let reads = float_reads(program);
        program
            .functions()
            .iter()
            .map(|function| {
                let params: &[ValueId] = function.body().map_or(&[], |body| program.params(body));
                Self::new(
                    params,
                    &reads,
                    M::ARG_REGISTERS.len() - M::VECTOR_ARGUMENTS,
                    M::VECTOR_ARGUMENTS,
                )
            })
            .collect()
    }

    fn new(params: &[ValueId], reads: &[bool], general: usize, vector: usize) -> Self {
        let float = |at: usize| reads[params[at].index()];
        if !(0..params.len()).any(float) {
            return Self {
                order: Box::default(),
                floats: 0,
                stacked: params.len().saturating_sub(general),
            };
        }
        // Vector registers take their arguments in reverse order. Keep the
        // original relative order of all arguments that go to the stack.
        let mut order = Vec::with_capacity(params.len());
        order.extend((0..params.len()).filter(|&i| float(i)).take(vector));
        let floats = order.len();
        order.reverse();
        order.extend((0..params.len()).filter(|&i| !float(i)).take(general));
        let stacked = params.len() - order.len();
        if stacked > 0 {
            let mut left = [general, vector];
            for at in 0..params.len() {
                let remaining = &mut left[usize::from(float(at))];
                if *remaining == 0 {
                    order.push(at);
                } else {
                    *remaining -= 1;
                }
            }
        }
        Self {
            order: order.into_boxed_slice(),
            floats,
            stacked,
        }
    }

    pub(super) fn arrange<'a>(&self, args: &'a [ValueId]) -> Passed<'a> {
        let values = if self.order.is_empty() {
            Cow::Borrowed(args)
        } else {
            Cow::Owned(self.order.iter().map(|&at| args[at]).collect())
        };
        Passed {
            values,
            registers: args.len() - self.stacked,
            floats: self.floats,
        }
    }
}

pub(super) struct Passed<'a> {
    values: Cow<'a, [ValueId]>,
    registers: usize,
    pub(super) floats: usize,
}

impl Passed<'_> {
    pub(super) fn registers(&self) -> &[ValueId] {
        &self.values[..self.registers]
    }

    pub(super) fn stacked(&self) -> &[ValueId] {
        &self.values[self.registers..]
    }
}

#[test]
fn mixed_arguments_preserve_stack_order() {
    let params = [0, 1, 2, 3, 4, 5].map(ValueId::at);
    let reads = [false, true, false, true, true, false];
    let layout = Arguments::new(&params, &reads, 1, 2);
    let args = [8, 9, 5, 4, 3, 2].map(ValueId::at);
    let passed = layout.arrange(&args);
    assert_eq!(passed.floats, 2);
    assert_eq!(passed.registers(), [4, 9, 8].map(ValueId::at));
    assert_eq!(passed.stacked(), [5, 3, 2].map(ValueId::at));
}
