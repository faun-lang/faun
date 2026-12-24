//! How a call passes its arguments.
//!
//! Every call of a function of the program is known, so a parameter that a
//! float instruction reads travels in a vector register and leaves the
//! general ones to the rest. What neither has room for goes on the stack.

use faun_machine::ir::{FunctionId, Program, ValueId};

use super::Machine;

pub(super) struct Passed {
    /// The arguments in registers, in the order of
    /// [`Machine::argument_registers`].
    pub(super) registers: Vec<ValueId>,
    /// How many of those are in vector registers.
    pub(super) floats: usize,
    pub(super) stacked: Vec<ValueId>,
}

impl Passed {
    /// How `args` are passed to `function`, where `reads` says which values
    /// are read as floats.
    pub(super) fn new<M: Machine>(
        program: &Program,
        reads: &[bool],
        function: FunctionId,
        args: &[ValueId],
    ) -> Self {
        let general_most = M::ARG_REGISTERS.len() - M::VECTOR_ARGUMENTS;
        let (mut registers, mut general, mut stacked) = (Vec::new(), Vec::new(), Vec::new());
        for (&arg, param) in args.iter().zip(parameters(program, function)) {
            if reads[param.index()] && registers.len() < M::VECTOR_ARGUMENTS {
                registers.push(arg);
            } else if !reads[param.index()] && general.len() < general_most {
                general.push(arg);
            } else {
                stacked.push(arg);
            }
        }
        let floats = registers.len();
        registers.reverse();
        registers.extend(general);
        Self {
            registers,
            floats,
            stacked,
        }
    }
}

/// The parameters of `function`, none where the program does not define it.
pub(super) fn parameters(program: &Program, function: FunctionId) -> &[ValueId] {
    let body = program.function(function).body();
    body.map_or(&[], |body| program.values(program.region(body).params))
}
