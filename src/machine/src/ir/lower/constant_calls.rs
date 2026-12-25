//! Replaces a call with constants if the function only returns constants.
//!
//! Lowering writes such a function when Barb has proved all arms but one
//! unreachable. For example, a comparison with a list's tail becomes a constant
//! once the list is known to be empty. Without this pass, the call would still
//! set up a frame and compute its arguments.

use std::collections::BTreeMap;

use crate::ir::rewrite::{self, Pass, Rebuild};
use crate::ir::{Builder, Exit, FunctionId, Op, Program, RegionId, ValueId};

pub(super) fn replace_constant_calls(program: &Program) -> Program {
    let constants: BTreeMap<_, _> = program
        .functions()
        .iter()
        .enumerate()
        .filter_map(|(at, function)| {
            let constants = constants_returned(program, function.body()?)?;
            Some((FunctionId::at(at), constants))
        })
        .collect();
    if constants.is_empty() {
        return program.clone();
    }
    rewrite::rebuild(program, &mut ConstantCalls(constants))
}

/// Returns the constants that `body` returns, if it does nothing else.
fn constants_returned(program: &Program, body: RegionId) -> Option<Vec<u64>> {
    let region = program.region(body);
    let terminator = region.terminator.filter(|t| t.exit == Exit::Return)?;
    let mut written = BTreeMap::new();
    for (op, results) in program.walk(body) {
        let Op::Constant { value } = *op else {
            return None;
        };
        written.insert(results[0], value);
    }
    program
        .values(terminator.values)
        .iter()
        .map(|value| written.get(value).copied())
        .collect()
}

struct ConstantCalls(BTreeMap<FunctionId, Vec<u64>>);

impl Pass for ConstantCalls {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Call { function, .. } = op else {
            return false;
        };
        let Some(constants) = self.0.get(&function) else {
            return false;
        };
        for ((&old, class), &result) in results.iter().zip(rebuild.classes(results)).zip(constants)
        {
            rebuild.stands_for(old, b.constant(class, result));
        }
        true
    }
}
