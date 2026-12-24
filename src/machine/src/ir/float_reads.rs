//! Which values float instructions read, themselves or in a function or a
//! loop they are passed to.
//!
//! A class says how wide a value is and not whether it is a float, since a
//! pattern is a number like any other. A target with registers of its own
//! for floats passes a parameter in one where this says it is read there.

use super::{Exit, Op, Program, Range, RegionId, Relation};

/// Whether a float instruction reads each value, by value.
#[must_use]
pub fn float_reads(program: &Program) -> Vec<bool> {
    let mut floats = vec![false; program.values_count()];
    for op in &program.ops {
        if let Op::Float { .. }
        | Op::Truncate { .. }
        | Op::Compare {
            relation: Relation::FloatNotAbove(_),
            ..
        } = op
        {
            for value in program.operands(op) {
                floats[value.index()] = true;
            }
        }
    }
    if !floats.contains(&true) {
        return floats;
    }
    let passes = passes(program);
    let mut settled = false;
    while !settled {
        settled = true;
        for &(values, body) in passes.iter().rev() {
            let params = program.values(program.region(body).params);
            for (value, param) in program.values(values).iter().zip(params) {
                if floats[param.index()] && !floats[value.index()] {
                    floats[value.index()] = true;
                    settled = false;
                }
            }
        }
    }
    floats
}

/// The values passed at each call or start of a loop, and the body whose
/// parameters they become.
fn passes(program: &Program) -> Vec<(Range, RegionId)> {
    let body = |function| program.function(function).body();
    let entered = program.ops.iter().filter_map(|op| match *op {
        Op::Loop { initial, body } => Some((initial, body)),
        Op::Call { function, args, .. } => Some((args, body(function)?)),
        _ => None,
    });
    let regions = program.regions.iter();
    let ended = regions.filter_map(|region| match region.terminator?.exit {
        Exit::TailCall(function) => Some((region.terminator?.values, body(function)?)),
        _ => None,
    });
    entered.chain(ended).collect()
}
