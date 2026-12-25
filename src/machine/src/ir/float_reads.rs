//! Finds the values that float instructions read, either directly or in a
//! function or loop that the values are passed to.
//!
//! A float is held as its bit pattern, so its class gives its width but doesn't
//! say that it is a float. A target with separate float registers uses this
//! analysis to pass a parameter in one of them.

use super::{Exit, Op, Program, Range, RegionId, Relation};

/// Returns, for each value, whether a float instruction reads it.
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

/// Returns the values passed at each call, tail call or start of a loop, with
/// the body whose parameters receive them.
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
