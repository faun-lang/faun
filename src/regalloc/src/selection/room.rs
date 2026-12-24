//! The room a caller leaves for a function's stack arguments.
//!
//! A tail call writes the arguments past the registers into its own
//! incoming area, which its caller reserved. So each function that tail
//! calls join, through any number of such calls, is given the room the
//! largest of them takes, and its stack results lie past that room: at
//! one place for all of them, where the first caller reads them.

use faun_machine::ir::{FunctionId, Program};

/// For each function, the words of stack arguments its caller reserves,
/// where `stacked` says how many of its parameters travel there.
#[must_use]
pub fn stack_argument_room(program: &Program, stacked: impl Fn(FunctionId) -> usize) -> Vec<usize> {
    let functions = program.functions();
    let mut joined: Vec<usize> = (0..functions.len()).collect();
    for (at, function) in functions.iter().enumerate() {
        let Some(body) = function.body() else {
            continue;
        };
        for callee in program.tail_calls_within(body) {
            let (mine, theirs) = (root(&mut joined, at), root(&mut joined, callee.index()));
            joined[mine] = theirs;
        }
    }
    let mut room = vec![0; functions.len()];
    for at in 0..functions.len() {
        let joint = root(&mut joined, at);
        room[joint] = room[joint].max(stacked(FunctionId::at(at)));
    }
    (0..functions.len())
        .map(|at| room[root(&mut joined, at)])
        .collect()
}

const fn root(joined: &mut [usize], mut at: usize) -> usize {
    while joined[at] != at {
        joined[at] = joined[joined[at]];
        at = joined[at];
    }
    at
}
