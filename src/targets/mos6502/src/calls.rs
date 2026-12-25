//! Limits on how deep calls can go.
//!
//! The hardware stack is one page. Each `jsr` pushes a two-byte return address,
//! so the stack has room for 128 of them.
//!
//! In a program without recursion, the deepest chain of calls and the size of
//! its frames are known before the program runs. If they don't fit, the program
//! is rejected.
//!
//! A function that can reach itself through calls can go to any depth. Each
//! function in such a cycle checks the stack pointer on entry. The check leaves
//! room for everything that the function's calls push before the next function
//! that checks.

use faun_machine::ir::{FunctionId, Op, Program};

pub(crate) const RETURN_ADDRESS: u32 = 2;

pub(crate) const STACK: u32 = 256;

/// An extra byte in the room that a check asks for. If the stack were filled to
/// its last byte, the stack pointer would wrap to the value it has when the
/// stack is empty, and the next check would pass.
const SPARE: u32 = 1;

/// Returns the bytes that each function in a call cycle may push before a
/// function that it calls checks the stack again. The value is `None` for a
/// function outside every cycle.
///
/// `routines` marks the functions that call a routine written by the lowering,
/// such as a multiplication. Those routines call nothing themselves.
pub(crate) fn reserves(program: &Program, routines: &[bool]) -> Vec<Option<u16>> {
    let callees = callees(program, routines);
    let cycles = cycles(&callees);
    let nothing = vec![0; callees.len()];
    let mut measure = ChainMeasure::new(&callees, &cycles, &nothing, RETURN_ADDRESS);
    (0..callees.len())
        .map(|at| {
            cycles[at].then(|| {
                let pushed = measure.deepest_from(at).bytes;
                u16::try_from(pushed).unwrap_or(u16::MAX)
            })
        })
        .collect()
}

#[derive(Clone, Copy)]
pub(crate) struct Chain {
    pub(crate) bytes: u32,
    /// The last function on the chain that has a body.
    pub(crate) last_function: FunctionId,
}

pub(crate) struct Depth {
    /// The return addresses pushed, without the entry's own.
    pub(crate) pushed: Chain,
    /// The bytes of the frames, including the entry's own.
    pub(crate) framed: Chain,
}

/// Returns the deepest chain of calls from the entry, or `None` if any function
/// is in a call cycle. Functions in a cycle check the stack as they run.
///
/// `sizes` contains the bytes of each function's frame, and `routines` is the
/// same as for [`reserves`].
pub(crate) fn depth(program: &Program, sizes: &[u32], routines: &[bool]) -> Option<Depth> {
    let callees = callees(program, routines);
    let cycles = cycles(&callees);
    if cycles.iter().any(|&in_cycle| in_cycle) {
        return None;
    }
    let entry = program.entry().index();
    let nothing = vec![0; callees.len()];
    let pushed = ChainMeasure::new(&callees, &cycles, &nothing, RETURN_ADDRESS).deepest_from(entry);
    let framed = ChainMeasure::new(&callees, &cycles, sizes, 0).deepest_from(entry);
    Some(Depth { pushed, framed })
}

/// Returns an offset for the frame of each function outside every call cycle,
/// so that the frame can have a fixed address. `sizes` contains the bytes of
/// each frame.
///
/// A function outside every cycle has at most one call running at a time. Its
/// frame starts after the fixed frames of every chain of calls that leads to
/// it, so frames in use at the same time never overlap.
///
/// The value is `None` for a function in a cycle. Its frame is on the stack, so
/// it doesn't move the frames of the functions it calls.
pub(crate) fn fixed_offsets(program: &Program, sizes: &[u32]) -> Vec<Option<u32>> {
    let callees = callees(program, &[]);
    let cycles = cycles(&callees);
    let mut start = vec![0u32; callees.len()];
    // This ends because functions in a cycle add nothing, so an offset can't
    // rise past the length of the longest chain.
    let mut changed = true;
    while changed {
        changed = false;
        for (caller, called) in callees.iter().enumerate() {
            let own = if cycles[caller] { 0 } else { sizes[caller] };
            let end = start[caller].saturating_add(own);
            for &callee in called.iter().flatten() {
                if start[callee] < end {
                    start[callee] = end;
                    changed = true;
                }
            }
        }
    }
    start
        .into_iter()
        .zip(cycles)
        .map(|(start, in_cycle)| (!in_cycle).then_some(start))
        .collect()
}

/// Returns the functions that each function calls. `None` stands for a routine
/// that isn't a function with a body in the program, such as a hook of the
/// simulator, or one that `routines` marks.
fn callees(program: &Program, routines: &[bool]) -> Vec<Vec<Option<usize>>> {
    program
        .functions()
        .iter()
        .enumerate()
        .map(|(at, function)| {
            let Some(body) = function.body() else {
                return Vec::new();
            };
            // A tail call reuses its caller's stack space. Counting it as a
            // call can only overestimate the depth.
            let calls = program.every(body).filter_map(|op| match *op {
                Op::Call { function, .. } => Some(function),
                _ => None,
            });
            calls
                .chain(program.tail_calls_within(body))
                .map(|function| callee(program, function))
                .chain(routines.get(at).copied().unwrap_or(false).then_some(None))
                .collect()
        })
        .collect()
}

fn callee(program: &Program, function: FunctionId) -> Option<usize> {
    let defined = program.function(function).body().is_some();
    defined.then_some(function.index())
}

fn cycles(callees: &[Vec<Option<usize>>]) -> Vec<bool> {
    (0..callees.len())
        .map(|at| reaches_itself(callees, at))
        .collect()
}

fn reaches_itself(callees: &[Vec<Option<usize>>], start: usize) -> bool {
    let mut seen = vec![false; callees.len()];
    let mut pending: Vec<usize> = callees[start].iter().flatten().copied().collect();
    while let Some(at) = pending.pop() {
        if at == start {
            return true;
        }
        if seen[at] {
            continue;
        }
        seen[at] = true;
        pending.extend(callees[at].iter().flatten());
    }
    false
}

/// Finds the longest chain of calls from a function. A chain ends at a function
/// in a cycle, because that function checks the stack, or at a routine without
/// a body.
struct ChainMeasure<'a> {
    callees: &'a [Vec<Option<usize>>],
    cycles: &'a [bool],
    own: &'a [u32],
    step: u32,
    below: Vec<Option<Chain>>,
}

impl<'a> ChainMeasure<'a> {
    fn new(
        callees: &'a [Vec<Option<usize>>],
        cycles: &'a [bool],
        own: &'a [u32],
        step: u32,
    ) -> Self {
        Self {
            callees,
            cycles,
            own,
            step,
            below: vec![None; callees.len()],
        }
    }

    /// The recursion ends because it only enters functions outside every cycle.
    fn deepest_from(&mut self, function: usize) -> Chain {
        let mut most = Chain {
            bytes: 0,
            last_function: FunctionId::at(function),
        };
        let callees = self.callees;
        for &callee in &callees[function] {
            let beneath = match callee {
                Some(at) if !self.cycles[at] => self.deepest_unchecked(at),
                checked => Chain {
                    bytes: if checked.is_some() { SPARE } else { 0 },
                    last_function: FunctionId::at(function),
                },
            };
            let reach = self.step.saturating_add(beneath.bytes);
            if reach > most.bytes {
                most = Chain {
                    bytes: reach,
                    last_function: beneath.last_function,
                };
            }
        }
        let own = self.own[function];
        Chain {
            bytes: own.saturating_add(most.bytes),
            last_function: most.last_function,
        }
    }

    fn deepest_unchecked(&mut self, function: usize) -> Chain {
        if let Some(known) = self.below[function] {
            return known;
        }
        let found = self.deepest_from(function);
        self.below[function] = Some(found);
        found
    }
}
