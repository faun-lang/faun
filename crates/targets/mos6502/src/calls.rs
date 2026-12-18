//! Call depth on the hardware stack.
//!
//! The hardware stack is one page, and every `jsr` pushes two bytes, so it
//! has room for 128 return addresses. Only a function that can reach itself
//! through calls can go deeper than a fixed depth, so only those need a
//! check. Each function in a call cycle checks the stack pointer on entry,
//! leaving room for what its body pushes before the next function that
//! checks. In a program without call cycles, the call depth and the frame
//! bytes are known before it runs, and a program that would not fit is
//! rejected rather than built.

use faun_machine::ir::{FunctionId, Op, Program};

pub(crate) const RETURN_ADDRESS: u32 = 2;

pub(crate) const STACK: u32 = 256;

/// A byte left over where a function checks the stack. Filled to its last
/// byte, the stack pointer comes round to where an empty stack's is.
const SPARE: u32 = 1;

/// Each function in a call cycle gets the bytes its body may push before a
/// function it calls checks again. Every other function gets `None`. A
/// function `routines` marks calls a routine that calls nothing.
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
    /// Excludes the entry's own return address.
    pub(crate) pushed: Chain,
    /// Includes the entry's own frame.
    pub(crate) framed: Chain,
}

/// Returns `None` if the program has a call cycle, since then a function in
/// the cycle checks the stack as it runs. A function `routines` marks calls
/// a routine that calls nothing and has no frame.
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

/// Where each function that never calls itself may keep its frame at a
/// fixed offset, given each function's frame size: past every frame that a
/// chain of calls reaching it holds at once, so no two frames live at the
/// same time overlap. Only one call of such a function is ever live. A
/// function in a call cycle gets `None`, and its frame, on the stack, adds
/// nothing to the offsets of those it calls.
pub(crate) fn fixed_offsets(program: &Program, sizes: &[u32]) -> Vec<Option<u32>> {
    let callees = callees(program, &[]);
    let cycles = cycles(&callees);
    let mut start = vec![0u32; callees.len()];
    // Only a function outside every cycle adds to what follows it, so the
    // offsets stop rising once they cover the longest chain.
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

/// `None` is a routine the simulator provides, which a `jsr` to one of its
/// hooks reaches, or one the lowering writes, which `routines` marks.
fn callees(program: &Program, routines: &[bool]) -> Vec<Vec<Option<usize>>> {
    program
        .functions()
        .iter()
        .enumerate()
        .map(|(at, function)| {
            let Some(body) = function.body() else {
                return Vec::new();
            };
            // A tail call holds no frame of its caller, so counting it as a
            // call overstates what the stack needs, and never understates it.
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

/// A chain ends at a function that checks, which is one in a cycle, or at a
/// routine the simulator provides.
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

    /// The recursion ends because no function outside every cycle can call
    /// itself.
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
