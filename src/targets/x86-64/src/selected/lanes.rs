//! Chooses the vector registers for a batch. Selection does this itself, so it
//! knows that a batch it selects has enough of them.

use faun_machine::ir::Binary;
use faun_machine::ir::byte_lanes::{Chunk, Goal, Run, Step, Taken};

use super::VECTORS;
use crate::machine::{Packed, Reg, Words};

/// Holds zero in a batch that widens bytes. A batch of floats uses the register
/// to clear lanes that aren't positive.
pub(in crate::selected) const ZERO: Reg = Reg::Xmm10;

/// The earlier steps that a step reads. The instruction overwrites `left`,
/// unless it can write its result to another register.
pub(in crate::selected) struct Operands {
    pub(in crate::selected) left: usize,
    pub(in crate::selected) right: Option<usize>,
}

pub(in crate::selected) fn operands(step: Step) -> Operands {
    let (left, right) = match step {
        Step::Binary(_, left, right) | Step::Float(_, left, right) => (left, Some(right)),
        // The instruction compares for "greater", so the operands are swapped.
        Step::Less(left, right) => (right, Some(left)),
        Step::Positive(value) | Step::Shift(_, value, _) => (value, None),
        _ => unreachable!("a step that reads no other"),
    };
    Operands { left, right }
}

pub(in crate::selected) fn operation(step: Step, wide: bool) -> Packed {
    let op = match step {
        Step::Shift(direction, _, by) => {
            let by = u8::try_from(by).expect("less than a lane");
            return if wide {
                Packed::ShiftWide(direction, by)
            } else {
                Packed::Shift(direction, by)
            };
        }
        Step::Less(..) => Words::More,
        Step::Binary(op, ..) => match op {
            Binary::Add => Words::Add,
            Binary::Sub => Words::Sub,
            Binary::Mul => Words::Mul,
            Binary::And => Words::And,
            Binary::Or => Words::Or,
            Binary::Xor => Words::Xor,
            _ => unreachable!("an operation on lanes"),
        },
        _ => unreachable!("a step that reads no other"),
    };
    Packed::Words { op, wide }
}

const fn commutes(step: Step) -> bool {
    matches!(step, Step::Binary(op, ..) if !matches!(op, Binary::Sub))
}

const fn reads_none(step: Step) -> bool {
    matches!(
        step,
        Step::Load(_) | Step::Expand(..) | Step::Broadcast(_) | Step::Constant(_)
    )
}

/// Returns the register for the result of each step of `chunk`, if there are
/// enough. A step overwrites an operand that no later step reads. If there is
/// none, it works on a copy of its left operand.
///
/// A float that is the same in every lane gets a register of its own if
/// possible. A loop can then set that register once, before its first round.
pub(in crate::selected) fn registers(chunk: &Chunk, stored: usize) -> Option<Vec<Reg>> {
    let assigned = |steady| assigned(&chunk.steps, &[stored], &VECTORS, steady);
    let floats = |step: &Step| matches!(step, Step::Broadcast(_));
    let steady = chunk.format.and_then(|_| assigned(floats));
    steady.or_else(|| assigned(|_| false))
}

/// The largest number of general registers that a run of totals can read.
const MOST_TOTALED: usize = 10;

/// Returns every register that the instruction for `chunk` writes. `read` is
/// how many registers it reads. Returns `None` if there aren't enough
/// registers.
pub(in crate::selected) fn written(chunk: &Chunk, read: usize) -> Option<Vec<Reg>> {
    match &chunk.goal {
        Goal::Map { stored, .. } => {
            let crowded = chunk.format.is_some() && read > VECTORS.len() + 2;
            let mut written = registers(chunk, *stored).filter(|_| !crowded)?;
            written.push(ZERO);
            Some(written)
        }
        Goal::Totals(run) => {
            let registers = Totaling::of(chunk, run).filter(|_| read <= MOST_TOTALED)?;
            Some(registers.written())
        }
    }
}

/// The registers for a run of totals. Each is set before the loop, except those
/// for steps whose result differs between batches.
pub(in crate::selected) struct Totaling {
    pub(in crate::selected) steps: Vec<Reg>,
    pub(in crate::selected) totals: Vec<Reg>,
    /// For a total of prefixes, the sum over the batches of each batch's own
    /// prefixes.
    pub(in crate::selected) within: Vec<Option<Reg>>,
    /// Has a one in every lane. Multiplying by it adds neighbouring lanes.
    pub(in crate::selected) ones: Reg,
    pub(in crate::selected) weights: Option<Reg>,
    pub(in crate::selected) scratch: Reg,
}

/// Every vector register. A batch takes the ones at the start first.
const ALL: [Reg; 16] = [
    Reg::Xmm0,
    Reg::Xmm1,
    Reg::Xmm2,
    Reg::Xmm3,
    Reg::Xmm4,
    Reg::Xmm5,
    Reg::Xmm6,
    Reg::Xmm7,
    Reg::Xmm8,
    Reg::Xmm9,
    Reg::Xmm10,
    Reg::Xmm11,
    Reg::Xmm12,
    Reg::Xmm13,
    Reg::Xmm14,
    Reg::Xmm15,
];

/// Returns whether `step` gives the same result in every batch.
pub(in crate::selected) const fn is_steady(step: &Step) -> bool {
    matches!(step, Step::Broadcast(_) | Step::Constant(_))
}

impl Totaling {
    /// Chooses the registers for `run`, if there are enough.
    pub(in crate::selected) fn of(chunk: &Chunk, run: &Run) -> Option<Self> {
        let mut free = ALL.iter().rev().copied();
        let mut take = || free.next().expect("more registers than a run may take");
        if run.totals.len() > 4 {
            return None;
        }
        let ones = take();
        let scratch = take();
        let weights = run.weights.map(|_| take());
        let totals: Vec<_> = run.totals.iter().map(|_| take()).collect();
        let within = (run.totals.iter())
            .map(|total| (total.taken == Taken::Prefixes).then(&mut take))
            .collect();
        let left = free.len();
        let wanted: Vec<_> = run.totals.iter().map(|total| total.step).collect();
        let steps = assigned(&chunk.steps, &wanted, &ALL[..left], is_steady)?;
        Some(Self {
            steps,
            totals,
            within,
            ones,
            weights,
            scratch,
        })
    }

    pub(in crate::selected) fn written(&self) -> Vec<Reg> {
        let mut written = self.steps.clone();
        written.extend(&self.totals);
        written.extend(self.within.iter().flatten());
        written.extend(self.weights);
        written.extend([self.ones, self.scratch]);
        written
    }
}

/// Returns the index of the last step that reads each step's result. A result
/// that nothing reads gets its own index. A result in `wanted` is needed at the
/// end, so it gets the number of steps.
fn last_reads(steps: &[Step], wanted: &[usize]) -> Vec<usize> {
    let mut last: Vec<usize> = (0..steps.len()).collect();
    for (at, &step) in steps.iter().enumerate() {
        if !reads_none(step) {
            let Operands { left, right } = operands(step);
            last[left] = at;
            last[right.unwrap_or(left)] = at;
        }
    }
    for &step in wanted {
        last[step] = steps.len();
    }
    last
}

/// Returns which of the operands `step` overwrites, as an index in `dying`.
/// That list has the operands that no later step reads.
fn overwritten(step: Step, dying: &[usize]) -> Option<usize> {
    let Operands { left, right } = operands(step);
    let position = |wanted: usize| dying.iter().position(|&read| read == wanted);
    match step {
        // A float instruction can write its result to any register. Reusing the
        // right operand's register lets it read that operand from memory.
        Step::Float(..) => right.and_then(position).or_else(|| position(left)),
        _ => position(left).or_else(|| right.filter(|_| commutes(step)).and_then(position)),
    }
}

/// Chooses a register from `vectors` for each step. No other step uses the
/// register of a `steady` step.
fn assigned(
    steps: &[Step],
    wanted: &[usize],
    vectors: &[Reg],
    steady: fn(&Step) -> bool,
) -> Option<Vec<Reg>> {
    let mut last = last_reads(steps, wanted);
    let mut free = vectors.to_vec();
    free.reverse();
    // Take these first. Steady steps run before the others, so no other step
    // may write to their registers.
    let mut kept = vec![];
    for (step, last) in steps.iter().zip(&mut last) {
        if steady(step) {
            kept.push(free.pop()?);
            *last = steps.len();
        }
    }
    let mut kept = kept.into_iter();
    let mut regs: Vec<Reg> = Vec::with_capacity(steps.len());
    for (at, &step) in steps.iter().enumerate() {
        let mut dying = vec![];
        let reused = if reads_none(step) {
            None
        } else {
            let Operands { left, right } = operands(step);
            dying.push(left);
            dying.extend(right.filter(|&right| right != left));
            dying.retain(|&read| last[read] == at);
            overwritten(step, &dying).map(|which| dying.remove(which))
        };
        let reg = match reused {
            Some(read) => regs[read],
            None if matches!(step, Step::Positive(_)) => return None,
            None if steady(&step) => kept.next()?,
            None => free.pop()?,
        };
        free.extend(dying.into_iter().map(|read| regs[read]));
        if last[at] == at {
            free.push(reg);
        }
        regs.push(reg);
    }
    Some(regs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use barb::float::{Float, Format::Binary64, Operation};
    use faun_machine::ir::ValueId;

    /// Adds the elements of `loads` lists and multiplies the sum by `steady`
    /// numbers.
    fn scaled_sum(loads: usize, steady: usize) -> Vec<Step> {
        let float = |operation, left, right| {
            let format = Binary64;
            Step::Float(Float { operation, format }, left, right)
        };
        let mut steps = vec![Step::Load(ValueId::at(0))];
        for load in 1..loads {
            let sum = steps.len() - 1;
            steps.push(Step::Load(ValueId::at(load)));
            steps.push(float(Operation::Add, sum, sum + 1));
        }
        for number in 0..steady {
            let sum = steps.len() - 1;
            steps.push(Step::Broadcast(ValueId::at(loads + number)));
            steps.push(float(Operation::Mul, sum, sum + 1));
        }
        steps
    }

    #[test]
    fn no_other_step_writes_the_register_of_a_steady_number() {
        let steps = scaled_sum(4, 2);
        let regs = assigned(&steps, &[steps.len() - 1], &VECTORS, is_steady).unwrap();
        for (at, step) in steps.iter().enumerate() {
            if matches!(step, Step::Broadcast(_)) {
                let writers = regs.iter().filter(|&&reg| reg == regs[at]);
                assert_eq!(writers.count(), 1);
            }
        }
    }

    #[test]
    fn shares_registers_where_steady_numbers_would_need_too_many() {
        let steps = scaled_sum(2, VECTORS.len());
        let assigned = |steady| assigned(&steps, &[steps.len() - 1], &VECTORS, steady);
        assert!(assigned(is_steady).is_none());
        assert!(assigned(|_| false).is_some());
    }
}
