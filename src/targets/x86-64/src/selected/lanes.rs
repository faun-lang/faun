//! The registers of a batch, chosen where it is selected so that
//! it is known to need no more than there are.

use faun_machine::ir::Binary;
use faun_machine::ir::byte_lanes::{Chunk, Goal, Run, Step, Taken};

use super::VECTORS;
use crate::machine::{Packed, Reg, Words};

/// Zero for a batch that widens bytes, and what makes its lanes positive.
pub(in crate::selected) const ZERO: Reg = Reg::Xmm10;

/// The steps an instruction reads, the one it overwrites first.
pub(in crate::selected) struct Operands {
    pub(in crate::selected) left: usize,
    pub(in crate::selected) right: Option<usize>,
}

pub(in crate::selected) fn operands(step: Step) -> Operands {
    let (left, right) = match step {
        Step::Binary(_, left, right) | Step::Float(_, left, right) => (left, Some(right)),
        // What is less is what the other is more than.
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

/// The register each step of `chunk` leaves its lanes in, where there are
/// enough. A step overwrites an operand nothing later reads, and otherwise
/// a copy of its left one.
///
/// A number of float lanes that is the same in all of them has its register
/// to itself if it can, so that a loop may set it once.
pub(in crate::selected) fn registers(chunk: &Chunk, stored: usize) -> Option<Vec<Reg>> {
    let assigned = |steady| assigned(&chunk.steps, &[stored], &VECTORS, steady);
    let floats = |step: &Step| matches!(step, Step::Broadcast(_));
    let steady = chunk.format.and_then(|_| assigned(floats));
    steady.or_else(|| assigned(|_| false))
}

/// The most general registers a run of totals reads at once.
const MOST_TOTALED: usize = 10;

/// Every register the instruction for `chunk` writes, where there are enough
/// for it and the `read` registers it reads.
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

/// The registers of a run of totals, each set before its loop but those of
/// the steps that change.
pub(in crate::selected) struct Totaling {
    pub(in crate::selected) steps: Vec<Reg>,
    /// Where each total is kept.
    pub(in crate::selected) totals: Vec<Reg>,
    /// For each total of prefixes, what the terms of a batch add up to.
    pub(in crate::selected) within: Vec<Option<Reg>>,
    /// One in each lane, to add neighbours with.
    pub(in crate::selected) ones: Reg,
    pub(in crate::selected) weights: Option<Reg>,
    pub(in crate::selected) scratch: Reg,
}

/// Every vector register, those a batch prefers first.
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

/// Whether `step` gives the same lanes in every batch.
pub(in crate::selected) const fn is_steady(step: &Step) -> bool {
    matches!(step, Step::Broadcast(_) | Step::Constant(_))
}

impl Totaling {
    /// The registers of `run`, where there are enough.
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

    /// Every register the run writes.
    pub(in crate::selected) fn written(&self) -> Vec<Reg> {
        let mut written = self.steps.clone();
        written.extend(&self.totals);
        written.extend(self.within.iter().flatten());
        written.extend(self.weights);
        written.extend([self.ones, self.scratch]);
        written
    }
}

/// The last step to read each of `steps`, itself where none does, and one
/// past them all for those in `wanted`.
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

/// Which of the operands nothing later reads `step` overwrites, if any.
fn overwritten(step: Step, dying: &[usize]) -> Option<usize> {
    let Operands { left, right } = operands(step);
    let position = |wanted: usize| dying.iter().position(|&read| read == wanted);
    match step {
        // A float instruction names its result apart from its operands.
        // Replacing the right one lets it read that from memory.
        Step::Float(..) => right.and_then(position).or_else(|| position(left)),
        _ => position(left).or_else(|| right.filter(|_| commutes(step)).and_then(position)),
    }
}

/// Registers among `vectors` for the steps, with one to itself for each that
/// is `steady`.
fn assigned(
    steps: &[Step],
    wanted: &[usize],
    vectors: &[Reg],
    steady: fn(&Step) -> bool,
) -> Option<Vec<Reg>> {
    let mut last = last_reads(steps, wanted);
    let mut free = vectors.to_vec();
    free.reverse();
    // Taken before any other, so that no step writes one before it is set.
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

    /// A sum of `loads` lists of floats times `steady` numbers.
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
