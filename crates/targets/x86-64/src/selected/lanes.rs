//! The registers of a batch, chosen where it is selected so that
//! it is known to need no more than there are.

use faun_machine::ir::Binary;
use faun_machine::ir::byte_lanes::{Chunk, Step};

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
pub(in crate::selected) fn registers(chunk: &Chunk) -> Option<Vec<Reg>> {
    let assigned = |steady| assigned(&chunk.steps, chunk.stored, steady);
    let steady = chunk.format.and_then(|_| assigned(true));
    steady.or_else(|| assigned(false))
}

/// The last step to read each of `steps`, itself where none does, and one
/// past them all for the stored one.
fn last_reads(steps: &[Step], stored: usize) -> Vec<usize> {
    let mut last: Vec<usize> = (0..steps.len()).collect();
    for (at, &step) in steps.iter().enumerate() {
        if !reads_none(step) {
            let Operands { left, right } = operands(step);
            last[left] = at;
            last[right.unwrap_or(left)] = at;
        }
    }
    last[stored] = steps.len();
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

fn assigned(steps: &[Step], stored: usize, steady: bool) -> Option<Vec<Reg>> {
    let mut last = last_reads(steps, stored);
    let mut free = VECTORS.to_vec();
    free.reverse();
    // Taken before any other, so that no step writes one before it is set.
    let mut kept = vec![];
    if steady {
        for (step, last) in steps.iter().zip(&mut last) {
            if matches!(step, Step::Broadcast(_)) {
                kept.push(free.pop()?);
                *last = steps.len();
            }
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
            None if matches!(step, Step::Broadcast(_)) => kept.next().or_else(|| free.pop())?,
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
        let regs = assigned(&steps, steps.len() - 1, true).unwrap();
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
        assert!(assigned(&steps, steps.len() - 1, true).is_none());
        assert!(assigned(&steps, steps.len() - 1, false).is_some());
    }
}
