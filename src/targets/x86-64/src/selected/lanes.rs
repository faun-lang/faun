//! The registers of a batch of bytes, chosen where it is selected so that
//! it is known to need no more than there are.

use faun_machine::ir::Binary;
use faun_machine::ir::byte_lanes::{Chunk, Step};

use super::VECTORS;
use crate::machine::{Packed, Reg, Words};

/// The steps an instruction reads, the one it overwrites first.
pub(in crate::selected) struct Operands {
    pub(in crate::selected) left: usize,
    pub(in crate::selected) right: Option<usize>,
}

pub(in crate::selected) fn operands(step: Step) -> Operands {
    let (left, right) = match step {
        Step::Binary(_, left, right) => (left, Some(right)),
        // What is less is what the other is more than.
        Step::Less(left, right) => (right, Some(left)),
        Step::Shift(_, value, _) => (value, None),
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
    matches!(step, Step::Load(_) | Step::Broadcast(_) | Step::Constant(_))
}

/// The register each step of `chunk` leaves its lanes in, where there are
/// enough. A step overwrites an operand nothing later reads, and otherwise
/// a copy of its left one.
pub(in crate::selected) fn registers(chunk: &Chunk) -> Option<Vec<Reg>> {
    let mut last: Vec<usize> = (0..chunk.steps.len()).collect();
    for (at, &step) in chunk.steps.iter().enumerate() {
        if !reads_none(step) {
            let Operands { left, right } = operands(step);
            last[left] = at;
            last[right.unwrap_or(left)] = at;
        }
    }
    last[chunk.stored] = chunk.steps.len();
    let mut free = VECTORS.to_vec();
    free.reverse();
    let mut regs: Vec<Reg> = Vec::with_capacity(chunk.steps.len());
    for (at, &step) in chunk.steps.iter().enumerate() {
        let mut dying = vec![];
        let reused = if reads_none(step) {
            None
        } else {
            let Operands { left, right } = operands(step);
            dying.extend(
                [Some(left), right.filter(|&right| right != left)]
                    .into_iter()
                    .flatten(),
            );
            dying.retain(|&read| last[read] == at);
            let reused = dying
                .iter()
                .position(|&read| read == left || commutes(step));
            reused.map(|which| dying.remove(which))
        };
        let reg = match reused {
            Some(read) => regs[read],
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
