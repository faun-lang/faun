//! Branches on one comparison after another where a condition joins several.
//!
//! A pass that asks several things at once, such as whether every index a
//! loop reaches is in range, joins their answers with `&` or `|`. Each
//! answer then has to be written as a number, joined and tested. Asked in
//! turn, each is a comparison and a conditional jump:
//!
//! ```text
//!   a = x < y                    if x < y then next else no
//!   b = z < w                  next:
//!   if a & b then yes else no    if z < w then yes else no
//! ```
//!
//! What the comparisons read is worked out before the first, as it was.
//! Only comparisons nothing else reads are asked in turn, since any other
//! has to be written as a number all the same.

use super::Opcode;
use super::select::{Machine, Selector};
use crate::registers::{BlockId, InstId, Terminator, VReg};
use barb::index::Range;

/// A condition nothing but its branch reads.
pub(super) enum Asked {
    /// Whether a comparison holds.
    One(InstId),
    /// Whether both do.
    Both(Box<[Self; 2]>),
    /// Whether either does.
    Either(Box<[Self; 2]>),
}

impl Asked {
    /// How many blocks it takes past the first to ask it in turn.
    pub(super) fn joins(&self) -> usize {
        match self {
            Self::One(_) => 0,
            Self::Both(asked) | Self::Either(asked) => {
                1 + asked.iter().map(Self::joins).sum::<usize>()
            }
        }
    }
}

impl<M: Machine> Selector<'_, M> {
    /// `condition` as the comparisons it joins, where `block` works it out
    /// for its branch alone. The block then holds none of them.
    pub(super) fn take_asked(&mut self, block: BlockId, condition: VReg) -> Option<Asked> {
        let mut taken = Vec::new();
        let asked = self.asked(block, condition, &mut taken)?;
        if asked.joins() == 0 {
            return None;
        }
        self.draft.blocks[block]
            .instructions
            .retain(|inst| !taken.contains(inst));
        Some(asked)
    }

    fn asked(&self, block: BlockId, condition: VReg, taken: &mut Vec<InstId>) -> Option<Asked> {
        if self.uses.get(condition.index()) != Some(&1) {
            return None;
        }
        let written = &self.draft.blocks[block].instructions;
        let &id = written
            .iter()
            .rev()
            .find(|&&id| self.draft.instructions[id].result == Some(condition))?;
        let inst = self.draft.instructions[id];
        taken.push(id);
        let join = match inst.opcode {
            Opcode::Equal | Opcode::Below => return Some(Asked::One(id)),
            Opcode::And => Asked::Both,
            Opcode::Or => Asked::Either,
            _ => return None,
        };
        let &[left, right] = &self.draft.operands[inst.operands.range()] else {
            return None;
        };
        let left = self.asked(block, left, taken)?;
        let right = self.asked(block, right, taken)?;
        Some(join(Box::new([left, right])))
    }

    /// End `block` by going to `yes` where what is `asked` holds, and
    /// otherwise to `no`, asking all but the first comparison in `nexts`.
    pub(super) fn ask(
        &mut self,
        block: BlockId,
        nexts: &[BlockId],
        asked: &Asked,
        [yes, no]: [BlockId; 2],
    ) {
        let ([first, second], both) = match asked {
            &Asked::One(comparison) => {
                self.draft.blocks[block].instructions.push(comparison);
                let condition = self.draft.instructions[comparison]
                    .result
                    .expect("a comparison has an answer");
                self.branch(block, condition, [yes, no]);
                return;
            }
            Asked::Both(asked) => (&**asked, true),
            Asked::Either(asked) => (&**asked, false),
        };
        let (before, after) = nexts.split_at(first.joins());
        let (&next, after) = after.split_first().expect("a block for each join");
        self.ask(
            block,
            before,
            first,
            if both { [next, no] } else { [yes, next] },
        );
        self.ask(next, after, second, [yes, no]);
    }

    /// End `block` by going to `yes` where `condition` is not zero, and
    /// otherwise to `no`.
    pub(super) fn branch(&mut self, block: BlockId, condition: VReg, [yes, no]: [BlockId; 2]) {
        self.terminate(
            block,
            Terminator::Branch {
                condition,
                allowed: M::GPRS,
                then_target: yes,
                then_args: Range::EMPTY,
                else_target: no,
                else_args: Range::EMPTY,
            },
        );
    }
}
