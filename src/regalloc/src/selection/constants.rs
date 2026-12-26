//! Rematerialization of constants read outside the block that writes them.
//!
//! A constant kept across blocks occupies a register or a spill slot the
//! whole way, although a machine can write it in one instruction or fold it
//! into the instruction that reads it. A natural's fast path needs the
//! number only as an immediate, and only its fallback call needs it in a
//! register, so writing it before the branch writes it on both paths. A
//! constant read in a loop body is therefore written on each iteration
//! instead of being kept in a register from before the loop.

use rustc_hash::FxHashMap as HashMap;

use super::{Draft, Immediate, Inst, Opcode, append};
use crate::Register;
use crate::registers::{BlockId, InstId, Terminator, VReg};
use barb::index::{Pool, Range};

type Written = HashMap<VReg, (BlockId, u64)>;

#[derive(Default)]
struct LocalCopies {
    values: HashMap<VReg, VReg>,
    writes: Vec<InstId>,
}

impl<X: Copy + Eq, R: Register> Draft<X, R> {
    /// A commutative instruction reads a constant as its right operand,
    /// which is where a target takes an immediate, and its left operand is
    /// the one an instruction that overwrites its operand overwrites.
    pub fn constants_right(&mut self) {
        let mut constant = vec![false; self.widths.len()];
        for block in &self.blocks {
            for &inst in &block.instructions {
                let inst = self.instructions[inst];
                if let (Opcode::Constant, Immediate::Integer(_), Some(result)) =
                    (inst.opcode, inst.immediate, inst.result)
                {
                    constant[result.index()] = true;
                }
            }
        }
        for block in &self.blocks {
            for &inst in &block.instructions {
                let Inst {
                    opcode, operands, ..
                } = self.instructions[inst];
                if !matches!(
                    opcode,
                    Opcode::Add
                        | Opcode::Multiply
                        | Opcode::And
                        | Opcode::Or
                        | Opcode::Xor
                        | Opcode::Equal
                ) {
                    continue;
                }
                if let [left, right] = self.operands[operands.range()]
                    && constant[left.index()]
                    && !constant[right.index()]
                {
                    self.instructions[inst].operands = append(&mut self.operands, &[right, left]);
                }
            }
        }
    }

    pub fn rematerialize(&mut self) {
        let mut written = Written::default();
        for (id, block) in self.blocks.iter_enumerated() {
            for &inst in &block.instructions {
                let inst = self.instructions[inst];
                if let (Opcode::Constant, Immediate::Integer(number), Some(result)) =
                    (inst.opcode, inst.immediate, inst.result)
                {
                    written.insert(result, (id, number));
                }
            }
        }
        if written.is_empty() {
            return;
        }
        for at in 0..self.blocks.len() {
            let block = BlockId::at(at);
            // Each copy goes just before its reader, where a target can fold
            // the constant into the instruction reading it.
            let original = std::mem::take(&mut self.blocks[block].instructions);
            let mut instructions = Vec::with_capacity(original.len());
            for inst in original {
                let mut copies = LocalCopies::default();
                let operands = self.instructions[inst].operands;
                if let Some(operands) = self.rewritten(block, operands, &written, &mut copies) {
                    self.instructions[inst].operands = operands;
                }
                self.place(&mut instructions, copies.writes);
                instructions.push(inst);
            }
            if let Some(terminator) = self.blocks[block].terminator {
                let mut copies = LocalCopies::default();
                let terminator = self.terminator(block, terminator, &written, &mut copies);
                self.blocks[block].terminator = Some(terminator);
                self.place(&mut instructions, copies.writes);
            }
            self.blocks[block].instructions = instructions;
        }
        // Dropping an unread constant removes no reads.
        let reads = self.reads();
        self.drop_unread(&written, &reads);
        self.sink_lone(&reads);
    }

    /// A target that folds a constant into its only reader's instruction
    /// finds the constant just before that reader.
    fn sink_lone(&mut self, reads: &[usize]) {
        let mut read_in = vec![None; reads.len()];
        let mut moved = vec![None; reads.len()];
        for (id, block) in self.blocks.iter_enumerated() {
            for &inst in &block.instructions {
                for &operand in &self.operands[self.instructions[inst].operands.range()] {
                    read_in[operand.index()] = Some(id);
                }
            }
        }
        for at in 0..self.blocks.len() {
            let id = BlockId::at(at);
            let mut any = false;
            for &inst in &self.blocks[id].instructions {
                let written = self.instructions[inst];
                if let (Opcode::Constant, Immediate::Integer(_), Some(result)) =
                    (written.opcode, written.immediate, written.result)
                    && reads[result.index()] == 1
                    && read_in[result.index()] == Some(id)
                {
                    moved[result.index()] = Some(inst);
                    any = true;
                }
            }
            // A moved value has just one reader, in this block, so its
            // entry can't affect any later block.
            if any {
                self.sink_in(id, &moved);
            }
        }
    }

    #[must_use]
    pub fn reads(&self) -> Vec<usize> {
        let mut reads = vec![0usize; self.widths.len()];
        for block in &self.blocks {
            for &inst in &block.instructions {
                for &operand in &self.operands[self.instructions[inst].operands.range()] {
                    reads[operand.index()] += 1;
                }
            }
            if let Some(Terminator::Branch { condition, .. }) = block.terminator {
                reads[condition.index()] += 1;
            }
            for range in passed_ranges(block.terminator) {
                for &value in &self.operands[range.range()] {
                    reads[value.index()] += 1;
                }
            }
        }
        reads
    }

    fn sink_in(&mut self, block: BlockId, moved: &[Option<InstId>]) {
        let original = &self.blocks[block].instructions;
        let mut instructions = Vec::with_capacity(original.len());
        for &inst in original {
            let instruction = self.instructions[inst];
            if instruction
                .result
                .is_some_and(|r| moved[r.index()] == Some(inst))
            {
                continue;
            }
            let writes = self.operands[instruction.operands.range()]
                .iter()
                .filter_map(|operand| moved[operand.index()]);
            self.place(&mut instructions, writes);
            instructions.push(inst);
        }
        self.blocks[block].instructions = instructions;
    }

    /// Stores of a call's arguments or a return's results must stay just
    /// before the call or return they are for.
    fn place(&self, instructions: &mut Vec<InstId>, writes: impl IntoIterator<Item = InstId>) {
        let mut writes = writes.into_iter().peekable();
        if writes.peek().is_none() {
            return;
        }
        let mut at = instructions.len();
        while at > 0
            && matches!(
                self.instructions[instructions[at - 1]].opcode,
                Opcode::StoreOutgoing | Opcode::StoreIncoming
            )
        {
            at -= 1;
        }
        instructions.splice(at..at, writes);
    }

    fn terminator(
        &mut self,
        block: BlockId,
        terminator: Terminator<R>,
        written: &Written,
        copies: &mut LocalCopies,
    ) -> Terminator<R> {
        let mut edge = |selector: &mut Self, range: Range| {
            selector
                .rewritten(block, range, written, copies)
                .unwrap_or(range)
        };
        match terminator {
            Terminator::Jump { target, args } => Terminator::Jump {
                target,
                args: edge(self, args),
            },
            Terminator::Branch {
                condition,
                allowed,
                then_target,
                then_args,
                else_target,
                else_args,
            } => {
                // A condition is always computed, never a constant, so it is
                // left as it is.
                Terminator::Branch {
                    condition,
                    allowed,
                    then_target,
                    then_args: edge(self, then_args),
                    else_target,
                    else_args: edge(self, else_args),
                }
            }
            Terminator::Return {
                values,
                registers,
                becomes,
            } => Terminator::Return {
                values: edge(self, values),
                registers,
                becomes,
            },
            Terminator::Halt => Terminator::Halt,
        }
    }

    fn rewritten(
        &mut self,
        block: BlockId,
        range: Range,
        written: &Written,
        copies: &mut LocalCopies,
    ) -> Option<Range> {
        let elsewhere = |value: &VReg| written.get(value).filter(|&&(home, _)| home != block);
        let values = &self.operands[range.range()];
        if !values.iter().any(|value| elsewhere(value).is_some()) {
            return None;
        }
        let mut read = Vec::with_capacity(values.len());
        for &value in values {
            let Some(&(_, number)) = elsewhere(&value) else {
                read.push(value);
                continue;
            };
            if let Some(&mine) = copies.values.get(&value) {
                read.push(mine);
                continue;
            }
            let mine = VReg::at(self.widths.len());
            self.widths.push(self.widths[value.index()]);
            copies.writes.push(self.instructions.push(Inst {
                opcode: Opcode::Constant,
                result: Some(mine),
                operands: Range::EMPTY,
                immediate: Immediate::Integer(number),
                at: faun_machine::ir::Line::default(),
            }));
            copies.values.insert(value, mine);
            read.push(mine);
        }
        Some(append(&mut self.operands, &read))
    }

    fn drop_unread(&mut self, written: &Written, reads: &[usize]) {
        let old = std::mem::take(&mut self.instructions);
        let mut instructions: Pool<InstId, Inst<X>> = Pool::with_capacity(old.len());
        for block in &mut self.blocks {
            block.instructions.retain_mut(|inst| {
                let instruction = old[*inst];
                if instruction
                    .result
                    .is_some_and(|r| reads[r.index()] == 0 && written.contains_key(&r))
                {
                    return false;
                }
                *inst = instructions.push(instruction);
                true
            });
        }
        self.instructions = instructions;
    }
}

const fn passed_ranges<R: Register>(terminator: Option<Terminator<R>>) -> [Range; 2] {
    match terminator {
        Some(Terminator::Jump { args, .. }) => [args, Range::EMPTY],
        Some(Terminator::Branch {
            then_args,
            else_args,
            ..
        }) => [then_args, else_args],
        Some(Terminator::Return { values, .. }) => [values, Range::EMPTY],
        Some(Terminator::Halt) | None => [Range::EMPTY; 2],
    }
}
