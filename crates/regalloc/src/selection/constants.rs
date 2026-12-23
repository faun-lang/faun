//! Rematerialization of constants read outside the block that writes them.
//!
//! A constant kept across blocks occupies a register or a spill slot the
//! whole way, although a machine can write it in one instruction or fold it
//! into the instruction that reads it. A natural's fast path needs the
//! number only as an immediate, and only its fallback call needs it in a
//! register, so writing it before the branch writes it on both paths. A
//! constant read in a loop body is therefore written on each iteration
//! instead of being kept in a register from before the loop.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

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
        for at in 0..self.blocks.len() {
            for inst in self.blocks[BlockId::at(at)].instructions.clone() {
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
            let mut instructions = Vec::new();
            for inst in self.blocks[block].instructions.clone() {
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
        self.drop_unread(&written);
        self.sink_lone();
    }

    /// A target that folds a constant into its only reader's instruction
    /// finds the constant just before that reader.
    fn sink_lone(&mut self) {
        let reads = self.reads();
        for at in 0..self.blocks.len() {
            self.sink_in(BlockId::at(at), &reads);
        }
    }

    pub(super) fn reads(&self) -> Vec<usize> {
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

    fn sink_in(&mut self, block: BlockId, reads: &[usize]) {
        let mut original = self.blocks[block].instructions.clone();
        let operands: HashSet<VReg> = original
            .iter()
            .flat_map(|&inst| &self.operands[self.instructions[inst].operands.range()])
            .copied()
            .collect();
        let read_here: HashMap<VReg, InstId> = original
            .iter()
            .filter_map(|&inst| {
                let written = self.instructions[inst];
                let result = written.result?;
                (written.opcode == Opcode::Constant
                    && matches!(written.immediate, Immediate::Integer(_))
                    && reads[result.index()] == 1)
                    .then_some((result, inst))
            })
            .filter(|(value, _)| operands.contains(value))
            .collect();
        if read_here.is_empty() {
            return;
        }
        self.delay_steps(&mut original, reads, &read_here);
        let moved: HashSet<InstId> = read_here.values().copied().collect();
        let mut instructions = Vec::with_capacity(original.len());
        for inst in original {
            if moved.contains(&inst) {
                continue;
            }
            let writes: Vec<InstId> = self.operands[self.instructions[inst].operands.range()]
                .iter()
                .filter_map(|operand| read_here.get(operand).copied())
                .collect();
            self.place(&mut instructions, writes);
            instructions.push(inst);
        }
        self.blocks[block].instructions = instructions;
    }

    fn delay_steps(
        &self,
        order: &mut [InstId],
        reads: &[usize],
        constants: &HashMap<VReg, InstId>,
    ) {
        // A step can overwrite its input if the next instruction reads it
        // first. The constant will follow the step when we place writes.
        for at in 1..order.len() {
            let step = self.instructions[order[at - 1]];
            if !matches!(step.opcode, Opcode::Add | Opcode::Subtract) {
                continue;
            }
            let [old, amount] = self.operands[step.operands.range()] else {
                continue;
            };
            let next = self.instructions[order[at]];
            let args = &self.operands[next.operands.range()];
            if matches!(
                next.opcode,
                Opcode::Add | Opcode::Subtract | Opcode::Multiply
            ) && reads[old.index()] == 2
                && constants.contains_key(&amount)
                && args.contains(&old)
                && step.result.is_some_and(|result| !args.contains(&result))
            {
                order.swap(at - 1, at);
            }
        }
    }

    /// Stores of a call's arguments or a return's results must stay just
    /// before the call or return they are for.
    fn place(&self, instructions: &mut Vec<InstId>, writes: Vec<InstId>) {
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
        let values = self.operands[range.range()].to_vec();
        if !values.iter().any(|value| elsewhere(value).is_some()) {
            return None;
        }
        let mut read = Vec::with_capacity(values.len());
        for value in values {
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

    fn drop_unread(&mut self, written: &Written) {
        let mut read = vec![false; self.widths.len()];
        for block in &self.blocks {
            for &inst in &block.instructions {
                for &operand in &self.operands[self.instructions[inst].operands.range()] {
                    read[operand.index()] = true;
                }
            }
            if let Some(Terminator::Branch { condition, .. }) = block.terminator {
                read[condition.index()] = true;
            }
            for range in passed_ranges(block.terminator) {
                for &value in &self.operands[range.range()] {
                    read[value.index()] = true;
                }
            }
        }
        // Every instruction belongs to a block.
        let old = std::mem::take(&mut self.instructions);
        let mut instructions: Pool<InstId, Inst<X>> = Pool::default();
        for block in &mut self.blocks {
            block.instructions = block
                .instructions
                .iter()
                .filter(|&&inst| {
                    old[inst]
                        .result
                        .is_none_or(|result| read[result.index()] || !written.contains_key(&result))
                })
                .map(|&inst| instructions.push(old[inst]))
                .collect();
        }
        self.instructions = instructions;
    }
}

fn passed_ranges<R: Register>(terminator: Option<Terminator<R>>) -> Vec<Range> {
    match terminator {
        Some(Terminator::Jump { args, .. }) => vec![args],
        Some(Terminator::Branch {
            then_args,
            else_args,
            ..
        }) => vec![then_args, else_args],
        Some(Terminator::Return { values, .. }) => vec![values],
        Some(Terminator::Halt) | None => Vec::new(),
    }
}
