//! Rematerialization of constants read outside the block that writes them.
//!
//! A constant kept across blocks occupies a register or a spill slot the
//! whole way, although a machine can write it in one instruction or fold it
//! into the instruction that reads it. A natural's fast path needs the
//! number only as an immediate, and only its fallback call needs it in a
//! register, so writing it before the branch writes it on both paths. A
//! constant read in a loop body is therefore written on each iteration
//! instead of being kept in a register from before the loop.

use super::{Draft, Immediate, Inst, Opcode, append};
use crate::Register;
use crate::registers::{BlockId, InstId, Terminator, VReg};
use barb::index::{Pool, Range};

#[derive(Clone, Copy)]
struct Constant {
    home: BlockId,
    number: u64,
}

/// The constant that writes each value, by value. A value past its end was
/// written since.
struct Written(Vec<Option<Constant>>);

impl Written {
    fn get(&self, value: VReg) -> Option<Constant> {
        self.0.get(value.index()).copied().flatten()
    }

    /// The number `value` is where another block than `block` writes it.
    fn elsewhere(&self, value: VReg, block: BlockId) -> Option<u64> {
        let constant = self.get(value)?;
        (constant.home != block).then_some(constant.number)
    }
}

/// A constant written again just before one reader.
#[derive(Clone, Copy)]
struct LocalCopy {
    of: VReg,
    value: VReg,
    write: InstId,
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
            for position in 0..self.blocks[BlockId::at(at)].instructions.len() {
                let inst = self.blocks[BlockId::at(at)].instructions[position];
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
        let mut written = Written(vec![None; self.widths.len()]);
        let mut any = false;
        for (home, block) in self.blocks.iter_enumerated() {
            for &inst in &block.instructions {
                let inst = self.instructions[inst];
                if let (Opcode::Constant, Immediate::Integer(number), Some(result)) =
                    (inst.opcode, inst.immediate, inst.result)
                {
                    written.0[result.index()] = Some(Constant { home, number });
                    any = true;
                }
            }
        }
        if !any {
            return;
        }
        let mut copies = Vec::new();
        for at in 0..self.blocks.len() {
            let block = BlockId::at(at);
            // Each copy goes just before its reader, where a target can fold
            // the constant into the instruction reading it.
            let read = std::mem::take(&mut self.blocks[block].instructions);
            let mut instructions = Vec::with_capacity(read.len());
            for inst in read {
                let operands = self.instructions[inst].operands;
                if let Some(operands) = self.rewritten(block, operands, &written, &mut copies) {
                    self.instructions[inst].operands = operands;
                    self.place(&mut instructions, copies.iter().map(|copy| copy.write));
                    copies.clear();
                }
                instructions.push(inst);
            }
            if let Some(terminator) = self.blocks[block].terminator {
                let terminator = self.terminator(block, terminator, &written, &mut copies);
                self.blocks[block].terminator = Some(terminator);
                self.place(&mut instructions, copies.iter().map(|copy| copy.write));
                copies.clear();
            }
            self.blocks[block].instructions = instructions;
        }
        // Dropping a constant changes no count, as it reads nothing.
        let reads = self.reads();
        self.drop_unread(&written, &reads);
        self.sink_lone(&reads);
    }

    /// A target that folds a constant into its only reader's instruction
    /// finds the constant just before that reader. An instruction reads only
    /// the constants of its own block.
    fn sink_lone(&mut self, reads: &[usize]) {
        let mut lone = vec![None; self.widths.len()];
        for block in &self.blocks {
            for &id in &block.instructions {
                let inst = self.instructions[id];
                if let (Opcode::Constant, Immediate::Integer(_), Some(result)) =
                    (inst.opcode, inst.immediate, inst.result)
                    && reads[result.index()] == 1
                {
                    lone[result.index()] = Some(id);
                }
            }
        }
        let mut sunk = vec![false; self.widths.len()];
        for at in 0..self.blocks.len() {
            self.sink_in(BlockId::at(at), &lone, &mut sunk);
        }
    }

    /// `sunk` is set for each value of `lone` an instruction reads.
    fn sink_in(&mut self, block: BlockId, lone: &[Option<InstId>], sunk: &mut [bool]) {
        let mut any = false;
        for &inst in &self.blocks[block].instructions {
            for value in &self.operands[self.instructions[inst].operands.range()] {
                if lone[value.index()].is_some() {
                    sunk[value.index()] = true;
                    any = true;
                }
            }
        }
        if !any {
            return;
        }
        let original = std::mem::take(&mut self.blocks[block].instructions);
        let mut instructions = Vec::with_capacity(original.len());
        for id in original {
            let inst = self.instructions[id];
            if inst.result.is_some_and(|result| sunk[result.index()]) {
                continue;
            }
            let operands = &self.operands[inst.operands.range()];
            let writes = operands.iter().filter_map(|value| lone[value.index()]);
            self.place(&mut instructions, writes);
            instructions.push(id);
        }
        self.blocks[block].instructions = instructions;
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

    /// Stores of a call's arguments or a return's results must stay just
    /// before the call or return they are for.
    fn place(&self, instructions: &mut Vec<InstId>, writes: impl Iterator<Item = InstId>) {
        let end = instructions.len();
        instructions.extend(writes);
        if instructions.len() == end {
            return;
        }
        let is_store = |&inst: &InstId| {
            let opcode = self.instructions[inst].opcode;
            matches!(opcode, Opcode::StoreOutgoing | Opcode::StoreIncoming)
        };
        let stores = instructions[..end]
            .iter()
            .rev()
            .take_while(|inst| is_store(inst));
        let start = end - stores.count();
        instructions[start..].rotate_left(end - start);
    }

    fn terminator(
        &mut self,
        block: BlockId,
        terminator: Terminator<R>,
        written: &Written,
        copies: &mut Vec<LocalCopy>,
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
        copies: &mut Vec<LocalCopy>,
    ) -> Option<Range> {
        if !(self.operands[range.range()].iter())
            .any(|&value| written.elsewhere(value, block).is_some())
        {
            return None;
        }
        let mut read = self.operands[range.range()].to_vec();
        for value in &mut read {
            let Some(number) = written.elsewhere(*value, block) else {
                continue;
            };
            if let Some(copy) = copies.iter().find(|copy| copy.of == *value) {
                *value = copy.value;
                continue;
            }
            let mine = VReg::at(self.widths.len());
            self.widths.push(self.widths[value.index()]);
            let write = self.instructions.push(Inst {
                opcode: Opcode::Constant,
                result: Some(mine),
                operands: Range::EMPTY,
                immediate: Immediate::Integer(number),
                at: faun_machine::ir::Line::default(),
            });
            copies.push(LocalCopy {
                of: *value,
                value: mine,
                write,
            });
            *value = mine;
        }
        Some(append(&mut self.operands, &read))
    }

    fn drop_unread(&mut self, written: &Written, reads: &[usize]) {
        // Every instruction belongs to a block.
        let old = std::mem::take(&mut self.instructions);
        let mut instructions: Pool<InstId, Inst<X>> = Pool::default();
        for block in &mut self.blocks {
            block.instructions = block
                .instructions
                .iter()
                .filter(|&&inst| {
                    old[inst].result.is_none_or(|result| {
                        reads[result.index()] > 0 || written.get(result).is_none()
                    })
                })
                .map(|&inst| instructions.push(old[inst]))
                .collect();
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
