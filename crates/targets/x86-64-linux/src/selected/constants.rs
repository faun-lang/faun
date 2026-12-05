//! A constant read in a block other than the one that writes it, written
//! again in the block that reads it.
//!
//! Lowering writes a constant where it is first wanted, and an arm or a join
//! further on reads it from there. Held across blocks it takes a register
//! the whole way, or a slot it is put in and read back from, for a number a
//! machine writes in one instruction where it is wanted, or takes into the
//! instruction that reads it. A natural's fast path adds one with the one
//! in the instruction, and only the call it falls back to wants the number
//! in a register; written before the branch, it is written on both ways.
//!
//! So each instruction reading a constant written in another block writes
//! its own just before it, where a target can take it into the instruction,
//! and a constant nothing reads any more is dropped. A constant read in a
//! loop's body is then written on each way round rather than held from
//! before the loop: one instruction, or none where it is taken into the
//! one reading it, for a register kept the whole way.

use rustc_hash::FxHashMap as HashMap;

use super::{BlockId, Immediate, Inst, InstId, Opcode, Selector, Terminator, VReg, append};
use barb::index::{Pool, Range};

/// Each constant's block and number.
type Written = HashMap<VReg, (BlockId, u64)>;

/// What one reader writes of others' constants: the value it writes for
/// each, and the instructions writing them.
#[derive(Default)]
struct LocalCopies {
    values: HashMap<VReg, VReg>,
    writes: Vec<InstId>,
}

impl Selector<'_> {
    /// Write each constant again just before each reader in another block.
    pub(super) fn rematerialize(&mut self) {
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
            // Each reader's own write stands just before it, where a target
            // takes a constant into the instruction reading it.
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

    /// Move each constant one reader alone reads, in the same block, to
    /// just before that reader: where a target takes it into the reader's
    /// instruction, it finds it there to take back.
    fn sink_lone(&mut self) {
        let reads = self.reads();
        for at in 0..self.blocks.len() {
            self.sink_in(BlockId::at(at), &reads);
        }
    }

    /// How many times each value is read, by instructions and ways out.
    fn reads(&self) -> Vec<usize> {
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

    /// [`Self::sink_lone`] in `block`. Only a constant a reader in the
    /// block reads moves: one read by the block's way out stays.
    fn sink_in(&mut self, block: BlockId, reads: &[usize]) {
        let original = self.blocks[block].instructions.clone();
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
            .filter(|(value, _)| {
                original.iter().any(|&inst| {
                    self.operands[self.instructions[inst].operands.range()].contains(value)
                })
            })
            .collect();
        if read_here.is_empty() {
            return;
        }
        let moved: Vec<InstId> = read_here.values().copied().collect();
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

    /// Put `writes` at the end of `instructions`, before any run of stores
    /// of a call's arguments or a return's results ending them: those stand
    /// just before the call or return they are for.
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

    /// `terminator` reading this block's own constants.
    fn terminator(
        &mut self,
        block: BlockId,
        terminator: Terminator,
        written: &Written,
        copies: &mut LocalCopies,
    ) -> Terminator {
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
                // A condition is worked out, never a constant a branch
                // tests, so it stays as it is.
                Terminator::Branch {
                    condition,
                    allowed,
                    then_target,
                    then_args: edge(self, then_args),
                    else_target,
                    else_args: edge(self, else_args),
                }
            }
            Terminator::Return { values, registers } => Terminator::Return {
                values: edge(self, values),
                registers,
            },
            Terminator::Halt => Terminator::Halt,
        }
    }

    /// `range` with each constant written in another block read from this
    /// block's own instead, where it holds one.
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
            }));
            copies.values.insert(value, mine);
            read.push(mine);
        }
        Some(append(&mut self.operands, &read))
    }

    /// Drop each constant in `written` that nothing reads.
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
        // Every instruction belongs to a block: those kept are numbered
        // again, in the order the blocks hold them.
        let old = std::mem::take(&mut self.instructions);
        let mut instructions: Pool<InstId, Inst> = Pool::default();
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

/// The ranges of values `terminator` hands on or returns.
fn passed_ranges(terminator: Option<Terminator>) -> Vec<Range> {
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
