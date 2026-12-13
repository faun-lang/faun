//! Keep a pair of bytes live until its sum is available.

use faun_machine::ir::Width;
use rustc_hash::FxHashMap;

use crate::Register;
use crate::registers::{BlockId, InstId, VReg};

use super::{Draft, Immediate, Inst, Opcode};

impl<X: Copy + Eq, R: Register> Draft<X, R> {
    /// Place a narrow sum where its last uses can free both operands.
    pub fn schedule_byte_sums(&mut self, scaled: X, preheaders: &[Option<BlockId>]) {
        let reads = self.reads();
        for (at, preheader) in preheaders.iter().enumerate() {
            if preheader.is_some() {
                self.schedule_sums_in(BlockId::at(at), scaled, &reads);
            }
        }
    }

    fn schedule_sums_in(&mut self, block: BlockId, scaled: X, reads: &[usize]) {
        let operations = &self.blocks[block].instructions;
        let mut available = FxHashMap::default();
        let mut reordered = Vec::new();
        let mut last_load = 0;
        let mut bytes = 0;
        for (at, &id) in operations.iter().enumerate() {
            let inst = self.instructions[id];
            match inst.opcode {
                Opcode::Load => {
                    last_load = at;
                    if let Some(value) = byte_load(&inst) {
                        available.insert(value, at);
                        bytes += 1;
                    }
                }
                op if op == Opcode::Add || op == Opcode::Target(scaled) => {
                    if let Some((result, operands)) = self.byte_sum(inst, &available, reads) {
                        let where_ready = if bytes >= 4 && operands < last_load {
                            reordered.push(Placement {
                                from: at,
                                after: operands,
                                id,
                            });
                            operands
                        } else {
                            at
                        };
                        available.insert(result, where_ready);
                    }
                }
                op if intervenes(&op) => {
                    available.clear();
                    bytes = 0;
                }
                _ => {}
            }
        }
        if !reordered.is_empty() {
            self.blocks[block].instructions = schedule(operations, reordered);
        }
    }

    fn byte_sum(
        &self,
        inst: Inst<X>,
        available: &FxHashMap<VReg, usize>,
        reads: &[usize],
    ) -> Option<(VReg, usize)> {
        let result = inst.result?;
        let &[left, right] = &self.operands[inst.operands.range()] else {
            return None;
        };
        if self.widths[result.index()] > 16 || reads[left.index()] != 1 || reads[right.index()] != 1
        {
            return None;
        }
        Some((
            result,
            (*available.get(&left)?).max(*available.get(&right)?),
        ))
    }
}

const fn intervenes<X>(op: &Opcode<X>) -> bool {
    !matches!(
        op,
        Opcode::Add
            | Opcode::Subtract
            | Opcode::Monus
            | Opcode::Multiply
            | Opcode::Constant
            | Opcode::Shift
            | Opcode::Convert
            | Opcode::DataAddress
    )
}

const fn byte_load<X>(inst: &Inst<X>) -> Option<VReg> {
    if matches!(
        inst.immediate,
        Immediate::Memory {
            width: Width::Byte,
            ..
        }
    ) {
        inst.result
    } else {
        None
    }
}

struct Placement {
    from: usize,
    after: usize,
    id: InstId,
}

fn schedule(original: &[InstId], placements: Vec<Placement>) -> Vec<InstId> {
    let mut after = vec![Vec::new(); original.len()];
    let mut removed = vec![false; original.len()];
    for placement in placements {
        removed[placement.from] = true;
        after[placement.after].push(placement.id);
    }
    let mut order = Vec::with_capacity(original.len());
    for (at, &id) in original.iter().enumerate() {
        if !removed[at] {
            order.push(id);
        }
        order.append(&mut after[at]);
    }
    order
}
