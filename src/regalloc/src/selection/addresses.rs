//! Share the invariant part of several byte addresses without another counter.

use faun_machine::ir::{Offset, Program, ValueId, Width};
use rustc_hash::FxHashSet as Set;

use crate::Register;
use crate::registers::{BlockId, InstId, VReg};

use super::{Draft, Immediate, Inst, Opcode, append};

const MIN_LOADS: usize = 4;

type Definition = Option<(BlockId, Option<InstId>)>;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Base {
    address: VReg,
    start: VReg,
}

struct Read {
    load: InstId,
    sum: InstId,
    index: VReg,
    neighbor: Option<InstId>,
    immediate: Immediate,
    base: Base,
}

struct Block {
    id: BlockId,
    preheader: BlockId,
}

impl<X: Copy + Eq, R: Register> Draft<X, R> {
    /// An indexed byte load can read a precomputed base plus its original
    /// varying index. Both old base operands must go to save a register.
    pub fn share_byte_bases(&mut self, source: &Program, preheaders: &[Option<BlockId>]) {
        let blocks: Vec<_> = self
            .blocks
            .iter_enumerated()
            .filter_map(|(id, block)| {
                let preheader = preheaders.get(id.index()).copied().flatten()?;
                let loads = block
                    .instructions
                    .iter()
                    .filter(|&&id| indexed_byte(self.instructions[id]));
                (loads.take(MIN_LOADS).count() == MIN_LOADS).then_some(Block { id, preheader })
            })
            .collect();
        if blocks.is_empty() {
            return;
        }
        let counts = self.reads();
        let definitions = self.address_definitions();
        let mut removed = Set::default();
        for block in blocks {
            if let Some(mut reads) = self.shared_reads(&block, preheaders, &counts, &definitions) {
                for read in &mut reads {
                    self.fold_neighbor(source, read, &counts, &definitions);
                }
                self.share_base(block.preheader, &reads);
                removed.extend(reads.iter().map(|read| read.sum));
                removed.extend(reads.iter().filter_map(|read| read.neighbor));
            }
        }
        if !removed.is_empty() {
            self.drop_sums(&removed);
        }
    }

    fn shared_reads(
        &self,
        block: &Block,
        preheaders: &[Option<BlockId>],
        counts: &[usize],
        definitions: &[Definition],
    ) -> Option<Vec<Read>> {
        let in_loop = |value: VReg| {
            let (home, _) = definitions[value.index()]?;
            Some(preheaders.get(home.index()).copied().flatten() == Some(block.preheader))
        };
        let reads: Vec<_> = self.blocks[block.id]
            .instructions
            .iter()
            .filter_map(|&load| self.indexed_read(load, counts, definitions, in_loop))
            .collect();
        let base = reads.first()?.base;
        if base.address == base.start || reads.len() < MIN_LOADS {
            return None;
        }
        let all = counts[base.address.index()] == reads.len()
            && counts[base.start.index()] == reads.len();
        (all && reads.iter().all(|read| read.base == base)).then_some(reads)
    }

    fn indexed_read(
        &self,
        load: InstId,
        counts: &[usize],
        definitions: &[Definition],
        in_loop: impl Fn(VReg) -> Option<bool>,
    ) -> Option<Read> {
        let inst = self.instructions[load];
        if !indexed_byte(inst) {
            return None;
        }
        let &[address, offset] = &self.operands[inst.operands.range()] else {
            return None;
        };
        let (_, Some(sum)) = definitions[offset.index()]? else {
            return None;
        };
        let add = self.instructions[sum];
        if counts[offset.index()] != 1
            || add.opcode != Opcode::Add
            || add.immediate != Immediate::Bits(64)
            || in_loop(address)?
            || !in_loop(offset)?
        {
            return None;
        }
        let &[left, right] = &self.operands[add.operands.range()] else {
            return None;
        };
        let (start, index) = match (in_loop(left)?, in_loop(right)?) {
            (false, true) => (left, right),
            (true, false) => (right, left),
            _ => return None,
        };
        Some(Read {
            load,
            sum,
            index,
            neighbor: None,
            immediate: inst.immediate,
            base: Base { address, start },
        })
    }

    /// A narrow addition can go only where its range excludes wrapping.
    fn fold_neighbor(
        &self,
        source: &Program,
        read: &mut Read,
        counts: &[usize],
        definitions: &[Definition],
    ) {
        if counts[read.index.index()] != 1 {
            return;
        }
        let Immediate::Memory {
            offset: Offset::Bytes(displacement),
            ..
        } = read.immediate
        else {
            return;
        };
        let Some((_, Some(sum))) = definitions[read.index.index()] else {
            return;
        };
        let add = self.instructions[sum];
        let Immediate::Bits(bits) = add.immediate else {
            return;
        };
        if let Some((index, bytes)) = self.index_step(add, definitions)
            && (bits == 64 || index.index() < source.values_count())
            && linear_step(source, ValueId::at(index.index()), bytes, bits)
            && let Some(displacement) = displacement.checked_add(bytes)
            && i8::try_from(displacement).is_ok()
        {
            read.index = index;
            read.neighbor = Some(sum);
            read.immediate = Immediate::Memory {
                width: Width::Byte,
                scale: 0,
                offset: Offset::Bytes(displacement),
            };
        }
    }

    fn index_step(&self, add: Inst<X>, definitions: &[Definition]) -> Option<(VReg, i32)> {
        let &[left, right] = &self.operands[add.operands.range()] else {
            return None;
        };
        let literal = |value: VReg| {
            let (_, Some(inst)) = definitions[value.index()]? else {
                return None;
            };
            let number = self.instructions[inst];
            match (number.opcode, number.immediate) {
                (Opcode::Constant, Immediate::Integer(bytes)) => {
                    i8::try_from(bytes.cast_signed()).ok()
                }
                _ => None,
            }
        };
        match add.opcode {
            Opcode::Add => literal(right)
                .map(|bytes| (left, i32::from(bytes)))
                .or_else(|| literal(left).map(|bytes| (right, i32::from(bytes)))),
            Opcode::Subtract => literal(right).map(|bytes| (left, -i32::from(bytes))),
            _ => None,
        }
    }

    fn address_definitions(&self) -> Vec<Definition> {
        let mut definitions = vec![None; self.widths.len()];
        for (id, block) in self.blocks.iter_enumerated() {
            for &param in &block.params {
                definitions[param.index()] = Some((id, None));
            }
            for &inst in &block.instructions {
                if let Some(result) = self.instructions[inst].result {
                    definitions[result.index()] = Some((id, Some(inst)));
                }
            }
        }
        definitions
    }

    fn share_base(&mut self, preheader: BlockId, reads: &[Read]) {
        let Base { address, start } = reads[0].base;
        let base = VReg::at(self.widths.len());
        self.widths.push(64);
        let operands = append(&mut self.operands, &[address, start]);
        self.blocks[preheader]
            .instructions
            .push(self.instructions.push(Inst {
                opcode: Opcode::Add,
                result: Some(base),
                operands,
                immediate: Immediate::Bits(64),
                at: faun_machine::ir::Line::default(),
            }));
        for read in reads {
            self.instructions[read.load].operands = append(&mut self.operands, &[base, read.index]);
            self.instructions[read.load].immediate = read.immediate;
        }
    }

    fn drop_sums(&mut self, removed: &Set<InstId>) {
        let old = std::mem::take(&mut self.instructions);
        for block in &mut self.blocks {
            block.instructions.retain(|id| !removed.contains(id));
            for id in &mut block.instructions {
                *id = self.instructions.push(old[*id]);
            }
        }
    }
}

/// Whether `bytes` past `index` is the same number at `bits` as at a word.
pub(super) fn linear_step(source: &Program, index: ValueId, bytes: i32, bits: u16) -> bool {
    if bits == 64 {
        return true;
    }
    let bytes = i64::from(bytes);
    let Some(facts) = source.class(index).facts() else {
        return false;
    };
    facts.low.checked_add_signed(bytes).is_some()
        && facts
            .high
            .and_then(|high| high.checked_add_signed(bytes))
            .is_some_and(|high| high >> bits == 0)
}

fn indexed_byte<X: Copy + Eq>(inst: Inst<X>) -> bool {
    inst.opcode == Opcode::Load
        && inst.operands.len() == 2
        && matches!(
            inst.immediate,
            Immediate::Memory {
                width: Width::Byte,
                scale: 0,
                ..
            }
        )
}
