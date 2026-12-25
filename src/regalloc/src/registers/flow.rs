use super::*;

/// Liveness, distance solving, allocation order and spill placement share this graph.
pub(super) struct Flow {
    pub(super) definitions: Vec<Option<BlockId>>,
    pub(super) traversal: distance::DepthFirst,
    pub(super) incoming: Vec<Vec<Predecessor>>,
    /// Successors excluding edges that close a loop.
    pub(super) forward: Vec<[Option<BlockId>; 2]>,
}

impl Flow {
    pub(super) fn new<R: Register>(code: &Code<R>) -> Self {
        let traversal = distance::depth_first(code);
        let forward = code
            .blocks
            .iter()
            .zip(&traversal.back)
            .map(|(block, back)| {
                let mut targets = successors(block.terminator);
                for (target, &closes_loop) in targets.iter_mut().zip(back) {
                    if closes_loop {
                        *target = None;
                    }
                }
                targets
            })
            .collect();
        Self {
            traversal,
            incoming: predecessors(code),
            definitions: definition_blocks(code),
            forward,
        }
    }

    /// Walk back from each use outside its defining block. Visiting values
    /// in order keeps each list sorted and makes its last value the visit mark.
    pub(super) fn live_out<R: Register>(&self, code: &Code<R>) -> Vec<Vec<VReg>> {
        let mut uses = vec![Vec::new(); code.values];
        for (id, block) in code.blocks.iter_enumerated() {
            let mut read = |value: VReg| {
                if self.definitions[value.index()] != Some(id) {
                    uses[value.index()].push(id);
                }
            };
            for &instruction in &code.order[block.instructions.range()] {
                let inst = code.instructions[instruction];
                for &operand in &code.operands[inst.operands.range()] {
                    read(operand);
                }
            }
            visit_terminator_values(code, block.terminator, read);
        }
        let mut out = vec![Vec::new(); code.blocks.len()];
        for (at, mut pending) in uses.into_iter().enumerate() {
            let value = VReg::at(at);
            while let Some(id) = pending.pop() {
                for edge in &self.incoming[id.index()] {
                    let values = &mut out[edge.from.index()];
                    if values.last() == Some(&value) {
                        continue;
                    }
                    values.push(value);
                    if self.definitions[at] != Some(edge.from) {
                        pending.push(edge.from);
                    }
                }
            }
        }
        out
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Predecessor {
    pub(super) from: BlockId,
    pub(super) args: Range,
}

pub(super) fn definition_blocks<R: Register>(code: &Code<R>) -> Vec<Option<BlockId>> {
    let mut definitions = vec![None; code.values];
    for (id, block) in code.blocks.iter_enumerated() {
        for &param in &code.block_params[block.params.range()] {
            definitions[param.index()] = Some(id);
        }
        for &instruction in &code.order[block.instructions.range()] {
            if let Some(result) = code.instructions[instruction].result {
                definitions[result.index()] = Some(id);
            }
        }
    }
    definitions
}

pub(super) fn predecessors<R: Register>(code: &Code<R>) -> Vec<Vec<Predecessor>> {
    let mut found = vec![Vec::new(); code.blocks.len()];
    for (from, block) in code.blocks.iter_enumerated() {
        for (target, args) in edges(block.terminator) {
            found[target.index()].push(Predecessor { from, args });
        }
    }
    found
}
