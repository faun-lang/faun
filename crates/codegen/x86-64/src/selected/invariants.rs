//! Keep float constants in the vector bank of a small, call-free counted loop.

use barb::index::Range;
use faun_regalloc::registers::Rounds;
use faun_regalloc::selection::{Inst, append};
use rustc_hash::{FxHashMap as Map, FxHashSet as Set};

use super::{BlockId, Extra, Immediate, Opcode, Selector, VReg, X86};

const FLOAT_CONSTANT: Opcode = Opcode::Target(Extra::FloatConstant);

#[derive(Default)]
struct Loop {
    floats: Set<VReg>,
    constants: Set<Literal>,
    blocked: bool,
    counted: bool,
}

type Literal = (u64, u16);

pub(super) fn hoist(selector: &mut Selector<'_, X86>) {
    let draft = &selector.draft;
    if !draft.instructions.iter().any(|inst| is_float(inst.opcode)) {
        return;
    }
    let mut literals = vec![None; draft.widths.len()];
    for inst in &draft.instructions {
        if let (Opcode::Constant, Immediate::Integer(number), Some(result)) =
            (inst.opcode, inst.immediate, inst.result)
        {
            literals[result.index()] = Some((number, draft.widths[result.index()]));
        }
    }
    let loops = loops(selector, &literals);
    let mut hoisted = Hoisted {
        literals,
        written: Map::default(),
    };
    for at in 0..selector.draft.blocks.len() {
        let Some(preheader) = selector.preheaders.get(at).copied().flatten() else {
            continue;
        };
        if loops.get(&preheader).is_some_and(Loop::has_room) {
            hoisted.block(selector, BlockId::at(at), preheader);
        }
    }
}

impl Loop {
    fn has_room(&self) -> bool {
        // Count every float operand in the loop, even ones with disjoint
        // ranges, and leave vector registers for temporary results.
        self.counted && !self.blocked && self.floats.len() + self.constants.len() <= 14
    }
}

fn loops(selector: &Selector<'_, X86>, literals: &[Option<Literal>]) -> Map<BlockId, Loop> {
    let mut loops = Map::<BlockId, Loop>::default();
    for (id, block) in selector.draft.blocks.iter_enumerated() {
        let Some(preheader) = selector.preheaders.get(id.index()).copied().flatten() else {
            continue;
        };
        let usage = loops.entry(preheader).or_default();
        usage.counted |= block.rounds == Rounds::Many;
        for &inst in &block.instructions {
            let inst = selector.draft.instructions[inst];
            if is_float(inst.opcode) {
                for &value in &selector.draft.operands[inst.operands.range()] {
                    if let Some(literal) = literals[value.index()] {
                        usage.constants.insert(literal);
                    } else {
                        usage.floats.insert(value);
                    }
                }
            }
            usage.blocked |= inst.opcode == Opcode::Call;
        }
    }
    loops
}

pub(super) const fn is_float(opcode: Opcode) -> bool {
    matches!(
        opcode,
        Opcode::Float
            | Opcode::FloatNotAbove
            | Opcode::Truncate
            | Opcode::Target(Extra::FloatBits(_))
    )
}

struct Hoisted {
    literals: Vec<Option<Literal>>,
    written: Map<(BlockId, Literal), VReg>,
}

impl Hoisted {
    fn block(&mut self, selector: &mut Selector<'_, X86>, block: BlockId, preheader: BlockId) {
        let draft = &mut selector.draft;
        for at in 0..draft.blocks[block].instructions.len() {
            let id = draft.blocks[block].instructions[at];
            let inst = draft.instructions[id];
            if !is_float(inst.opcode) {
                continue;
            }
            let mut args = draft.operands[inst.operands.range()].to_vec();
            for value in &mut args {
                if let Some(literal) = self.literals[value.index()] {
                    *value = *self.written.entry((preheader, literal)).or_insert_with(|| {
                        let (number, bits) = literal;
                        let result = VReg::at(draft.widths.len());
                        draft.widths.push(bits);
                        draft.blocks[preheader]
                            .instructions
                            .push(draft.instructions.push(Inst {
                                opcode: FLOAT_CONSTANT,
                                result: Some(result),
                                operands: Range::EMPTY,
                                immediate: Immediate::Integer(number),
                                at: faun_machine::ir::Line::default(),
                            }));
                        result
                    });
                }
            }
            draft.instructions[id].operands = append(&mut draft.operands, &args);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use barb::float::{Float, Format, Operation};
    use faun_machine::ir::{Binary, Class, Program, Relation};

    fn adding(has_call: bool) -> Program {
        let (mut program, main) = Program::new("main");
        let opaque = program.declare("opaque", &[Class::Word], &[]);
        program.define(opaque, |b, _| b.ret(&[]));
        program.define(main, |b, _| {
            let zero = b.constant(Class::Word, 0);
            let one = b.constant(Class::Word, 1);
            let limit = b.constant(Class::Word, 20);
            let class = Class::fixed(32);
            let number = b.constant(class, 0);
            let add = Float {
                format: Format::Binary32,
                operation: Operation::Add,
            };
            let result = b.loop_(&[zero, number], &[class], |b, state| {
                let [at, total] = [state[0], state[1]];
                let end = b.compare(Relation::Equal, at, limit);
                b.exit_if(end, |b| b.break_(&[total]));
                if has_call {
                    b.call(opaque, &[at]);
                }
                let rate = b.constant(class, u64::from(0.125f32.to_bits()));
                let total = b.float(add, &[total, rate]);
                let next = b.binary(Binary::Add, at, one);
                b.continue_(&[next, total]);
            });
            b.ret(&result);
        });
        program
    }

    #[test]
    fn float_literal_stays_in_a_register_across_a_call_free_loop() {
        for has_call in [false, true] {
            let program = adding(has_call);
            let selected = super::super::select_plain(&program).unwrap();
            let holding = |opcode| {
                selected
                    .blocks
                    .iter_enumerated()
                    .filter(|(_, block)| {
                        selected.order[block.instructions.range()]
                            .iter()
                            .any(|&id| selected.instructions[id].opcode == opcode)
                    })
                    .map(|(id, _)| id)
                    .collect::<Vec<_>>()
            };
            let loaded = holding(FLOAT_CONSTANT);
            assert_eq!(loaded.len(), 1);
            assert_eq!(loaded == holding(Opcode::Float), has_call);
        }
    }
}
