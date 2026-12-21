//! Sends an edge that carries a number to a block that only tests it straight
//! to the side the test would take.
//!
//! A condition such as `a & b` is selected as arms that pass 0 or 1 to a join
//! that tests it. Threading those edges turns `count < most & …` into the
//! comparison and a conditional jump, with no number written and tested.
//!
//! A block is passed through only if nothing it writes, its parameters
//! included, is read outside it, and all it does is arithmetic with no effect.
//! An edge moves only where the walk decided a branch.

use rustc_hash::FxHashMap as HashMap;

use super::{BlockDraft, Draft, Immediate, Inst, Opcode, append};
use crate::Register;
use crate::registers::{Terminator, VReg};
use barb::index::{Pool, Range};

use crate::registers::{BlockId, InstId};

const STEPS: usize = 8;

enum Evaluation {
    Known(Carried),
    Unknown,
    /// The instruction has an effect or is not arithmetic, so its block
    /// cannot be passed.
    Stops,
}

/// Every `VReg` here is a value the edge's source already has.
#[derive(Clone, Copy)]
enum Carried {
    Value(VReg),
    Number {
        number: u64,
        holder: Option<VReg>,
        width: u16,
    },
}

struct Facts {
    numbers: HashMap<VReg, u64>,
    outside: Vec<bool>,
    entries: Vec<bool>,
}

struct Edge {
    target: BlockId,
    args: Range,
}

struct Landing {
    target: BlockId,
    values: Vec<Carried>,
}

impl<X: Copy + Eq, R: Register> Draft<X, R> {
    #[expect(clippy::too_many_lines, reason = "one rewrite per kind of edge")]
    pub fn thread(&mut self) {
        let mut entries = vec![false; self.blocks.len()];
        for function in &self.functions {
            entries[function.entry.index()] = true;
        }
        let facts = Facts {
            numbers: self.numbers(),
            outside: self.read_outside(),
            entries,
        };
        let mut changed = false;
        for at in 0..self.blocks.len() {
            let block = BlockId::at(at);
            let Some(terminator) = self.blocks[block].terminator else {
                continue;
            };
            let known = constant_branch(&terminator, &facts.numbers);
            let moved = match known.unwrap_or(terminator) {
                Terminator::Jump { target, args } => self
                    .follow_edge(block, target, args, &facts)
                    .map(|Edge { target, args }| Terminator::Jump { target, args })
                    .or_else(|| self.inline_branch(target, args, &facts.outside)),
                Terminator::Branch {
                    condition,
                    allowed,
                    then_target,
                    then_args,
                    else_target,
                    else_args,
                } => {
                    let then_side = self.follow_edge(block, then_target, then_args, &facts);
                    let else_side = self.follow_edge(block, else_target, else_args, &facts);
                    (then_side.is_some() || else_side.is_some()).then(|| {
                        let Edge {
                            target: then_target,
                            args: then_args,
                        } = then_side.unwrap_or(Edge {
                            target: then_target,
                            args: then_args,
                        });
                        let Edge {
                            target: else_target,
                            args: else_args,
                        } = else_side.unwrap_or(Edge {
                            target: else_target,
                            args: else_args,
                        });
                        Terminator::Branch {
                            condition,
                            allowed,
                            then_target,
                            then_args,
                            else_target,
                            else_args,
                        }
                    })
                }
                Terminator::Return { .. } | Terminator::Halt => None,
            };
            if let Some(moved) = moved.or(known) {
                self.blocks[block].terminator = Some(moved);
                changed = true;
            }
        }
        if changed {
            self.drop_unreached();
        }
    }

    /// Copying the branch into the jump's block tests a condition where it is
    /// computed, so no number is passed on to be tested again.
    fn inline_branch(
        &mut self,
        target: BlockId,
        args: Range,
        outside: &[bool],
    ) -> Option<Terminator<R>> {
        let block = &self.blocks[target];
        let Some(Terminator::Branch {
            condition,
            allowed,
            then_target,
            then_args,
            else_target,
            else_args,
        }) = block.terminator
        else {
            return None;
        };
        let read_outside = |param: &VReg| outside.get(param.index()).copied().unwrap_or(true);
        if !block.instructions.is_empty() || block.params.iter().any(read_outside) {
            return None;
        }
        let argument_of: HashMap<VReg, VReg> = block
            .params
            .iter()
            .copied()
            .zip(self.operands[args.range()].iter().copied())
            .collect();
        let condition = *argument_of.get(&condition)?;
        let [then_values, else_values] = [then_args, else_args].map(|edge| {
            let edge = &self.operands[edge.range()];
            edge.iter()
                .map(|value| *argument_of.get(value).unwrap_or(value))
                .collect::<Vec<_>>()
        });
        Some(Terminator::Branch {
            condition,
            allowed,
            then_target,
            then_args: append(&mut self.operands, &then_values),
            else_target,
            else_args: append(&mut self.operands, &else_values),
        })
    }

    fn numbers(&self) -> HashMap<VReg, u64> {
        self.instructions
            .iter()
            .filter_map(|inst| match (inst.opcode, inst.immediate, inst.result) {
                (Opcode::Constant, Immediate::Integer(number), Some(result)) => {
                    Some((result, number))
                }
                _ => None,
            })
            .collect()
    }

    #[expect(clippy::too_many_lines, reason = "one walk over every kind of read")]
    fn read_outside(&self) -> Vec<bool> {
        let mut home = vec![None; self.widths.len()];
        for (id, block) in self.blocks.iter_enumerated() {
            for &param in &block.params {
                home[param.index()] = Some(id);
            }
            for &inst in &block.instructions {
                if let Some(result) = self.instructions[inst].result {
                    home[result.index()] = Some(id);
                }
            }
        }
        let mut outside = vec![false; self.widths.len()];
        let mut read = |value: VReg, by: BlockId| {
            if home[value.index()] != Some(by) {
                outside[value.index()] = true;
            }
        };
        for (id, block) in self.blocks.iter_enumerated() {
            for &inst in &block.instructions {
                for &operand in &self.operands[self.instructions[inst].operands.range()] {
                    read(operand, id);
                }
            }
            match block.terminator {
                Some(Terminator::Jump { args, .. }) => {
                    for &arg in &self.operands[args.range()] {
                        read(arg, id);
                    }
                }
                Some(Terminator::Branch {
                    condition,
                    then_args,
                    else_args,
                    ..
                }) => {
                    read(condition, id);
                    for &arg in self.operands[then_args.range()]
                        .iter()
                        .chain(&self.operands[else_args.range()])
                    {
                        read(arg, id);
                    }
                }
                Some(Terminator::Return { values, .. }) => {
                    for &value in &self.operands[values.range()] {
                        read(value, id);
                    }
                }
                Some(Terminator::Halt) | None => {}
            }
        }
        outside
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one walk through blocks, evaluating each"
    )]
    fn follow_edge(
        &mut self,
        from: BlockId,
        target: BlockId,
        args: Range,
        facts: &Facts,
    ) -> Option<Edge> {
        let Facts {
            numbers,
            outside,
            entries,
        } = facts;
        let mut carried: Vec<Carried> = self.operands[args.range()]
            .iter()
            .map(|&value| match numbers.get(&value) {
                Some(&number) => Carried::Number {
                    number,
                    holder: Some(value),
                    width: self.widths[value.index()],
                },
                None => Carried::Value(value),
            })
            .collect();
        let mut at = target;
        let mut landing = None;
        for _ in 0..STEPS {
            if at == from || entries[at.index()] {
                break;
            }
            let block = &self.blocks[at];
            let mut known: HashMap<VReg, Option<Carried>> = HashMap::default();
            for (&param, &value) in block.params.iter().zip(&carried) {
                known.insert(param, Some(value));
            }
            let outside = |value: VReg| outside.get(value.index()).copied().unwrap_or(true);
            if block.params.iter().any(|&param| outside(param)) {
                break;
            }
            let mut passable = true;
            for &inst in &block.instructions {
                let inst = self.instructions[inst];
                let Some(result) = inst.result else {
                    passable = false;
                    break;
                };
                if outside(result) {
                    passable = false;
                    break;
                }
                match self.evaluate(inst, &known) {
                    Evaluation::Known(value) => known.insert(result, Some(value)),
                    Evaluation::Unknown => known.insert(result, None),
                    Evaluation::Stops => {
                        passable = false;
                        break;
                    }
                };
            }
            if !passable {
                break;
            }
            let read = |value: VReg| match known.get(&value) {
                Some(&written) => written,
                None => Some(
                    numbers
                        .get(&value)
                        .map_or(Carried::Value(value), |&number| Carried::Number {
                            number,
                            holder: Some(value),
                            width: self.widths[value.index()],
                        }),
                ),
            };
            let (next, edge, decides) = match block.terminator {
                Some(Terminator::Jump { target, args }) => (target, args, false),
                Some(Terminator::Branch {
                    condition,
                    then_target,
                    then_args,
                    else_target,
                    else_args,
                    ..
                }) => match read(condition) {
                    Some(Carried::Number { number: 0, .. }) => (else_target, else_args, true),
                    Some(Carried::Number { .. }) => (then_target, then_args, true),
                    _ => break,
                },
                _ => break,
            };
            let Some(next_carried) = self.operands[edge.range()]
                .iter()
                .map(|&value| read(value))
                .collect::<Option<Vec<_>>>()
            else {
                break;
            };
            carried = next_carried;
            at = next;
            if decides {
                landing = Some(Landing {
                    target: at,
                    values: carried.clone(),
                });
            }
        }
        let Landing { target, values } = landing?;
        let args: Vec<VReg> = values
            .into_iter()
            .map(|value| match value {
                Carried::Value(value)
                | Carried::Number {
                    holder: Some(value),
                    ..
                } => value,
                Carried::Number {
                    number,
                    holder: None,
                    width,
                } => self.constant(from, number, width),
            })
            .collect();
        Some(Edge {
            target,
            args: append(&mut self.operands, &args),
        })
    }

    fn evaluate(&self, inst: Inst<X>, known: &HashMap<VReg, Option<Carried>>) -> Evaluation {
        let operands = &self.operands[inst.operands.range()];
        let number = |at: usize| match known.get(&operands[at]) {
            Some(Some(Carried::Number { number, .. })) => Some(*number),
            _ => None,
        };
        let Some(result) = inst.result else {
            return Evaluation::Stops;
        };
        let width = self.widths[result.index()];
        let computed = match (inst.opcode, inst.immediate) {
            (Opcode::Constant, Immediate::Integer(number)) => Some(number),
            (Opcode::Equal | Opcode::Below, Immediate::Bits(bits)) => {
                match (number(0), number(1)) {
                    (Some(left), Some(right)) => {
                        let (left, right) = (masked(left, bits), masked(right, bits));
                        Some(u64::from(if inst.opcode == Opcode::Equal {
                            left == right
                        } else {
                            left < right
                        }))
                    }
                    _ => None,
                }
            }
            (Opcode::Convert, Immediate::None) => number(0),
            (Opcode::Convert, Immediate::Bits(bits)) => number(0).map(|value| masked(value, bits)),
            _ => return Evaluation::Stops,
        };
        computed.map_or(Evaluation::Unknown, |number| {
            Evaluation::Known(Carried::Number {
                number,
                holder: None,
                width,
            })
        })
    }

    fn constant(&mut self, block: BlockId, number: u64, width: u16) -> VReg {
        let result = VReg::at(self.widths.len());
        self.widths.push(width);
        let id = self.instructions.push(Inst {
            opcode: Opcode::Constant,
            result: Some(result),
            operands: Range::EMPTY,
            immediate: Immediate::Integer(number),
            at: faun_machine::ir::Line::default(),
        });
        self.blocks[block].instructions.push(id);
        result
    }

    #[expect(
        clippy::too_many_lines,
        reason = "finding, renumbering and rebuilding in one place"
    )]
    fn drop_unreached(&mut self) {
        let mut reached = vec![false; self.blocks.len()];
        let mut stack: Vec<BlockId> = self
            .functions
            .iter()
            .map(|function| function.entry)
            .collect();
        while let Some(block) = stack.pop() {
            if std::mem::replace(&mut reached[block.index()], true) {
                continue;
            }
            match self.blocks[block].terminator {
                Some(Terminator::Jump { target, .. }) => stack.push(target),
                Some(Terminator::Branch {
                    then_target,
                    else_target,
                    ..
                }) => stack.extend([then_target, else_target]),
                _ => {}
            }
        }
        if reached.iter().all(|&reached| reached) {
            return;
        }
        let mut renumbered = vec![None; self.blocks.len()];
        let mut kept = 0;
        for (at, &reached) in reached.iter().enumerate() {
            if reached {
                renumbered[at] = Some(BlockId::at(kept));
                kept += 1;
            }
        }
        let renumber = |block: BlockId| renumbered[block.index()].expect("a reached block");
        let drafts = std::mem::take(&mut self.blocks);
        let old_instructions = std::mem::take(&mut self.instructions);
        let mut instructions: Pool<InstId, Inst<X>> = Pool::default();
        let mut blocks: Pool<BlockId, BlockDraft<R>> = Pool::default();
        for (at, mut draft) in drafts.into_iter().enumerate() {
            if !reached[at] {
                continue;
            }
            draft.instructions = draft
                .instructions
                .iter()
                .map(|&inst| instructions.push(old_instructions[inst]))
                .collect();
            draft.terminator = draft.terminator.map(|terminator| match terminator {
                Terminator::Jump { target, args } => Terminator::Jump {
                    target: renumber(target),
                    args,
                },
                Terminator::Branch {
                    condition,
                    allowed,
                    then_target,
                    then_args,
                    else_target,
                    else_args,
                } => Terminator::Branch {
                    condition,
                    allowed,
                    then_target: renumber(then_target),
                    then_args,
                    else_target: renumber(else_target),
                    else_args,
                },
                other => other,
            });
            blocks.push(draft);
        }
        for function in &mut self.functions {
            function.entry = renumber(function.entry);
        }
        self.blocks = blocks;
        self.instructions = instructions;
    }
}

impl<X: Copy + Eq, R: Register> Draft<X, R> {
    /// Moving a comparison next to the branch that alone reads it lets the
    /// branch read its flags rather than test a number written from them.
    #[expect(
        clippy::too_many_lines,
        reason = "counting every read, then one move per branch"
    )]
    pub fn sink_conditions(&mut self) {
        let mut reads = vec![0_u32; self.widths.len()];
        for inst in &self.instructions {
            for &operand in &self.operands[inst.operands.range()] {
                reads[operand.index()] += 1;
            }
        }
        for block in &self.blocks {
            match block.terminator {
                Some(Terminator::Jump { args, .. }) => {
                    for &arg in &self.operands[args.range()] {
                        reads[arg.index()] += 1;
                    }
                }
                Some(Terminator::Branch {
                    condition,
                    then_args,
                    else_args,
                    ..
                }) => {
                    reads[condition.index()] += 1;
                    for &arg in self.operands[then_args.range()]
                        .iter()
                        .chain(&self.operands[else_args.range()])
                    {
                        reads[arg.index()] += 1;
                    }
                }
                Some(Terminator::Return { values, .. }) => {
                    for &value in &self.operands[values.range()] {
                        reads[value.index()] += 1;
                    }
                }
                Some(Terminator::Halt) | None => {}
            }
        }
        for block in &mut self.blocks {
            let Some(Terminator::Branch { condition, .. }) = block.terminator else {
                continue;
            };
            if reads[condition.index()] != 1 {
                continue;
            }
            let Some(at) = block.instructions.iter().position(|&inst| {
                let inst = self.instructions[inst];
                inst.result == Some(condition)
                    && matches!(inst.opcode, Opcode::Equal | Opcode::Below)
            }) else {
                continue;
            };
            let inst = block.instructions.remove(at);
            block.instructions.push(inst);
        }
    }
}

fn constant_branch<R>(
    terminator: &Terminator<R>,
    numbers: &HashMap<VReg, u64>,
) -> Option<Terminator<R>> {
    let Terminator::Branch {
        condition,
        then_target,
        then_args,
        else_target,
        else_args,
        ..
    } = *terminator
    else {
        return None;
    };
    let (target, args) = if *numbers.get(&condition)? == 0 {
        (else_target, else_args)
    } else {
        (then_target, then_args)
    };
    Some(Terminator::Jump { target, args })
}

const fn masked(value: u64, bits: u16) -> u64 {
    if bits >= 64 {
        value
    } else {
        value & ((1 << bits) - 1)
    }
}
