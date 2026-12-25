//! Sends an edge that carries a number to a block that only tests it straight
//! to the side the test would take.
//!
//! A condition such as `a & b` is selected as arms that pass 0 or 1 to a join
//! that tests it. Threading those edges turns `count < most & …` into the
//! comparison and a conditional jump, with no number written and tested.
//!
//! A block is passed through only if all it does is arithmetic with no effect.
//! An edge moves only where the walk decided a branch, and only to where
//! nothing written on the way, parameters included, is still to be read. A
//! number tested for one side and again beyond the other is so tested once,
//! however many sides it has.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{BlockDraft, Draft, Immediate, Inst, Opcode, append};
use crate::Register;
use crate::registers::{Terminator, VReg};
use barb::index::{Pool, Range, index};

use crate::registers::{BlockId, InstId};

index!(ReadId);

const STEPS: usize = 8;
/// The most blocks a value is followed through to find where it is wanted.
const MOST_LIVE: usize = 64;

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

/// Threading adds nothing to a block but numbers, so what holds before the
/// first edge moves holds after.
struct Facts {
    numbers: Numbers,
    /// The blocks an edge can go through: no function's entry, and nothing
    /// in them but arithmetic with no effect.
    passable: Vec<bool>,
}

/// The number each value is, where a constant writes it.
struct Numbers(Vec<Option<u64>>);

impl Numbers {
    /// A value written for an edge that moved is no number here.
    fn get(&self, value: VReg) -> Option<u64> {
        self.0.get(value.index()).copied().flatten()
    }
}

/// Where the values read outside the blocks that write them are still to be
/// read. An edge moved past the blocks that only test a number makes no value
/// live anywhere it was not, so what held before the first moved holds after.
#[derive(Default)]
struct Wanted {
    home: Vec<Option<BlockId>>,
    /// The blocks reading each value that is not theirs, linked from
    /// `newest` by the place of the one before.
    readers: Pool<ReadId, (BlockId, Option<ReadId>)>,
    newest: Vec<Option<ReadId>>,
    incoming: Vec<Vec<BlockId>>,
    /// The blocks each value asked of is live into, unless they are many.
    live: HashMap<VReg, Option<HashSet<BlockId>>>,
}

impl Wanted {
    fn read(&mut self, value: VReg, by: BlockId) {
        let newest = &mut self.newest[value.index()];
        let again = newest.is_some_and(|at| self.readers[at].0 == by);
        if self.home[value.index()] != Some(by) && !again {
            *newest = Some(self.readers.push((by, *newest)));
        }
    }

    /// Whether a block other than the one writing it reads `value`. A number
    /// written for an edge that moved is read by that edge alone.
    fn outside(&self, value: VReg) -> bool {
        self.newest.get(value.index()).is_some_and(Option::is_some)
    }

    fn live_into(&mut self, value: VReg, block: BlockId) -> bool {
        let blocks = self.live.entry(value).or_insert_with(|| {
            let mut live = HashSet::default();
            let mut waiting = Vec::new();
            let mut next = self.newest[value.index()];
            while let Some(at) = next {
                let (by, before) = self.readers[at];
                waiting.push(by);
                next = before;
            }
            while let Some(block) = waiting.pop() {
                if Some(block) != self.home[value.index()] && live.insert(block) {
                    if live.len() > MOST_LIVE {
                        return None;
                    }
                    waiting.extend(&self.incoming[block.index()]);
                }
            }
            Some(live)
        });
        blocks.as_ref().is_none_or(|live| live.contains(&block))
    }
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
        let mut passable: Vec<_> = (self.blocks.iter())
            .map(|block| self.is_passable(block))
            .collect();
        for function in &self.functions {
            passable[function.entry.index()] = false;
        }
        let facts = Facts {
            numbers: self.numbers(),
            passable,
        };
        let mut wanted = self.wanted();
        let mut changed = false;
        for at in 0..self.blocks.len() {
            let block = BlockId::at(at);
            let Some(terminator) = self.blocks[block].terminator else {
                continue;
            };
            let known = constant_branch(&terminator, &facts.numbers);
            let moved = match known.unwrap_or(terminator) {
                Terminator::Jump { target, args } => self
                    .follow_edge(block, target, args, &facts, &mut wanted)
                    .map(|Edge { target, args }| Terminator::Jump { target, args })
                    .or_else(|| self.inline_branch(target, args, &wanted)),
                Terminator::Branch {
                    condition,
                    allowed,
                    then_target,
                    then_args,
                    else_target,
                    else_args,
                } => {
                    let then_side =
                        self.follow_edge(block, then_target, then_args, &facts, &mut wanted);
                    let else_side =
                        self.follow_edge(block, else_target, else_args, &facts, &mut wanted);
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
        wanted: &Wanted,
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
        if !block.instructions.is_empty() || block.params.iter().any(|&param| wanted.outside(param))
        {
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

    fn numbers(&self) -> Numbers {
        let mut numbers = vec![None; self.widths.len()];
        for inst in &self.instructions {
            if let (Opcode::Constant, Immediate::Integer(number), Some(result)) =
                (inst.opcode, inst.immediate, inst.result)
            {
                numbers[result.index()] = Some(number);
            }
        }
        Numbers(numbers)
    }

    /// Whether [`Self::evaluate`] says all `block` does.
    fn is_passable(&self, block: &BlockDraft<R>) -> bool {
        matches!(
            block.terminator,
            Some(Terminator::Jump { .. } | Terminator::Branch { .. })
        ) && block.instructions.iter().all(|&inst| {
            let inst = &self.instructions[inst];
            inst.result.is_some()
                && matches!(
                    (inst.opcode, inst.immediate),
                    (Opcode::Constant, Immediate::Integer(_))
                        | (Opcode::Equal | Opcode::Below, Immediate::Bits(_))
                        | (Opcode::Convert, Immediate::None | Immediate::Bits(_))
                )
        })
    }

    /// The block that writes each value.
    #[must_use]
    pub fn homes(&self) -> Vec<Option<BlockId>> {
        let mut homes = vec![None; self.widths.len()];
        for (id, block) in self.blocks.iter_enumerated() {
            let results = block.instructions.iter();
            let results = results.filter_map(|&inst| self.instructions[inst].result);
            for value in block.params.iter().copied().chain(results) {
                homes[value.index()] = Some(id);
            }
        }
        homes
    }

    fn wanted(&self) -> Wanted {
        let mut wanted = Wanted {
            home: self.homes(),
            newest: vec![None; self.widths.len()],
            incoming: vec![Vec::new(); self.blocks.len()],
            ..Wanted::default()
        };
        for (id, block) in self.blocks.iter_enumerated() {
            let mut read = |values: Range| {
                for &value in &self.operands[values.range()] {
                    wanted.read(value, id);
                }
            };
            for &inst in &block.instructions {
                read(self.instructions[inst].operands);
            }
            match block.terminator {
                Some(Terminator::Jump { target, args }) => {
                    read(args);
                    wanted.incoming[target.index()].push(id);
                }
                Some(Terminator::Branch {
                    condition,
                    then_target,
                    then_args,
                    else_target,
                    else_args,
                    ..
                }) => {
                    read(then_args);
                    read(else_args);
                    wanted.read(condition, id);
                    wanted.incoming[then_target.index()].push(id);
                    wanted.incoming[else_target.index()].push(id);
                }
                Some(Terminator::Return { values, .. }) => read(values),
                Some(Terminator::Halt) | None => {}
            }
        }
        wanted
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
        Facts { numbers, passable }: &Facts,
        wanted: &mut Wanted,
    ) -> Option<Edge> {
        if !passable[target.index()] {
            return None;
        }
        let mut carried: Vec<Carried> = self.operands[args.range()]
            .iter()
            .map(|&value| match numbers.get(value) {
                Some(number) => Carried::Number {
                    number,
                    holder: Some(value),
                    width: self.widths[value.index()],
                },
                None => Carried::Value(value),
            })
            .collect();
        let mut at = target;
        let mut landing = None;
        let mut known: HashMap<VReg, Option<Carried>> = HashMap::default();
        let mut escaping = Vec::new();
        for _ in 0..STEPS {
            if at == from || !passable[at.index()] {
                break;
            }
            let block = &self.blocks[at];
            for (&param, &value) in block.params.iter().zip(&carried) {
                known.insert(param, Some(value));
            }
            escaping.extend(block.params.iter().filter(|&&param| wanted.outside(param)));
            for &inst in &block.instructions {
                let inst = self.instructions[inst];
                let result = inst.result.expect("a passable block has only arithmetic");
                if wanted.outside(result) {
                    escaping.push(result);
                }
                known.insert(result, self.evaluate(inst, &known, numbers));
            }
            let read = |value: VReg| match known.get(&value) {
                Some(&written) => written,
                None => Some(numbers.get(value).map_or(Carried::Value(value), |number| {
                    Carried::Number {
                        number,
                        holder: Some(value),
                        width: self.widths[value.index()],
                    }
                })),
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
            if decides && !escaping.iter().any(|&value| wanted.live_into(value, at)) {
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

    /// What an instruction of a passable block writes, where it is known.
    fn evaluate(
        &self,
        inst: Inst<X>,
        known: &HashMap<VReg, Option<Carried>>,
        numbers: &Numbers,
    ) -> Option<Carried> {
        let operands = &self.operands[inst.operands.range()];
        let number = |at: usize| match known.get(&operands[at]) {
            Some(Some(Carried::Number { number, .. })) => Some(*number),
            Some(_) => None,
            None => numbers.get(operands[at]),
        };
        let number = match (inst.opcode, inst.immediate) {
            (Opcode::Constant, Immediate::Integer(number)) => number,
            (Opcode::Equal, Immediate::Bits(bits)) => {
                u64::from(masked(number(0)?, bits) == masked(number(1)?, bits))
            }
            (Opcode::Below, Immediate::Bits(bits)) => {
                u64::from(masked(number(0)?, bits) < masked(number(1)?, bits))
            }
            (Opcode::Convert, Immediate::None) => number(0)?,
            (Opcode::Convert, Immediate::Bits(bits)) => masked(number(0)?, bits),
            _ => return None,
        };
        Some(Carried::Number {
            number,
            holder: None,
            width: self.widths[inst.result?.index()],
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

fn constant_branch<R>(terminator: &Terminator<R>, numbers: &Numbers) -> Option<Terminator<R>> {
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
    let (target, args) = if numbers.get(condition)? == 0 {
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
