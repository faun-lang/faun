//! Keeps constants in registers across a small counted loop without calls.
//!
//! Float constants go in vector registers. An integer goes in a general
//! register if an instruction that reads it can't take it as an immediate.
//!
//! Each loop is identified by its preheader, the block before it. Starting from
//! the innermost loop around a constant's reader, this goes outwards as long as
//! each loop has room for the constant and makes no call. The constant is
//! written once, before the last of those loops. So a call in an outer loop
//! doesn't stop an inner loop from keeping its constants.

use barb::index::Range;
use faun_machine::ir::{FunctionId, Width};
use faun_regalloc::FunctionId as Owner;
use faun_regalloc::registers::{Rounds, Terminator};
use faun_regalloc::selection::{Draft, Inst, append, source_function};
use rustc_hash::{FxHashMap as Map, FxHashSet as Set};

use super::{BlockId, Described, Extra, GPRS, Immediate, Opcode, Reg, Selector, VReg, X86, XMMS};

const FLOAT_CONSTANT: Opcode = Opcode::Target(Extra::FloatConstant);
const KEPT_CONSTANT: Opcode = Opcode::Target(Extra::KeptConstant);

/// The number of vector registers that a loop's floats and constants may take.
///
/// The remaining two are for temporary results. All the values that the loop's
/// float instructions read are counted, even if some are never live at the same
/// time.
const VECTOR_ROOM: usize = 14;

/// The number of general registers that may be live at once in a loop of the
/// program's entry, including the constants kept for it.
///
/// The allocator assigns 14. One is left for the fixed operands of shifts,
/// divisions and multiplications.
const ENTRY_ROOM: usize = 13;

/// The same limit for any other function. A call overwrites eight general
/// registers, and one of those is left free.
///
/// Using more would mean saving and restoring a register at every call of the
/// function, which can cost more than a short loop saves. If the function
/// already needs more than those eight registers, [`ENTRY_ROOM`] applies.
const CALLED_ROOM: usize = 7;

type Literal = (u64, u16);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Bank {
    Vector,
    General,
}

#[derive(Default)]
struct Loop {
    floats: Set<VReg>,
    float_constants: Set<Literal>,
    /// Integers that an instruction in the loop can't take as an immediate.
    wide: Set<Literal>,
    /// The loop's blocks, including those of the loops inside it.
    blocks: Vec<BlockId>,
    /// Whether an instruction in the loop overwrites any vector register, as a
    /// call does. `calls_general` is set if one overwrites more than one
    /// general register.
    calls_vector: bool,
    calls_general: bool,
    counted: bool,
    owner: Option<Owner>,
    /// Either [`ENTRY_ROOM`] or [`CALLED_ROOM`], depending on the function.
    general_room: usize,
    /// The largest number of general registers that are live at once. It's only
    /// measured if `wide` isn't empty and there are no calls.
    live: usize,
}

impl Loop {
    fn has_room(&self, bank: Bank) -> bool {
        match bank {
            Bank::Vector => {
                !self.calls_vector && self.floats.len() + self.float_constants.len() <= VECTOR_ROOM
            }
            Bank::General => !self.calls_general && self.live < self.general_room,
        }
    }
}

pub(super) fn hoist(selector: &mut Selector<'_, X86>) {
    let draft = &selector.draft;
    let literals = literals(draft);
    let has_floats = draft.instructions.iter().any(|inst| is_float(inst.opcode));
    let has_wide = draft
        .instructions
        .iter()
        .any(|&inst| reads_wide(draft, inst, &literals).next().is_some());
    if !has_floats && !has_wide {
        return;
    }
    let mut nest = Nest {
        loops: Map::default(),
        outer: &selector.loop_preheaders,
    };
    nest.measure(draft, &literals, selector.source.entry());
    if has_wide {
        nest.measure_live(draft, &literals);
    }
    let mut hoisted = Hoisted {
        literals,
        written: Map::default(),
        room: nest
            .loops
            .iter()
            .map(|(&at, usage)| (at, usage.general_room.saturating_sub(usage.live)))
            .collect(),
    };
    for at in 0..selector.draft.blocks.len() {
        let block = BlockId::at(at);
        let (vector, general) = (
            nest.chosen(block, Bank::Vector),
            nest.chosen(block, Bank::General),
        );
        hoisted.block(&mut selector.draft, block, vector, general);
    }
}

/// Returns the number and width of each value that a constant instruction
/// defines.
fn literals(draft: &Draft<Extra, Reg>) -> Vec<Option<Literal>> {
    let mut literals = vec![None; draft.widths.len()];
    for inst in &draft.instructions {
        if let (Opcode::Constant, Immediate::Integer(number), Some(result)) =
            (inst.opcode, inst.immediate, inst.result)
        {
            literals[result.index()] = Some((number, draft.widths[result.index()]));
        }
    }
    literals
}

/// The loops, by preheader. Each includes what the loops inside it contain.
struct Nest<'a> {
    loops: Map<BlockId, Loop>,
    /// The preheader of the innermost loop around each block, by block.
    outer: &'a [Option<BlockId>],
}

impl Nest<'_> {
    fn outer_of(&self, block: BlockId) -> Option<BlockId> {
        self.outer.get(block.index()).copied().flatten()
    }

    fn measure(
        &mut self,
        draft: &Draft<Extra, Reg>,
        literals: &[Option<Literal>],
        entry: FunctionId,
    ) {
        for (id, block) in draft.blocks.iter_enumerated() {
            let mut preheader = self.outer_of(id);
            while let Some(at) = preheader {
                let usage = self.loops.entry(at).or_default();
                usage.blocks.push(id);
                usage.counted |= block.rounds == Rounds::Many;
                usage.general_room = if source_function(block.owner) == entry {
                    ENTRY_ROOM
                } else {
                    CALLED_ROOM
                };
                usage.owner = Some(block.owner);
                for &inst in &block.instructions {
                    usage.read(draft, draft.instructions[inst], literals);
                }
                preheader = self.outer_of(at);
            }
        }
    }

    /// Counts the general registers that are live at once in each loop that
    /// reads a wide constant and makes no calls. Only the functions with such
    /// loops are analysed.
    fn measure_live(&mut self, draft: &Draft<Extra, Reg>, literals: &[Option<Literal>]) {
        let owners: Set<Owner> = self
            .loops
            .values()
            .filter(|usage| !usage.wide.is_empty() && !usage.calls_general)
            .filter_map(|usage| usage.owner)
            .collect();
        if owners.is_empty() {
            return;
        }
        let live = Live::of(draft, literals, &owners);
        let mut peaks = Map::<Owner, usize>::default();
        for (id, block) in draft.blocks.iter_enumerated() {
            if owners.contains(&block.owner) {
                let peak = peaks.entry(block.owner).or_default();
                *peak = (*peak).max(live.most[id.index()]);
            }
        }
        for usage in self.loops.values_mut() {
            if usage.wide.is_empty() || usage.calls_general {
                continue;
            }
            if usage
                .owner
                .is_some_and(|owner| peaks[&owner] > CALLED_ROOM + 1)
            {
                usage.general_room = ENTRY_ROOM;
            }
            usage.live = usage
                .blocks
                .iter()
                .map(|&block| live.most[block.index()])
                .max()
                .unwrap_or(0);
        }
    }

    /// Returns the preheader of the outermost loop around `block` that has room
    /// in `bank`, if every loop inside it around `block` also has room.
    ///
    /// The loop has to run many rounds, or contain a loop that does.
    fn chosen(&self, block: BlockId, bank: Bank) -> Option<BlockId> {
        let mut chosen = None;
        let mut preheader = self.outer_of(block);
        while let Some(at) = preheader
            && self.loops[&at].has_room(bank)
        {
            chosen = Some(at);
            preheader = self.outer_of(at);
        }
        chosen.filter(|at| self.loops[at].counted)
    }
}

impl Loop {
    fn read(&mut self, draft: &Draft<Extra, Reg>, inst: Inst<Extra>, literals: &[Option<Literal>]) {
        if is_float(inst.opcode) {
            for &value in &draft.operands[inst.operands.range()] {
                if let Some(literal) = literals[value.index()] {
                    self.float_constants.insert(literal);
                } else {
                    self.floats.insert(value);
                }
            }
        }
        self.wide
            .extend(reads_wide(draft, inst, literals).map(|(_, literal)| literal));
        let clobbers = inst.opcode.clobbers();
        self.calls_vector |= clobbers.intersects(XMMS);
        self.calls_general |= clobbers.intersection(GPRS).len() > 1;
    }
}

pub(super) const fn is_float(opcode: Opcode) -> bool {
    matches!(
        opcode,
        Opcode::Float
            | Opcode::FloatNotAbove
            | Opcode::Truncate
            | Opcode::Target(Extra::FloatBits(_) | Extra::FloatMask(_) | Extra::FloatBlend)
    )
}

/// Returns the operands of `inst` that are constants too large for an
/// immediate, with their positions. Only operands that can be in any general
/// register are included.
fn reads_wide<'a>(
    draft: &'a Draft<Extra, Reg>,
    inst: Inst<Extra>,
    literals: &'a [Option<Literal>],
) -> impl Iterator<Item = (usize, Literal)> + 'a {
    let (positions, bits): (&[usize], u16) = match (inst.opcode, inst.immediate) {
        (
            Opcode::Add
            | Opcode::Subtract
            | Opcode::Monus
            | Opcode::And
            | Opcode::Or
            | Opcode::Xor
            | Opcode::Multiply,
            Immediate::Bits(bits),
        ) => (&[1], bits),
        (Opcode::Equal | Opcode::Below, Immediate::Bits(bits)) => (&[0, 1], bits),
        (Opcode::Store, Immediate::Memory { width, .. }) => (&[1], width_bits(width)),
        _ => (&[], 0),
    };
    let operands = &draft.operands[inst.operands.range()];
    positions.iter().filter_map(move |&at| {
        let literal @ (number, _) = literals[operands.get(at)?.index()]?;
        (!is_immediate(number, bits)).then_some((at, literal))
    })
}

/// Returns whether an instruction of `bits` bits can take `number` as an
/// immediate. An immediate has 32 bits, which are sign-extended to the
/// instruction's width.
fn is_immediate(number: u64, bits: u16) -> bool {
    i32::try_from(number.cast_signed()).is_ok() || (bits <= 32 && u32::try_from(number).is_ok())
}

const fn width_bits(width: Width) -> u16 {
    match width {
        Width::Byte => 8,
        Width::Bits16 => 16,
        Width::Bits32 => 32,
        Width::Bits64 | Width::Word => 64,
    }
}

/// The largest number of general registers in use at once, for each block.
struct Live {
    most: Vec<usize>,
}

impl Live {
    /// Counts the registers in the functions `owners`. The blocks of other
    /// functions get zero.
    ///
    /// Floats aren't counted, because they are in vector registers. Constants
    /// aren't either, because each is written again just before its reader.
    fn of(draft: &Draft<Extra, Reg>, literals: &[Option<Literal>], owners: &Set<Owner>) -> Self {
        let uncounted = uncounted(draft, literals);
        let counted = |value: &VReg| !uncounted[value.index()];
        let count = draft.blocks.len();
        let blocks: Vec<BlockId> = (0..count)
            .map(BlockId::at)
            .filter(|&id| owners.contains(&draft.blocks[id].owner))
            .collect();
        let mut live_in = vec![Set::<VReg>::default(); count];
        let mut writes = vec![Set::<VReg>::default(); count];
        for &id in &blocks {
            (live_in[id.index()], writes[id.index()]) = reads_and_writes(draft, id, &counted);
        }
        let mut out = vec![Set::<VReg>::default(); count];
        // The sets only grow, so this ends.
        let mut changed = true;
        while changed {
            changed = false;
            for &id in blocks.iter().rev() {
                let at = id.index();
                for target in successors(draft.blocks[id].terminator) {
                    let added: Vec<VReg> = live_in[target.index()]
                        .iter()
                        .filter(|value| !out[at].contains(value))
                        .copied()
                        .collect();
                    for value in added {
                        out[at].insert(value);
                        if !writes[at].contains(&value) && live_in[at].insert(value) {
                            changed = true;
                        }
                    }
                }
            }
        }
        let mut most = vec![0; count];
        for &id in &blocks {
            most[id.index()] = most_in(draft, id, &out[id.index()], &counted);
        }
        Self { most }
    }
}

/// Returns the values that `block` reads before it writes them, and those it
/// writes.
fn reads_and_writes(
    draft: &Draft<Extra, Reg>,
    block: BlockId,
    counted: &impl Fn(&VReg) -> bool,
) -> (Set<VReg>, Set<VReg>) {
    let block = &draft.blocks[block];
    let mut read: Set<VReg> = terminator_reads(draft, block.terminator)
        .filter(counted)
        .collect();
    let mut written = Set::default();
    for &inst in block.instructions.iter().rev() {
        let inst = draft.instructions[inst];
        if let Some(result) = inst.result {
            read.remove(&result);
            written.insert(result);
        }
        read.extend(
            draft.operands[inst.operands.range()]
                .iter()
                .copied()
                .filter(counted),
        );
    }
    for param in &block.params {
        read.remove(param);
        written.insert(*param);
    }
    (read, written)
}

/// Returns the largest number of general registers in use at once in `block`.
/// `out` is the set of values that are live at its end.
///
/// At each instruction, this counts the values that are live after it, those
/// that it reads or writes, and any other registers that it overwrites.
fn most_in(
    draft: &Draft<Extra, Reg>,
    block: BlockId,
    out: &Set<VReg>,
    counted: &impl Fn(&VReg) -> bool,
) -> usize {
    let block_draft = &draft.blocks[block];
    let mut live = out.clone();
    live.extend(terminator_reads(draft, block_draft.terminator).filter(counted));
    let mut most = live.len();
    for &inst in block_draft.instructions.iter().rev() {
        let inst = draft.instructions[inst];
        let operands = &draft.operands[inst.operands.range()];
        let overwritten = inst.opcode.is_in_place()
            && operands
                .first()
                .is_some_and(|first| counted(first) && !live.contains(first));
        if let Some(result) = inst.result {
            live.remove(&result);
        }
        let result = inst.result.filter(counted);
        let operands_taken = operands
            .iter()
            .enumerate()
            .filter(|&(at, value)| {
                counted(value)
                    && !live.contains(value)
                    && Some(*value) != result
                    && !operands[..at].contains(value)
            })
            .count();
        let taken = live.len() + usize::from(result.is_some()) + operands_taken;
        let busy = inst.opcode.clobbers().union(inst.opcode.scratch());
        most = most.max(taken + busy.intersection(GPRS).len() - usize::from(overwritten));
        live.extend(operands.iter().copied().filter(counted));
    }
    most
}

/// Marks the values that don't count towards the general registers: those that
/// a float instruction reads or writes, and constants, which are written again
/// just before their readers.
fn uncounted(draft: &Draft<Extra, Reg>, literals: &[Option<Literal>]) -> Vec<bool> {
    let mut uncounted: Vec<bool> = literals.iter().map(Option::is_some).collect();
    for inst in &draft.instructions {
        let vector = is_float(inst.opcode)
            || matches!(
                inst.opcode,
                Opcode::Target(Extra::FloatConstant | Extra::FloatBinary | Extra::VexBits(_))
            );
        if inst.opcode == Opcode::Target(Extra::FloatOfWhole)
            && let Some(result) = inst.result
        {
            uncounted[result.index()] = true;
        }
        if vector {
            for &value in draft.operands[inst.operands.range()]
                .iter()
                .chain(inst.result.as_ref())
            {
                uncounted[value.index()] = true;
            }
        }
    }
    uncounted
}

fn successors(terminator: Option<Terminator<Reg>>) -> impl Iterator<Item = BlockId> {
    let targets = match terminator {
        Some(Terminator::Jump { target, .. }) => [Some(target), None],
        Some(Terminator::Branch {
            then_target,
            else_target,
            ..
        }) => [Some(then_target), Some(else_target)],
        _ => [None, None],
    };
    targets.into_iter().flatten()
}

fn terminator_reads(
    draft: &Draft<Extra, Reg>,
    terminator: Option<Terminator<Reg>>,
) -> impl Iterator<Item = VReg> + '_ {
    let (condition, ranges) = match terminator {
        Some(Terminator::Jump { args, .. }) => (None, [args, Range::EMPTY]),
        Some(Terminator::Branch {
            condition,
            then_args,
            else_args,
            ..
        }) => (Some(condition), [then_args, else_args]),
        Some(Terminator::Return { values, .. }) => (None, [values, Range::EMPTY]),
        Some(Terminator::Halt) | None => (None, [Range::EMPTY, Range::EMPTY]),
    };
    condition.into_iter().chain(
        ranges
            .into_iter()
            .flat_map(|range| draft.operands[range.range()].iter().copied()),
    )
}

struct Hoisted {
    literals: Vec<Option<Literal>>,
    written: Map<(BlockId, Literal, Bank), VReg>,
    /// The general registers that each loop still has free for constants.
    room: Map<BlockId, usize>,
}

impl Hoisted {
    /// Changes the instructions in `block` to read constants from registers
    /// that are written before a loop.
    ///
    /// Float instructions use the loop at `vector`. Others use the loop at
    /// `general`, for integers that can't be immediates.
    fn block(
        &mut self,
        draft: &mut Draft<Extra, Reg>,
        block: BlockId,
        vector: Option<BlockId>,
        general: Option<BlockId>,
    ) {
        if vector.is_none() && general.is_none() {
            return;
        }
        for at in 0..draft.blocks[block].instructions.len() {
            let id = draft.blocks[block].instructions[at];
            let inst = draft.instructions[id];
            let positions: Vec<usize> = match (is_float(inst.opcode), vector, general) {
                (true, Some(_), _) => (0..inst.operands.len()).collect(),
                (false, _, Some(_)) => reads_wide(draft, inst, &self.literals)
                    .map(|(at, _)| at)
                    .collect(),
                _ => continue,
            };
            let (preheader, bank) = if is_float(inst.opcode) {
                (vector, Bank::Vector)
            } else {
                (general, Bank::General)
            };
            let Some(preheader) = preheader else {
                continue;
            };
            let mut args = draft.operands[inst.operands.range()].to_vec();
            let mut changed = false;
            for at in positions {
                let Some(literal) = self.literals[args[at].index()] else {
                    continue;
                };
                if let Some(kept) = self.written(draft, preheader, literal, bank) {
                    args[at] = kept;
                    changed = true;
                }
            }
            if changed {
                draft.instructions[id].operands = append(&mut draft.operands, &args);
            }
        }
    }

    fn written(
        &mut self,
        draft: &mut Draft<Extra, Reg>,
        preheader: BlockId,
        literal: Literal,
        bank: Bank,
    ) -> Option<VReg> {
        if let Some(&written) = self.written.get(&(preheader, literal, bank)) {
            return Some(written);
        }
        let opcode = match bank {
            Bank::Vector => FLOAT_CONSTANT,
            Bank::General => {
                let room = self.room.get_mut(&preheader)?;
                *room = room.checked_sub(1)?;
                KEPT_CONSTANT
            }
        };
        let (number, bits) = literal;
        let result = VReg::at(draft.widths.len());
        draft.widths.push(bits);
        draft.blocks[preheader]
            .instructions
            .push(draft.instructions.push(Inst {
                opcode,
                result: Some(result),
                operands: Range::EMPTY,
                immediate: Immediate::Integer(number),
                at: faun_machine::ir::Line::default(),
            }));
        self.written.insert((preheader, literal, bank), result);
        Some(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use barb::float::{Float, Format, Operation};
    use faun_machine::ir::{Binary, Builder, Class, Program, Relation, ValueId};

    use crate::selected::Selected;

    /// Builds a loop of 20 rounds that carries `state` beside its counter. It
    /// calls `call` in each round, if there is one.
    fn counting(
        b: &mut Builder,
        state: &[ValueId],
        call: Option<FunctionId>,
        round: impl FnOnce(&mut Builder, ValueId, &[ValueId]) -> Vec<ValueId>,
    ) -> Vec<ValueId> {
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let limit = b.constant(Class::Word, 20);
        let initial: Vec<_> = std::iter::once(zero).chain(state.iter().copied()).collect();
        let classes: Vec<_> = state.iter().map(|&value| b.class(value)).collect();
        b.loop_(&initial, &classes, |b, carried| {
            let at = carried[0];
            let end = b.compare(Relation::Equal, at, limit);
            b.exit_if(end, |b| b.break_(&carried[1..]));
            if let Some(call) = call {
                b.call(call, &[at]);
            }
            let next = b.binary(Binary::Add, at, one);
            let state = round(b, at, &carried[1..]);
            let values: Vec<_> = std::iter::once(next).chain(state).collect();
            b.continue_(&values);
        })
    }

    fn opaque(program: &mut Program) -> FunctionId {
        let opaque = program.declare("opaque", &[Class::Word], &[]);
        program.define(opaque, |b, _| b.ret(&[]));
        opaque
    }

    fn adding_rate(b: &mut Builder, total: ValueId) -> ValueId {
        let class = Class::fixed(32);
        let rate = b.constant(class, u64::from(0.125f32.to_bits()));
        let add = Float {
            format: Format::Binary32,
            operation: Operation::Add,
        };
        b.float(add, &[total, rate])
    }

    fn adding(has_call: bool) -> Program {
        let (mut program, main) = Program::new("main");
        let opaque = opaque(&mut program);
        program.define(main, |b, _| {
            let number = b.constant(Class::fixed(32), 0);
            let call = has_call.then_some(opaque);
            let result = counting(b, &[number], call, |b, _, state| {
                vec![adding_rate(b, state[0])]
            });
            b.ret(&result);
        });
        program
    }

    /// Returns the blocks that contain an instruction with this opcode.
    fn holding(selected: &Selected, opcode: Opcode) -> Vec<BlockId> {
        selected
            .blocks
            .iter_enumerated()
            .filter(|(_, block)| {
                selected.order[block.instructions.range()]
                    .iter()
                    .any(|&id| selected.instructions[id].opcode == opcode)
            })
            .map(|(id, _)| id)
            .collect()
    }

    #[test]
    fn float_literal_stays_in_a_register_across_a_call_free_loop() {
        for has_call in [false, true] {
            let program = adding(has_call);
            let selected = super::super::select_plain(&program).unwrap();
            let loaded = holding(&selected, FLOAT_CONSTANT);
            assert_eq!(loaded.len(), 1);
            assert_eq!(loaded == holding(&selected, Opcode::Float), has_call);
        }
    }

    /// Builds two nested loops. The inner one adds a float constant. If
    /// `call_inside` is set, the inner loop makes a call in each round, and
    /// otherwise the outer loop does.
    fn nested(call_inside: bool) -> Program {
        let (mut program, main) = Program::new("main");
        let opaque = opaque(&mut program);
        program.define(main, |b, _| {
            let number = b.constant(Class::fixed(32), 0);
            let (outer, inner) = if call_inside {
                (None, Some(opaque))
            } else {
                (Some(opaque), None)
            };
            let result = counting(b, &[number], outer, |b, _, state| {
                counting(b, state, inner, |b, _, state| {
                    vec![adding_rate(b, state[0])]
                })
            });
            b.ret(&result);
        });
        program
    }

    #[test]
    fn a_call_in_an_outer_loop_leaves_the_inner_loop_its_float_constants() {
        for call_inside in [false, true] {
            let selected = super::super::select_plain(&nested(call_inside)).unwrap();
            let loaded = holding(&selected, FLOAT_CONSTANT);
            assert_eq!(loaded.len(), 1);
            assert_eq!(loaded == holding(&selected, Opcode::Float), call_inside);
            if !call_inside {
                // The constant is loaded before the inner loop. That is in the
                // outer loop, in the same block as its call.
                assert_eq!(loaded, holding(&selected, Opcode::Call));
            }
        }
    }

    const GOLDEN: u64 = 0x9e37_79b9_7f4a_7c15;

    /// Builds a loop that multiplies a hash by a constant too large for an
    /// immediate. It carries `others` more words and adds each one in every
    /// round.
    fn hashing(others: usize, has_call: bool) -> Program {
        let (mut program, main) = Program::new("main");
        let opaque = opaque(&mut program);
        program.define(main, |b, _| {
            let state: Vec<_> = (0..=others)
                .map(|at| b.constant(Class::Word, at.try_into().unwrap()))
                .collect();
            let call = has_call.then_some(opaque);
            let result = counting(b, &state, call, |b, at, state| {
                let golden = b.constant(Class::Word, GOLDEN);
                let mixed = b.binary(Binary::Mul, state[0], golden);
                let hash = b.binary(Binary::Xor, mixed, at);
                std::iter::once(hash)
                    .chain(
                        state[1..]
                            .iter()
                            .map(|&other| b.binary(Binary::Add, other, at)),
                    )
                    .collect()
            });
            let total = result
                .iter()
                .copied()
                .reduce(|total, value| b.binary(Binary::Xor, total, value))
                .unwrap();
            b.ret(&[total]);
        });
        program
    }

    fn kept(selected: &Selected) -> Vec<BlockId> {
        holding(selected, KEPT_CONSTANT)
    }

    #[test]
    fn a_wide_constant_stays_in_a_register_across_a_loop_with_room() {
        let selected = super::super::select_plain(&hashing(2, false)).unwrap();
        let kept = kept(&selected);
        assert_eq!(kept.len(), 1);
        assert_ne!(kept, holding(&selected, Opcode::Multiply));
        // A register is free throughout the loop, so nothing is spilled.
        let allocated = super::super::select_and_allocate(&hashing(2, false)).unwrap();
        assert!(!allocated.instructions().iter().any(|inst| matches!(
            inst,
            crate::machine::Inst::StoreFrame { .. } | crate::machine::Inst::LoadFrame { .. }
        )));
    }

    #[test]
    fn a_wide_constant_is_written_each_round_where_no_register_is_free() {
        for (others, has_call) in [(2, true), (12, false)] {
            let selected = super::super::select_plain(&hashing(others, has_call)).unwrap();
            assert!(kept(&selected).is_empty());
        }
    }
}
