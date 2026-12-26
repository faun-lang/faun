//! Combines selected code with its allocation, in the form that a target
//! needs to emit instructions.
//!
//! [`Assigned`] returns the ordered moves around each instruction and on each
//! edge. It also computes which registers each function saves, how large its
//! call areas are, and which blocks need a stack frame.

use crate::FunctionId;
use crate::parallel_copy::{self, Move, MovePlan, Place};
use crate::registers::{
    Allocation, BlockId, BlockPoints, InstId, InstPoints, Liveness, Point, Terminator, Transition,
    VReg, successors,
};
use crate::selection::{Immediate, Opcode, Selected};
use crate::{FrameOrder, RegSet, Register};
use barb::index::Range;

/// Selected code with the allocation of its registers.
#[derive(Debug)]
pub struct Assigned<'a, X, R: 'static> {
    /// The target's name, for error messages.
    pub target: &'static str,
    pub selected: &'a Selected<X, R>,
    pub liveness: &'a Liveness,
    pub allocation: &'a Allocation<R>,
    pub uses: Uses,
    /// The register that breaks cycles of moves.
    pub copy_scratch: R,
    pub callee_saved: &'static [R],
}

/// The label of each block and function, and the function starting at each block.
#[derive(Debug)]
pub struct Labels<L> {
    pub blocks: Vec<L>,
    pub functions: Vec<Option<L>>,
    pub starts: Vec<Option<FunctionId>>,
}

impl<L: Copy> Labels<L> {
    pub fn new<X, R>(selected: &Selected<X, R>, mut label: impl FnMut() -> L) -> Self {
        let blocks: Vec<_> = (0..selected.blocks.len()).map(|_| label()).collect();
        let slots = selected
            .functions
            .iter()
            .map(|f| f.source.index())
            .max()
            .map_or(0, |last| last + 1);
        let mut functions = vec![None; slots];
        let mut starts = vec![None; blocks.len()];
        for function in &selected.functions {
            let entry = function.entry.index();
            functions[function.source.index()] = Some(blocks[entry]);
            starts[entry].get_or_insert(function.source);
        }
        Self {
            blocks,
            functions,
            starts,
        }
    }
    /// A tail jump leaves the caller's caller's frame where the target
    /// expects its caller's, so the target must read no arguments from it.
    #[must_use]
    pub fn accepts_tail_call(&self, label: L, frames: &[Frame]) -> bool
    where
        L: Eq,
    {
        self.functions
            .iter()
            .position(|&start| start == Some(label))
            .is_some_and(|function| frames[function].incoming == 0)
    }
}

/// Whether moves at an instruction's late point go before or after the
/// instruction. A move from a register goes before, because the instruction
/// may overwrite that register. A load goes after.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Before,
    After,
}

/// Whether the frame is open in a block's predecessors.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Entered {
    Nowhere,
    Open,
    Closed,
}

/// The parts of a function's frame in words, before target alignment.
/// The target places the locals before or after the allocator's slots.
#[derive(Clone, Copy, Debug, Default)]
pub struct Frame {
    pub order: FrameOrder,
    pub locals: u32,
    pub words: u32,
    /// The area for calls that the function makes.
    pub outgoing: u32,
    /// The part of its caller's area that the function uses.
    pub incoming: u32,
}

impl<'a, X: Copy + Eq, R: Register> Assigned<'a, X, R> {
    /// The number `value` is, where a constant writes it. A call's later
    /// results carry an integer immediate too: their place, not their value.
    #[must_use]
    pub fn constant(&self, value: VReg) -> Option<u64> {
        let definition = self.selected.instructions[self.uses.definition(value)?];
        match (definition.opcode, definition.immediate) {
            (Opcode::Constant, Immediate::Integer(number)) => Some(number),
            _ => None,
        }
    }

    /// Whether the program can have any number of calls in progress at once. If
    /// not, the size of its stack is known at compile time.
    #[must_use]
    pub fn can_recurse(&self) -> bool {
        let count = self.allocation.frames.len();
        let mut calls = vec![Vec::new(); count];
        let mut tail_calls = vec![Vec::new(); count];
        for block in &self.selected.blocks {
            let owner = block.owner.index();
            for &id in &self.selected.order[block.instructions.range()] {
                let inst = self.selected.instructions[id];
                if let (Opcode::Call, Immediate::Function(callee)) = (inst.opcode, inst.immediate) {
                    calls[owner].push(FunctionId::at(callee.function.index()));
                }
            }
            if let Terminator::Return {
                becomes: Some(next),
                ..
            } = block.terminator
            {
                tail_calls[owner].push(next);
            }
        }
        has_growing_cycle(&calls, &tail_calls)
    }

    /// The callee-saved registers that each function has to save. The entry
    /// function never returns, so it saves none.
    ///
    /// # Panics
    ///
    /// Panics if a point of the allocation doesn't fit in 32 bits.
    #[must_use]
    pub fn kept_for_callers(&self, entry: FunctionId) -> Vec<Vec<R>> {
        let functions = self.allocation.frames.len();
        let mut used = vec![RegSet::EMPTY; functions];
        for layout in &self.liveness.blocks {
            let owner = self.selected.blocks[layout.block].owner.index();
            for at in layout.entry.index()..=layout.terminator.index() {
                let point = Point::at(at).expect("a point");
                used[owner] |= self.allocation.occupied(point);
            }
        }
        (0..functions)
            .map(|owner| {
                if owner == entry.index() {
                    return Vec::new();
                }
                self.callee_saved
                    .iter()
                    .copied()
                    .filter(|&reg| used[owner].contains(reg))
                    .collect()
            })
            .collect()
    }

    /// Lay out 64-bit frames. The target checks the size, including any
    /// alignment or space needed above the frame for incoming arguments.
    ///
    /// # Errors
    ///
    /// Returns an error if the target cannot address a frame.
    pub fn frames(
        &self,
        saved: &[Vec<R>],
        fits: impl Fn(u64, u32) -> bool,
    ) -> Result<Vec<Frame>, String> {
        let mut frames = vec![Frame::default(); self.allocation.frames.len()];
        for function in &self.selected.functions {
            frames[function.source.index()].locals = function.locals.div_ceil(8);
        }
        // Each saved register is written once and read at each return.
        let mut uses = vec![1; saved.len()];
        self.count_calls(&mut frames, &mut uses)?;
        for (owner, frame) in frames.iter_mut().enumerate() {
            let saved = u32::try_from(saved[owner].len()).unwrap_or(u32::MAX);
            frame.order = self
                .allocation
                .frame_order(FunctionId::at(owner), saved, uses[owner]);
            let words = u64::from(frame.outgoing)
                + u64::from(frame.locals)
                + u64::from(frame.order.words());
            let too_large = || format!("{} stack frame is too large", self.target);
            if !fits(words, frame.incoming) {
                return Err(too_large());
            }
            frame.words = u32::try_from(words).map_err(|_| too_large())?;
        }
        Ok(frames)
    }

    fn count_calls(&self, frames: &mut [Frame], uses: &mut [u32]) -> Result<(), String> {
        for block in &self.selected.blocks {
            let frame = &mut frames[block.owner.index()];
            if matches!(block.terminator, Terminator::Return { .. }) {
                uses[block.owner.index()] += 1;
            }
            for &id in &self.selected.order[block.instructions.range()] {
                let inst = self.selected.instructions[id];
                if let Immediate::Function(callee) = inst.immediate {
                    frame.outgoing = frame.outgoing.max(callee.area);
                }
                let Immediate::Slot(slot) = inst.immediate else {
                    continue;
                };
                let count = slot
                    .checked_add(1)
                    .ok_or_else(|| format!("{} call area is too large", self.target))?;
                let area = match inst.opcode {
                    Opcode::LoadOutgoing | Opcode::StoreOutgoing => &mut frame.outgoing,
                    _ => &mut frame.incoming,
                };
                *area = (*area).max(count);
            }
        }
        Ok(())
    }

    /// Whether `result` is written by the last instruction of a block and
    /// only read by the branch after it.
    #[must_use]
    pub fn is_branch_only_result(&self, points: &InstPoints, result: VReg) -> bool {
        let block = self.selected.blocks[self.liveness.block_at(points.late)];
        let is_last = self.selected.order[block.instructions.range()]
            .last()
            .is_some_and(|&instruction| instruction == points.instruction);
        let is_condition =
            matches!(block.terminator, Terminator::Branch { condition, .. } if condition == result);
        is_last && is_condition && self.uses.reads(result) == 1
    }

    /// Whether `result`, written by the instruction at `points`, is only read
    /// as the condition of a select, and nothing but constants comes between
    /// them.
    #[must_use]
    pub fn is_select_only_result(&self, points: &InstPoints, result: VReg) -> bool {
        let block = self.selected.blocks[self.liveness.block_at(points.late)];
        let order = &self.selected.order[block.instructions.range()];
        let next = order
            .iter()
            .position(|&instruction| instruction == points.instruction)
            .and_then(|at| {
                order[at + 1..].iter().find(|&&instruction| {
                    self.selected.instructions[instruction].opcode != Opcode::Constant
                })
            });
        let is_condition = next.is_some_and(|&next| {
            let inst = self.selected.instructions[next];
            inst.opcode == Opcode::Select
                && self.selected.operands[inst.operands.range()][0] == result
        });
        is_condition && self.uses.reads(result) == 1
    }

    /// The moves at an instruction's early point, and the copies that bring
    /// each operand to the place where the instruction reads it. The moves of
    /// [`Side::Before`] come after these.
    ///
    /// # Errors
    ///
    /// Returns an error if the moves can't be ordered.
    pub fn setup_moves(&self, points: &InstPoints) -> Result<MovePlan<R>, String> {
        let inst = self.selected.instructions[points.instruction];
        let mut copies: Vec<_> = self
            .allocation
            .transitions_at(points.early)
            .iter()
            .map(|&transition| copy_of(transition))
            .collect();
        for at in inst.operands.range() {
            let copy = Move::between(self.allocation.sources[at], self.allocation.operands[at]);
            if !copies.contains(&copy) {
                copies.push(copy);
            }
        }
        Ok(parallel_copy::plan(&copies, self.copy_scratch)?)
    }

    /// The moves at an instruction's late point that go on `side` of it.
    ///
    /// # Errors
    ///
    /// Returns an error if the moves can't be ordered.
    pub fn late_moves(&self, points: &InstPoints, side: Side) -> Result<MovePlan<R>, String> {
        let transitions = self.allocation.transitions_at(points.late);
        if transitions.is_empty() {
            return Ok(MovePlan::empty());
        }
        let copies: Vec<_> = transitions
            .iter()
            .filter(|transition| {
                let before = matches!(transition.from, Place::Register(_));
                before == (side == Side::Before)
            })
            .map(|&transition| copy_of(transition))
            .collect();
        Ok(parallel_copy::plan(&copies, self.copy_scratch)?)
    }

    /// The moves at the start or end of a block.
    ///
    /// # Errors
    ///
    /// Returns an error if the moves can't be ordered.
    pub fn moves_at(&self, point: Point) -> Result<MovePlan<R>, String> {
        let transitions = self.allocation.transitions_at(point);
        if transitions.is_empty() {
            return Ok(MovePlan::empty());
        }
        let copies: Vec<_> = transitions
            .iter()
            .map(|&transition| copy_of(transition))
            .collect();
        Ok(parallel_copy::plan(&copies, self.copy_scratch)?)
    }

    /// The moves on the edge from `from` to `target`.
    ///
    /// # Errors
    ///
    /// Returns an error if there is no such edge.
    pub fn edge_moves(&self, from: BlockId, target: BlockId) -> Result<&'a [Move<R>], String> {
        (self.allocation.moves_on(from, target)).ok_or_else(|| {
            format!(
                "{} b{} has no move plan to b{}",
                self.target,
                from.index(),
                target.index()
            )
        })
    }

    /// Returns whether the frame is open in each block of the program.
    /// `needs_frame` returns whether the target itself needs a frame in a
    /// block.
    ///
    /// A function often starts with a check that returns early. If that path
    /// doesn't open the frame, it doesn't have to save any registers.
    pub fn open_blocks(
        &self,
        entry: FunctionId,
        frames: &[Frame],
        needs_frame: impl Fn(&BlockPoints) -> bool,
    ) -> Vec<bool> {
        let blocks = &self.liveness.blocks;
        let needs = self.needing_frame(entry, frames, needs_frame);
        let mut free: Vec<bool> = needs.iter().map(|&needed| !needed).collect();
        let mut changed = true;
        while changed {
            changed = false;
            for layout in blocks.iter().rev() {
                let at = layout.block.index();
                if free[at]
                    && successors(self.selected.blocks[layout.block].terminator)
                        .into_iter()
                        .flatten()
                        .any(|target| !free[target.index()])
                {
                    free[at] = false;
                    changed = true;
                }
            }
        }
        let mut opened = needs;
        let mut pending: Vec<_> = (0..opened.len()).filter(|&at| opened[at]).collect();
        while let Some(at) = pending.pop() {
            for target in successors(self.selected.blocks[BlockId::at(at)].terminator)
                .into_iter()
                .flatten()
            {
                if !opened[target.index()] && !free[target.index()] {
                    opened[target.index()] = true;
                    pending.push(target.index());
                }
            }
        }
        self.keep_open_to_halts(&mut opened);
        opened
    }

    /// Keeps the frame open in blocks that halt and are only entered with the
    /// frame open. Closing it would restore registers that nothing reads
    /// again.
    fn keep_open_to_halts(&self, opened: &mut [bool]) {
        let mut entered = vec![Entered::Nowhere; opened.len()];
        for layout in &self.liveness.blocks {
            let from = layout.block;
            for target in successors(self.selected.blocks[from].terminator)
                .into_iter()
                .flatten()
            {
                let entry = &mut entered[target.index()];
                *entry = match (*entry, opened[from.index()]) {
                    (Entered::Nowhere | Entered::Open, true) => Entered::Open,
                    _ => Entered::Closed,
                };
            }
        }
        for layout in &self.liveness.blocks {
            let at = layout.block.index();
            if matches!(
                self.selected.blocks[layout.block].terminator,
                Terminator::Halt
            ) && entered[at] == Entered::Open
            {
                opened[at] = true;
            }
        }
    }

    fn needing_frame(
        &self,
        entry: FunctionId,
        frames: &[Frame],
        needs_frame: impl Fn(&BlockPoints) -> bool,
    ) -> Vec<bool> {
        let touching = self.points_touching_frame();
        let mut needs = vec![false; self.selected.blocks.len()];
        for layout in &self.liveness.blocks {
            let block = self.selected.blocks[layout.block];
            let (first, last) = (layout.entry.index(), layout.terminator.index());
            let frame = frames[block.owner.index()];
            // The address of a local may be used anywhere in its function.
            needs[layout.block.index()] = block.owner == entry
                || frame.locals > 0
                || frame.words == 0
                || needs_frame(layout)
                || touching[last + 1] > touching[first]
                || self.selected.order[block.instructions.range()]
                    .iter()
                    .any(|&id| {
                        let inst = self.selected.instructions[id];
                        // The callee writes its results to the area, even if
                        // the block doesn't read them.
                        inst.opcode.is_call_area_access()
                            || matches!(inst.immediate, Immediate::Function(callee) if callee.area > 0)
                    })
                || successors(block.terminator)
                    .into_iter()
                    .flatten()
                    .any(|target| self.has_frame_moves(layout.block, target));
        }
        needs
    }

    fn points_touching_frame(&self) -> Vec<u32> {
        let points = self
            .liveness
            .blocks
            .last()
            .map_or(0, |layout| layout.terminator.index() + 1);
        let mut before = vec![0u32; points + 1];
        for at in 0..points {
            let point = Point::at(at).expect("a point");
            let occupied = self.allocation.occupied(point);
            let live = self.allocation.has_spill_at(self.liveness, point)
                || self.callee_saved.iter().any(|&reg| occupied.contains(reg));
            let stored = self.allocation.stores_at(point).next().is_some();
            before[at + 1] = before[at] + u32::from(live || stored);
        }
        before
    }

    fn has_frame_moves(&self, from: BlockId, target: BlockId) -> bool {
        self.edge_moves(from, target).is_ok_and(|moves| {
            moves.iter().any(|movement| {
                let source = movement.source;
                matches!(source, Place::Frame(_)) || matches!(movement.destination, Place::Frame(_))
            })
        })
    }
}

const fn copy_of<R: Register>(transition: Transition<R>) -> Move<R> {
    Move::between(transition.from, transition.to)
}

/// Whether some cycle of calls grows the stack. A cycle of tail calls doesn't,
/// unless it also contains an ordinary call.
fn has_growing_cycle(calls: &[Vec<FunctionId>], tail_calls: &[Vec<FunctionId>]) -> bool {
    let mut either = calls.to_vec();
    for (callees, next) in either.iter_mut().zip(tail_calls) {
        callees.extend(next);
    }
    let mut cycles = vec![0; calls.len()];
    for (at, functions) in barb::rounds(&either).iter().enumerate() {
        for function in functions {
            cycles[function.index()] = at;
        }
    }
    (calls.iter().zip(&cycles))
        .any(|(callees, cycle)| (callees.iter()).any(|callee| cycles[callee.index()] == *cycle))
}

/// The definition and the number of uses of each value, computed once for the
/// whole program.
#[derive(Debug)]
pub struct Uses {
    definitions: Vec<Option<InstId>>,
    blocks: Vec<Option<BlockId>>,
    operands: Vec<u32>,
    branches: Vec<u32>,
}

impl Uses {
    #[must_use]
    pub fn of<X, R>(selected: &Selected<X, R>) -> Self {
        let mut uses = Self {
            definitions: vec![None; selected.widths.len()],
            blocks: vec![None; selected.instructions.len()],
            operands: vec![0; selected.widths.len()],
            branches: vec![0; selected.widths.len()],
        };
        for (at, instruction) in selected.instructions.iter().enumerate() {
            if let Some(result) = instruction.result {
                uses.definitions[result.index()].get_or_insert_with(|| InstId::at(at));
            }
        }
        // Selection leaves old operands in the list when it replaces them.
        // Counting those would make a value look like it has more readers
        // than it does.
        let mut read = |range: Range| {
            for &operand in &selected.operands[range.range()] {
                uses.operands[operand.index()] += 1;
            }
        };
        for (id, block) in selected.blocks.iter_enumerated() {
            for &instruction in &selected.order[block.instructions.range()] {
                uses.blocks[instruction.index()].get_or_insert(id);
                read(selected.instructions[instruction].operands);
            }
            match block.terminator {
                Terminator::Jump { args, .. } => read(args),
                Terminator::Branch {
                    condition,
                    then_args,
                    else_args,
                    ..
                } => {
                    uses.branches[condition.index()] += 1;
                    read(then_args);
                    read(else_args);
                }
                Terminator::Return { values, .. } => read(values),
                Terminator::Halt => {}
            }
        }
        uses
    }

    /// The instruction that defines `value`. Returns `None` for a parameter.
    #[must_use]
    pub fn definition(&self, value: VReg) -> Option<InstId> {
        self.definitions[value.index()]
    }

    /// The block that contains `instruction`, if any.
    #[must_use]
    pub fn block_of(&self, instruction: InstId) -> Option<BlockId> {
        self.blocks[instruction.index()]
    }

    /// Returns the number of reads of `value`, except as the condition of a
    /// branch.
    #[must_use]
    pub fn operand_reads(&self, value: VReg) -> u32 {
        self.operands[value.index()]
    }

    /// Returns the number of reads of `value`, including as the condition of
    /// a branch.
    #[must_use]
    pub fn reads(&self, value: VReg) -> u32 {
        self.operands[value.index()] + self.branches[value.index()]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_cycle_grows_the_stack_if_one_of_its_calls_returns() {
        let to = |callee| vec![FunctionId::at(callee)];
        let none = Vec::new;
        let grows = |calls: [Vec<FunctionId>; 2], tail_calls: [Vec<FunctionId>; 2]| {
            has_growing_cycle(&calls, &tail_calls)
        };
        assert!(!grows([to(1), none()], [none(), none()]));
        assert!(grows([to(0), none()], [none(), none()]));
        assert!(grows([to(1), to(0)], [none(), none()]));
        assert!(grows([to(1), none()], [none(), to(0)]));
        assert!(!grows([none(), none()], [to(1), to(0)]));
    }
}
