//! What a target with a register file reads from an allocation to emit it.
//!
//! [`Assigned`] gives the moves at each point and on each edge, the
//! registers each function saves for its caller, the size of its call areas,
//! and the blocks in which its frame is open. Emitting them is the target's.

use crate::FunctionId;
use crate::parallel_copy::{self, Copy as ParallelCopy, CopySource, Move, MovePlan, Place};
use crate::registers::{
    Allocation, BlockId, BlockPoints, InstId, InstPoints, Liveness, Location, Point, Terminator,
    Transition, VReg, place, successors,
};
use crate::selection::{Immediate, Opcode, Selected};
use crate::{FrameOrder, RegSet, Register};
use barb::index::Range;

/// Selected code with the allocation of its registers.
#[derive(Debug)]
pub struct Assigned<'a, X, R: 'static> {
    /// Starts each error reported.
    pub target: &'static str,
    pub selected: &'a Selected<X, R>,
    pub liveness: &'a Liveness,
    pub allocation: &'a Allocation<R>,
    pub uses: Uses,
    /// Where a cycle of moves among registers is broken.
    pub copy_scratch: R,
    pub callee_saved: &'static [R],
}

/// Which of the moves at an instruction's late point: a value leaves a
/// register before the instruction may write it, and comes back from memory
/// only after.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Before,
    After,
}

/// Whether the blocks a block is entered from have the frame open.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Entered {
    Nowhere,
    Open,
    Closed,
}

/// The words of stack a function's calls pass through.
#[derive(Clone, Copy, Debug, Default)]
pub struct CallAreas {
    /// What it passes to and receives from the functions it calls.
    pub outgoing: u32,
    /// What it reads from and writes to its caller's frame.
    pub incoming: u32,
}

impl<'a, X: Copy + Eq, R: Register> Assigned<'a, X, R> {
    #[must_use]
    pub fn owner_at(&self, point: Point) -> FunctionId {
        self.selected.blocks[self.liveness.block_at(point)].owner
    }

    /// Only recursion makes the depth of calls depend on the program's input.
    #[must_use]
    pub fn can_recurse(&self) -> bool {
        let count = self
            .selected
            .functions
            .iter()
            .map(|function| function.source.index() + 1)
            .max()
            .unwrap_or(0);
        let mut calls = vec![0usize; count];
        let mut callers = vec![Vec::new(); count];
        for block in &self.selected.blocks {
            for &id in &self.selected.order[block.instructions.range()] {
                let inst = self.selected.instructions[id];
                if let (Opcode::Call, Immediate::Function(callee)) = (inst.opcode, inst.immediate) {
                    calls[block.owner.index()] += 1;
                    callers[callee.function.index()].push(block.owner.index());
                }
            }
        }
        let mut leaves: Vec<usize> = (0..count).filter(|&at| calls[at] == 0).collect();
        let mut removed = 0;
        while let Some(leaf) = leaves.pop() {
            removed += 1;
            for &caller in &callers[leaf] {
                calls[caller] -= 1;
                if calls[caller] == 0 {
                    leaves.push(caller);
                }
            }
        }
        removed < count
    }

    /// The callee-saved registers each function writes. The entry saves none
    /// because it never returns.
    ///
    /// # Panics
    /// If the allocation has more points than a [`Point`] numbers.
    #[must_use]
    pub fn kept_for_callers(&self, entry: FunctionId) -> Vec<Vec<R>> {
        let functions = self.allocation.spill_slots.len();
        let mut used = vec![RegSet::EMPTY; functions];
        for layout in &self.liveness.blocks {
            let owner = self.selected.blocks[layout.block].owner.index();
            for at in layout.entry.index()..=layout.terminator.index() {
                let point = Point::at(at).expect("a point");
                used[owner] = used[owner].union(self.allocation.occupied(point));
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

    /// Where each function's slots and `saved` registers go in its frame.
    /// A saved register is written once and read at each return.
    #[must_use]
    pub fn frame_orders(&self, saved: &[Vec<R>]) -> Vec<FrameOrder> {
        let mut uses = vec![1; saved.len()];
        for block in &self.selected.blocks {
            if matches!(block.terminator, Terminator::Return { .. }) {
                uses[block.owner.index()] += 1;
            }
        }
        (saved.iter().zip(uses).enumerate())
            .map(|(owner, (saved, uses))| {
                let saved = u32::try_from(saved.len()).unwrap_or(u32::MAX);
                self.allocation
                    .frame_order(FunctionId::at(owner), saved, uses)
            })
            .collect()
    }

    /// Each function's call areas. A caller reuses one outgoing area for all
    /// its calls, and recursion gets a separate area in each activation.
    ///
    /// # Errors
    /// Where an area has more slots than can be counted.
    pub fn call_areas(&self) -> Result<Vec<CallAreas>, String> {
        let mut areas = vec![CallAreas::default(); self.allocation.spill_slots.len()];
        for block in &self.selected.blocks {
            for &id in &self.selected.order[block.instructions.range()] {
                let inst = self.selected.instructions[id];
                if let Immediate::Function(callee) = inst.immediate {
                    let outgoing = &mut areas[block.owner.index()].outgoing;
                    *outgoing = (*outgoing).max(callee.area);
                }
                let Immediate::Slot(slot) = inst.immediate else {
                    continue;
                };
                let count = slot
                    .checked_add(1)
                    .ok_or_else(|| format!("{} call area is too large", self.target))?;
                let areas = &mut areas[block.owner.index()];
                let area = match inst.opcode {
                    Opcode::LoadOutgoing | Opcode::StoreOutgoing => &mut areas.outgoing,
                    _ => &mut areas.incoming,
                };
                *area = (*area).max(count);
            }
        }
        Ok(areas)
    }

    /// How many bytes each function's locals take, by function.
    #[must_use]
    pub fn locals(&self) -> Vec<u32> {
        let mut locals = vec![0; self.allocation.spill_slots.len()];
        for function in &self.selected.functions {
            locals[function.source.index()] = function.locals;
        }
        locals
    }

    /// Whether `result`, which the last instruction of a block writes, is
    /// read only by the branch that ends the block.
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

    /// Whether `result`, which the instruction at `points` writes, is read
    /// only as the condition of a select that comes next, or after nothing
    /// but constants.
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

    /// The moves before an instruction: the transitions at its early point
    /// and each operand into the place the instruction reads it from.
    ///
    /// # Errors
    /// Where the moves cannot be ordered.
    pub fn setup_moves(&self, points: &InstPoints) -> Result<MovePlan<R>, String> {
        let inst = self.selected.instructions[points.instruction];
        let mut copies: Vec<_> = self
            .allocation
            .transitions_at(points.early)
            .iter()
            .map(|&transition| copy_of(transition))
            .collect();
        for at in inst.operands.range() {
            let copy = ParallelCopy::between(
                place(self.allocation.sources[at]),
                place(self.allocation.operands[at]),
            );
            if !copies.contains(&copy) {
                copies.push(copy);
            }
        }
        self.plan(&copies, points.early)
    }

    /// The moves at an instruction's late point that go on `side` of it.
    ///
    /// # Errors
    /// Where the moves cannot be ordered.
    pub fn late_moves(&self, points: &InstPoints, side: Side) -> Result<MovePlan<R>, String> {
        let transitions = self.allocation.transitions_at(points.late);
        if transitions.is_empty() {
            return Ok(MovePlan::empty());
        }
        let copies: Vec<_> = transitions
            .iter()
            .filter(|transition| {
                let before = matches!(transition.from, Location::Register(_));
                before == (side == Side::Before)
            })
            .map(|&transition| copy_of(transition))
            .collect();
        self.plan(&copies, points.late)
    }

    /// The moves at a point that no instruction sits at.
    ///
    /// # Errors
    /// Where the moves cannot be ordered.
    pub fn moves_at(&self, point: Point) -> Result<MovePlan<R>, String> {
        let transitions = self.allocation.transitions_at(point);
        if transitions.is_empty() {
            return Ok(MovePlan::empty());
        }
        let copies: Vec<_> = transitions
            .iter()
            .map(|&transition| copy_of(transition))
            .collect();
        self.plan(&copies, point)
    }

    /// The moves on the edge from `from` to `target`.
    ///
    /// # Errors
    /// Where the allocation planned none for that edge.
    pub fn edge_moves(&self, from: BlockId, target: BlockId) -> Result<&'a [Move<R>], String> {
        let edges = &self.allocation.edge_moves;
        edges[edges.partition_point(|edge| edge.from < from)..]
            .iter()
            .take_while(|edge| edge.from == from)
            .find(|edge| edge.target == target)
            .map(|edge| edge.moves.as_slice())
            .ok_or_else(|| {
                format!(
                    "{} b{} has no move plan to b{}",
                    self.target,
                    from.index(),
                    target.index()
                )
            })
    }

    /// The blocks in which a function's frame is open, indexed by block.
    /// `needs_frame` adds the target's own reasons for a block to need it.
    ///
    /// Opening the frame only where needed lets an early return that touches
    /// nothing skip saving callee-saved registers and making room it never
    /// uses.
    pub fn open_blocks(
        &self,
        entry: FunctionId,
        needs_frame: impl Fn(&BlockPoints) -> bool,
    ) -> Vec<bool> {
        let blocks = &self.liveness.blocks;
        let needs = self.needing_frame(entry, needs_frame);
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

    /// A block that never returns gives nothing back to a caller, so one
    /// entered only from blocks with the frame open stays in it: closing
    /// the frame on the way to a failure is code that restores what
    /// nothing reads again.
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
        needs_frame: impl Fn(&BlockPoints) -> bool,
    ) -> Vec<bool> {
        let touching = self.points_touching_frame();
        let locals = self.locals();
        let mut needs = vec![false; self.selected.blocks.len()];
        for layout in &self.liveness.blocks {
            let block = self.selected.blocks[layout.block];
            let (first, last) = (layout.entry.index(), layout.terminator.index());
            // The address of a local may be read anywhere in its function.
            needs[layout.block.index()] = block.owner == entry
                || locals[block.owner.index()] > 0
                || needs_frame(layout)
                || touching[last + 1] > touching[first]
                || self.selected.order[block.instructions.range()]
                    .iter()
                    .any(|&id| {
                        let inst = self.selected.instructions[id];
                        // A callee writes the area even where the block doesn't.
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
            let live = self.allocation.has_spill_at(point)
                || self.callee_saved.iter().any(|&reg| occupied.contains(reg));
            let stored = self.allocation.stores_at(point).next().is_some();
            before[at + 1] = before[at] + u32::from(live || stored);
        }
        before
    }

    fn has_frame_moves(&self, from: BlockId, target: BlockId) -> bool {
        self.edge_moves(from, target).is_ok_and(|moves| {
            moves.iter().any(|movement| {
                let CopySource::Place(source) = movement.source();
                matches!(source, Place::Frame(_))
                    || matches!(movement.destination(), Place::Frame(_))
            })
        })
    }

    fn plan(&self, copies: &[ParallelCopy<R>], at: Point) -> Result<MovePlan<R>, String> {
        let temporary = match parallel_copy::temporary(copies, Some(self.copy_scratch)) {
            Place::Frame(_) if self.allocation.spill_slots[self.owner_at(at).index()] == 0 => None,
            temporary => Some(temporary),
        };
        Ok(parallel_copy::plan(copies, temporary)?)
    }
}

const fn copy_of<R: Register>(transition: Transition<R>) -> ParallelCopy<R> {
    ParallelCopy::between(place(transition.from), place(transition.to))
}

/// Where each value is defined and how often it is read.
///
/// This is gathered once so that a query about one value does not cost as
/// much as the whole program.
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
        // Selection rewrites operands by appending new ones, and the old ones
        // read nothing. Counting them would make a number with one reader look
        // shared, and would materialize a condition only a branch tests.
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

    /// The instruction that writes `value`, where one does.
    #[must_use]
    pub fn definition(&self, value: VReg) -> Option<InstId> {
        self.definitions[value.index()]
    }

    /// The block `instruction` is in, where it is in one.
    #[must_use]
    pub fn block_of(&self, instruction: InstId) -> Option<BlockId> {
        self.blocks[instruction.index()]
    }

    /// How many operands of instructions, jumps and returns read `value`.
    #[must_use]
    pub fn operand_reads(&self, value: VReg) -> u32 {
        self.operands[value.index()]
    }

    /// How many operands read `value` and how many branches test it.
    #[must_use]
    pub fn reads(&self, value: VReg) -> u32 {
        self.operands[value.index()] + self.branches[value.index()]
    }
}
