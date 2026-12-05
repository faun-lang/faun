//! Register allocation for a machine with a file of registers.
//!
//! A target passes its code as [`Code`], which is made of blocks of
//! instructions over virtual registers. Each operand names its allowed
//! register set and any fixed or tied location. Each instruction names the
//! registers it clobbers or uses as scratch. Sets can describe banks, so this
//! module does not need to know target-specific register classes, aliases,
//! encodings or ABI rules.
//!
//! The result is sparse. It records where each operand is read and where it
//! was just before. It records where each result, parameter and condition
//! is. It records the moves made at the points where something moves, the
//! stores of values that are kept in memory, and which registers hold a
//! value at each point.
//!
//! The allocator traverses each block in order and keeps live values in
//! registers. When the registers run out, it puts in memory the value whose
//! next read is furthest ahead, counting loops. It splits at fixed operands,
//! ties, register-set requirements, scratch reservations, and clobbers. A
//! block starts with its values where an already allocated predecessor left
//! them, so an edge moves only what changed.

#[cfg(test)]
mod banks_tests;
mod distance;
mod spills;

use std::collections::VecDeque;

use rustc_hash::FxHashMap as HashMap;

use distance::Distances;

use super::parallel_copy::{
    self, Copy as ParallelCopy, CopySource, Move as CopyMove, Place, TransitionCost,
};
use super::{FrameSlot, FunctionId, RegSet, Register};
use barb::index::{BitSet, Pool, Range, index};

index!(pub VReg, BlockId, InstId);

/// A requirement on where an operand must be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constraint<R> {
    /// Any register permitted by the operand's allowed set.
    Any,
    Fixed(R),
    /// The same location as the operand at this position.
    ///
    /// Only the first position is supported here.
    Tied(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Def,
    Use,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Timing {
    Early,
    Late,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperandSpec<R> {
    pub role: Role,
    pub timing: Timing,
    pub constraint: Constraint<R>,
    /// Registers this operand may occupy, intersected with the target's
    /// register file.
    ///
    /// This set is independent of fixed and tied location constraints.
    pub allowed: RegSet,
}

/// Describes one instruction.
///
/// It records what the instruction reads, what it produces, and where each
/// of these must be. The requirements list the result first, if the
/// instruction has one, and then each operand. It also records what else the
/// instruction overwrites.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inst {
    pub operands: Range,
    pub result: Option<VReg>,
    pub specs: Range,
    pub scratch: RegSet,
    pub clobbers: RegSet,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Terminator<R: 'static> {
    Jump {
        target: BlockId,
        args: Range,
    },
    Branch {
        condition: VReg,
        allowed: RegSet,
        then_target: BlockId,
        then_args: Range,
        else_target: BlockId,
        else_args: Range,
    },
    /// Returns from the function with `values`.
    ///
    /// Each value is in the register at the same position in `registers`,
    /// which names one register for each value.
    Return {
        values: Range,
        registers: &'static [R],
    },
    Halt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block<R: 'static> {
    pub owner: FunctionId,
    pub params: Range,
    pub instructions: Range,
    pub terminator: Terminator<R>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Function {
    pub source: FunctionId,
    pub entry: BlockId,
}

/// The code a target passes to the allocator.
#[derive(Clone, Debug)]
pub struct Code<R: 'static> {
    /// The number of values.
    pub values: usize,
    pub operands: Vec<VReg>,
    pub instructions: Pool<InstId, Inst>,
    pub specs: Vec<OperandSpec<R>>,
    /// Each block's instructions, in order.
    pub order: Vec<InstId>,
    pub block_params: Vec<VReg>,
    pub block_param_specs: Vec<OperandSpec<R>>,
    pub blocks: Pool<BlockId, Block<R>>,
    pub functions: Vec<Function>,
    /// The registers a value may be held in.
    pub registers: Vec<R>,
    /// A register outside `registers` that moves between memory locations
    /// pass through.
    ///
    /// When no such move needs it, it breaks a cycle of moves. The target's
    /// lowering must transfer a complete scalar bit pattern between any
    /// allocatable register, this scratch register, and a frame slot.
    pub copy_scratch: Option<R>,
    /// Whether each block runs rarely, indexed by block.
    ///
    /// A block runs rarely when it calls code that a program reaches only on
    /// a path that is rarely taken.
    pub rare: Vec<bool>,
}

impl<R: Register> Code<R> {
    /// Returns where a cycle among `copies` is broken.
    ///
    /// This is the copying register when no copy between memory locations
    /// needs it, and otherwise slot zero.
    #[must_use]
    pub fn temporary(&self, copies: &[ParallelCopy<R>]) -> Place<R> {
        parallel_copy::temporary(copies, self.copy_scratch)
    }

    /// Returns where the operand at position `at` of `inst` must be.
    ///
    /// The positions count the result first.
    #[must_use]
    pub fn spec(&self, inst: &Inst, at: usize) -> Option<OperandSpec<R>> {
        self.specs[inst.specs.range()].get(at).copied()
    }
}

/// Allocates `code` and returns where each value is and the moves between.
///
/// It also returns the points at which the allocation was computed.
///
/// # Errors
///
/// Returns an error when the code requires more of the registers than there
/// are, or when the resulting allocation is not valid.
pub fn allocate<R: Register>(code: &Code<R>) -> Result<(Liveness, Allocation<R>), String> {
    let (liveness, allocation, _) = allocate_recording(code)?;
    Ok((liveness, allocation))
}

/// Allocates, and also records where every live value is at every point.
fn allocate_recording<R: Register>(
    code: &Code<R>,
) -> Result<(Liveness, Allocation<R>, States<R>), String> {
    verify_register_sets(code)?;
    let liveness = Liveness::build(code)?;
    let (allocation, states) = Allocator::new(code, &liveness)?.run()?;
    allocation.verify(code, &liveness)?;
    Ok((liveness, allocation, states))
}

/// The distance within which a read is soon enough to bring its value back
/// at a block's start.
///
/// See [`Allocator::entry_location`].
const ENTRY_RELOAD_DISTANCE: u32 = 64;

/// The number of steps of what a value becomes that are followed to find
/// the loop head awaiting it.
///
/// This is enough for a short run of arithmetic, but not for a whole body.
const DESTINATION_SEARCH_STEPS: usize = 8;

/// Returns the blocks that a block reaches through `terminator`.
#[must_use]
pub const fn successors<R: Copy>(terminator: Terminator<R>) -> [Option<BlockId>; 2] {
    match terminator {
        Terminator::Jump { target, .. } => [Some(target), None],
        Terminator::Branch {
            then_target,
            else_target,
            ..
        } => [Some(then_target), Some(else_target)],
        Terminator::Return { .. } | Terminator::Halt => [None, None],
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Point(u32);

impl Point {
    /// # Errors
    ///
    /// Returns an error when `index` is past four billion points.
    pub fn at(index: usize) -> Result<Self, String> {
        Ok(Self(
            u32::try_from(index).map_err(|_| "selected function has over 4G points")?,
        ))
    }

    /// # Panics
    ///
    /// Never panics on any machine whose pointers are at least 32 bits wide.
    #[must_use]
    pub fn index(self) -> usize {
        usize::try_from(self.0).expect("an allocation point that fits")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpillSlot(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Location<R> {
    Register(R),
    Spill(SpillSlot),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transition<R> {
    pub value: VReg,
    pub at: Point,
    pub from: Location<R>,
    pub to: Location<R>,
}

/// A write of a value to its slot, at the point where the value is produced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Store<R> {
    pub at: Point,
    pub register: R,
    pub slot: SpillSlot,
}

#[derive(Debug)]
pub struct EdgeMoves<R> {
    pub from: BlockId,
    pub target: BlockId,
    pub moves: Vec<CopyMove<R>>,
}

#[derive(Debug)]
pub struct Allocation<R> {
    /// Where each operand is read, at the same index as in
    /// [`Code::operands`].
    ///
    /// An instruction's operand is where the instruction reads it. A
    /// terminator's operand is where the terminator reads it.
    pub operands: Vec<Location<R>>,
    /// Where each operand of an instruction is just before the instruction,
    /// at the same index as in [`Code::operands`].
    ///
    /// A terminator's operand is where it is read.
    pub sources: Vec<Location<R>>,
    /// Where each instruction's result is produced.
    pub results: Vec<Option<Location<R>>>,
    /// Where each block parameter is on entry to its block, at the same
    /// index as in [`Code::block_params`].
    pub params: Vec<Location<R>>,
    /// Where each block's branch reads its condition.
    pub conditions: Vec<Option<Location<R>>>,
    /// The moves between where values are at one point and where they are
    /// at the next, ordered by point.
    pub transitions: Vec<Transition<R>>,
    pub operand_moves: Vec<Vec<CopyMove<R>>>,
    pub edge_moves: Vec<EdgeMoves<R>>,
    pub edge_cost: TransitionCost,
    pub edges: u32,
    pub spill_slots: Vec<u32>,
    /// The stores of each value that is written to memory where it is
    /// produced.
    ///
    /// Each store is at the point where the value is produced, from the
    /// register it is produced in. The stores are ordered by point. A value
    /// never changes, so its slot contains it from then on. Every other value
    /// is written where it goes into memory, and only where no path to that
    /// place has written it already. The transitions and edge moves keep only
    /// the moves into memory that write.
    pub stores: Vec<Store<R>>,
    /// The registers that contain a value at each point, and whether a
    /// value is kept in memory there.
    occupancy: Vec<Occupancy>,
    index: Index,
}

#[derive(Clone, Copy, Debug, Default)]
struct Occupancy {
    occupied: RegSet,
    spilled: bool,
}

/// The positions of each value's and each point's entries in the lists of
/// an allocation.
///
/// With it, a lookup for one value or point searches only that value's or
/// point's own entries.
#[derive(Debug, Default)]
struct Index {
    /// Where each point's transitions start, followed by where the last
    /// point's transitions end.
    transitions: Vec<u32>,
    /// Where each point's stores start, followed by where the last point's
    /// stores end.
    stores: Vec<u32>,
}

impl Index {
    fn new<R>(allocation: &Allocation<R>, points: usize) -> Self {
        Self {
            transitions: runs(&allocation.transitions, points, |transition| {
                transition.at.index()
            }),
            stores: runs(&allocation.stores, points, |store| store.at.index()),
        }
    }
}

/// Returns the positions that `start..end` names, as indices.
fn span(start: u32, end: u32) -> std::ops::Range<usize> {
    usize::try_from(start).expect("u32 fits usize")..usize::try_from(end).expect("u32 fits usize")
}

/// Returns the run that `starts` gives for key `at`.
fn run_of(starts: &[u32], at: usize) -> std::ops::Range<usize> {
    span(starts[at], starts[at + 1])
}

/// Returns where the run of each key below `keys` starts in `items`, which
/// is ordered by key, followed by where the last run ends.
fn runs<T>(items: &[T], keys: usize, key: impl Fn(&T) -> usize) -> Vec<u32> {
    let mut starts = vec![0; keys + 1];
    for item in items {
        starts[key(item) + 1] += 1;
    }
    for at in 1..starts.len() {
        starts[at] += starts[at - 1];
    }
    starts
}

#[derive(Debug)]
pub struct InstPoints {
    pub instruction: InstId,
    pub early: Point,
    pub late: Point,
}

#[derive(Debug)]
pub struct BlockPoints {
    pub block: BlockId,
    pub entry: Point,
    pub instructions: Vec<InstPoints>,
    pub terminator: Point,
}

/// The values live at each point, and where each block's points are.
///
/// Liveness never crosses from one function into another, so each function
/// is solved over its own values alone. A point stores only the values live
/// there, so the cost depends on what the program keeps live, not on every
/// value at every point.
#[derive(Debug)]
pub struct Liveness {
    /// The live values of every point, stored one point after another.
    live: Vec<VReg>,
    /// The range of `live` that contains each point's values.
    at: Vec<LiveSpan>,
    /// The block that contains each point.
    point_blocks: Vec<BlockId>,
    pub blocks: Vec<BlockPoints>,
}

/// Where one point's values start and end in [`Liveness::live`].
#[derive(Clone, Copy, Debug)]
struct LiveSpan {
    start: u32,
    end: u32,
}

/// The values live at one point, in ascending order.
#[derive(Clone, Copy, Debug)]
struct LiveSet<'a>(&'a [VReg]);

impl LiveSet<'_> {
    fn iter(&self) -> impl Iterator<Item = VReg> + '_ {
        self.0.iter().copied()
    }

    fn contains(&self, value: VReg) -> bool {
        self.0.binary_search(&value).is_ok()
    }

    /// Returns the position of `value` among the members, if it is a member.
    fn position(&self, value: VReg) -> Option<usize> {
        self.0.binary_search(&value).ok()
    }

    const fn len(&self) -> usize {
        self.0.len()
    }
}

// A value's number within the function that contains it.
index!(Local);

/// A few locals, in ascending order.
#[derive(Default)]
struct SortedSet(Vec<Local>);

impl SortedSet {
    fn clear(&mut self) {
        self.0.clear();
    }

    /// Adds each of `locals`, given in ascending order, to a set that is
    /// empty.
    fn extend(&mut self, locals: impl Iterator<Item = Local>) {
        self.0.extend(locals);
    }

    fn insert(&mut self, local: Local) {
        if let Err(at) = self.0.binary_search(&local) {
            self.0.insert(at, local);
        }
    }

    /// Adds the value that each of these locals numbers to `entries`, and
    /// returns where those values are in it.
    fn append_values_to(&self, values: &[VReg], entries: &mut Vec<VReg>) -> LiveSpan {
        let start = u32::try_from(entries.len()).expect("fewer than 4G live entries");
        entries.extend(self.0.iter().map(|local| values[local.index()]));
        let end = u32::try_from(entries.len()).expect("fewer than 4G live entries");
        LiveSpan { start, end }
    }

    fn remove(&mut self, local: Local) {
        if let Ok(at) = self.0.binary_search(&local) {
            self.0.remove(at);
        }
    }
}

/// Where each live value is at each point allocated so far.
///
/// A point's locations line up with its live values, so they are stored the
/// same way as the live values. They are stored one point after another, at
/// the same positions as the live values.
struct States<R> {
    locations: Vec<Location<R>>,
    /// The block each point allocated so far is in.
    blocks: Vec<Option<BlockId>>,
}

impl<R: Copy> States<R> {
    /// Returns the location of `value` at `point`, if it is live there.
    #[cfg(test)]
    fn location(&self, liveness: &Liveness, point: Point, value: VReg) -> Option<Location<R>> {
        self.at(liveness, point.index())?.location(value)
    }

    fn new(liveness: &Liveness) -> Self {
        Self {
            locations: vec![Location::Spill(SpillSlot(0)); liveness.live.len()],
            blocks: vec![None; liveness.points()],
        }
    }

    /// Returns the locations of the values live at the point numbered `at`,
    /// once that point is allocated.
    fn at<'a>(&'a self, liveness: &'a Liveness, at: usize) -> Option<PointState<'a, R>> {
        let block = self.blocks[at]?;
        let LiveSpan { start, end } = liveness.at[at];
        Some(PointState {
            block,
            live: liveness.live_at(at),
            locations: &self.locations[span(start, end)],
        })
    }
}

/// The location of each value that is live at one point.
#[derive(Clone, Copy, Debug)]
struct PointState<'a, R> {
    block: BlockId,
    live: LiveSet<'a>,
    locations: &'a [Location<R>],
}

impl<R: Copy> PointState<'_, R> {
    /// Returns the location of `value` at this point, if it is live.
    fn location(&self, value: VReg) -> Option<Location<R>> {
        Some(self.locations[self.live.position(value)?])
    }

    /// Returns each live value with its location, in ascending order of
    /// value.
    fn values(&self) -> impl Iterator<Item = (VReg, Location<R>)> + '_ {
        self.live.iter().zip(self.locations.iter().copied())
    }
}

impl Liveness {
    /// Returns the values live at `point`.
    fn live(&self, point: Point) -> LiveSet<'_> {
        self.live_at(point.index())
    }

    /// Returns the values live at the point numbered `at`.
    fn live_at(&self, at: usize) -> LiveSet<'_> {
        let LiveSpan { start, end } = self.at[at];
        LiveSet(&self.live[span(start, end)])
    }

    /// Returns the number of points.
    const fn points(&self) -> usize {
        self.at.len()
    }

    /// Returns the block that contains `point`.
    ///
    /// # Panics
    ///
    /// Panics if `point` is past every block.
    #[must_use]
    pub fn block_at(&self, point: Point) -> BlockId {
        self.point_blocks[point.index()]
    }

    fn build<R: Register>(code: &Code<R>) -> Result<Self, String> {
        let (blocks, points) = number_points(code)?;
        // Each block occupies a consecutive run of points, and the blocks
        // follow one another in order.
        let mut point_blocks = Vec::with_capacity(points);
        for layout in &blocks {
            point_blocks.resize(layout.terminator.index() + 1, layout.block);
        }
        let mut liveness = Self {
            live: Vec::new(),
            at: vec![LiveSpan { start: 0, end: 0 }; points],
            point_blocks,
            blocks,
        };
        let mut by_function = vec![Vec::new(); function_count(code)];
        for (id, block) in code.blocks.iter_enumerated() {
            by_function[block.owner.index()].push(id);
        }
        let mut numbering = Numbering {
            local: vec![None; code.values],
            position: vec![0; code.blocks.len()],
        };
        for function in &by_function {
            liveness.solve_function(code, function, &mut numbering);
        }
        Ok(liveness)
    }

    /// Fills in the live values at the points of one function's `blocks`.
    ///
    /// It first solves which values are live out of each block. Then it
    /// traverses each block backward from its end.
    fn solve_function<R: Register>(
        &mut self,
        code: &Code<R>,
        blocks: &[BlockId],
        numbering: &mut Numbering,
    ) {
        let values = numbering.number(code, blocks);
        let number = |value: VReg| numbering.local[value.index()].expect("a value of its function");
        let live_out = live_out(code, blocks, values.len(), numbering);
        // The live values are carried backward through each block in a set
        // whose cost is proportional to the number of values it contains.
        // This is because most of a large function's values are dead at any
        // one point. The set is kept in the order of the values' numbers,
        // which is the order in which each point records it.
        let mut live = SortedSet::default();
        let mut live_entries = std::mem::take(&mut self.live);
        let mut members = |live: &SortedSet| live.append_values_to(&values, &mut live_entries);
        for (at, &id) in blocks.iter().enumerate() {
            let layout = &self.blocks[id.index()];
            let block = code.blocks[id];
            live.clear();
            live.extend(live_out[at].iter());
            let live = &mut live;
            visit_terminator_values(code, block.terminator, |value| {
                live.insert(number(value));
            });
            self.at[layout.terminator.index()] = members(live);
            for points in layout.instructions.iter().rev() {
                let inst = code.instructions[points.instruction];
                if let Some(result) = inst.result {
                    live.insert(number(result));
                    self.at[points.late.index()] = members(live);
                    live.remove(number(result));
                } else {
                    self.at[points.late.index()] = members(live);
                }
                for &operand in &code.operands[inst.operands.range()] {
                    live.insert(number(operand));
                }
                self.at[points.early.index()] = members(live);
            }
            for &param in &code.block_params[block.params.range()] {
                live.insert(number(param));
            }
            self.at[layout.entry.index()] = members(live);
        }
        self.live = live_entries;
        numbering.forget(&values);
    }
}

/// Numbers each block's points consecutively, in block order.
///
/// A block has an entry point, an early and a late point for each
/// instruction, and a terminator point. Returns the points of each block and
/// the total number of points.
fn number_points<R: Register>(code: &Code<R>) -> Result<(Vec<BlockPoints>, usize), String> {
    let mut cursor = 0;
    let mut blocks = Vec::with_capacity(code.blocks.len());
    for (id, block) in code.blocks.iter_enumerated() {
        let entry = Point::at(cursor)?;
        cursor += 1;
        let mut instructions = Vec::with_capacity(block.instructions.len());
        for &instruction in &code.order[block.instructions.range()] {
            let early = Point::at(cursor)?;
            let late = Point::at(cursor + 1)?;
            cursor += 2;
            instructions.push(InstPoints {
                instruction,
                early,
                late,
            });
        }
        let terminator = Point::at(cursor)?;
        cursor += 1;
        blocks.push(BlockPoints {
            block: id,
            entry,
            instructions,
            terminator,
        });
    }
    Ok((blocks, cursor))
}

/// Returns the values live out of each of one function's `blocks`.
///
/// The sets range over the function's `bound` local numbers. They are
/// solved to a fixed point over the function's CFG.
fn live_out<R: Register>(
    code: &Code<R>,
    blocks: &[BlockId],
    bound: usize,
    numbering: &Numbering,
) -> Vec<BitSet<Local>> {
    let number = |value: VReg| numbering.local[value.index()].expect("a value of its function");
    let UsesAndDefs { uses, defs } = block_uses_and_defs(code, blocks, bound, number);
    let mut live_in = vec![BitSet::new(bound); blocks.len()];
    let mut live_out = live_in.clone();
    let mut incoming = BitSet::new(bound);
    // Propagate live-in changes only to the predecessors that read them.
    // Seed every block, including disconnected ones, in reverse block order.
    let mut predecessors = vec![Vec::new(); blocks.len()];
    for (at, &id) in blocks.iter().enumerate() {
        for successor in successors(code.blocks[id].terminator).into_iter().flatten() {
            predecessors[numbering.position[successor.index()]].push(at);
        }
    }
    let mut pending: VecDeque<_> = (0..blocks.len()).rev().collect();
    let mut queued = vec![true; blocks.len()];
    while let Some(at) = pending.pop_front() {
        queued[at] = false;
        for successor in successors(code.blocks[blocks[at]].terminator)
            .into_iter()
            .flatten()
        {
            live_out[at].union_with(&live_in[numbering.position[successor.index()]]);
        }
        // Live-out can grow even when the new values are all defined here.
        incoming.clone_from(&live_out[at]);
        incoming.subtract(&defs[at]);
        incoming.union_with(&uses[at]);
        if incoming != live_in[at] {
            live_in[at].clone_from(&incoming);
            for &predecessor in &predecessors[at] {
                if !queued[predecessor] {
                    queued[predecessor] = true;
                    pending.push_back(predecessor);
                }
            }
        }
    }
    live_out
}

/// Numbers assigned within one function at a time, reused across functions.
///
/// They are each value's local number, and each block's position among the
/// blocks of its function.
struct Numbering {
    local: Vec<Option<Local>>,
    position: Vec<usize>,
}

impl Numbering {
    /// Assigns a local number to every value that `blocks` name.
    ///
    /// The numbers follow the ascending order of the values themselves, so a
    /// local set lists its members in the same order as the program's
    /// numbering. Returns the values, indexed by local number.
    fn number<R: Register>(&mut self, code: &Code<R>, blocks: &[BlockId]) -> Vec<VReg> {
        let mut values = Vec::new();
        for (at, &id) in blocks.iter().enumerate() {
            self.position[id.index()] = at;
            let block = code.blocks[id];
            values.extend_from_slice(&code.block_params[block.params.range()]);
            for &instruction in &code.order[block.instructions.range()] {
                let inst = code.instructions[instruction];
                values.extend(inst.result);
                values.extend_from_slice(&code.operands[inst.operands.range()]);
            }
            visit_terminator_values(code, block.terminator, |value| values.push(value));
        }
        values.sort_unstable();
        values.dedup();
        for (at, &value) in values.iter().enumerate() {
            self.local[value.index()] = Some(Local::at(at));
        }
        values
    }

    fn forget(&mut self, values: &[VReg]) {
        for &value in values {
            self.local[value.index()] = None;
        }
    }
}

/// Returns the values each of `blocks` reads before defining them, and the
/// values it defines.
///
/// Both sets range over the function's local numbers.
fn block_uses_and_defs<R: Register>(
    code: &Code<R>,
    blocks: &[BlockId],
    bound: usize,
    number: impl Fn(VReg) -> Local,
) -> UsesAndDefs {
    let mut uses = vec![BitSet::new(bound); blocks.len()];
    let mut defs = uses.clone();
    for (at, &id) in blocks.iter().enumerate() {
        let block = code.blocks[id];
        for &param in &code.block_params[block.params.range()] {
            defs[at].insert(number(param));
        }
        for &instruction in &code.order[block.instructions.range()] {
            let inst = code.instructions[instruction];
            for &operand in &code.operands[inst.operands.range()] {
                if !defs[at].contains(number(operand)) {
                    uses[at].insert(number(operand));
                }
            }
            if let Some(result) = inst.result {
                defs[at].insert(number(result));
            }
        }
        let (block_uses, block_defs) = (&mut uses[at], &defs[at]);
        visit_terminator_values(code, block.terminator, |value| {
            if !block_defs.contains(number(value)) {
                block_uses.insert(number(value));
            }
        });
    }
    UsesAndDefs { uses, defs }
}

/// What each block of one function reads before defining, and defines.
#[derive(Debug)]
struct UsesAndDefs {
    uses: Vec<BitSet<Local>>,
    defs: Vec<BitSet<Local>>,
}

fn visit_terminator_values<R: Register>(
    code: &Code<R>,
    terminator: Terminator<R>,
    mut visit: impl FnMut(VReg),
) {
    match terminator {
        Terminator::Jump { args, .. } => {
            for &value in &code.operands[args.range()] {
                visit(value);
            }
        }
        Terminator::Branch {
            condition,
            then_args,
            else_args,
            ..
        } => {
            visit(condition);
            for &value in code.operands[then_args.range()]
                .iter()
                .chain(&code.operands[else_args.range()])
            {
                visit(value);
            }
        }
        Terminator::Return { values, .. } => {
            for &value in &code.operands[values.range()] {
                visit(value);
            }
        }
        Terminator::Halt => {}
    }
}

/// The location of each value.
///
/// It also stores each register's occupant and the list of values that are
/// placed at all. Finding which value is in a register, or releasing the
/// values that are no longer live, then costs time in proportion to the
/// placed values rather than to every value in the program.
struct Placement<R> {
    locations: Vec<Option<Location<R>>>,
    occupants: [Option<VReg>; 64],
    placed: Vec<VReg>,
}

impl<R: Register> Placement<R> {
    fn new(values: usize) -> Self {
        Self {
            locations: vec![None; values],
            occupants: [None; 64],
            placed: Vec::new(),
        }
    }

    fn get(&self, value: VReg) -> Option<Location<R>> {
        self.locations[value.index()]
    }

    /// Places `value` at `location`, which the register's previous occupant
    /// has already left.
    fn set(&mut self, value: VReg, location: Location<R>) {
        match self.locations[value.index()] {
            Some(Location::Register(reg)) => {
                if self.occupants[usize::from(reg.number())] == Some(value) {
                    self.occupants[usize::from(reg.number())] = None;
                }
            }
            Some(Location::Spill(_)) => {}
            None => self.placed.push(value),
        }
        if let Location::Register(reg) = location {
            self.occupants[usize::from(reg.number())] = Some(value);
        }
        self.locations[value.index()] = Some(location);
    }

    fn occupant(&self, reg: R) -> Option<VReg> {
        self.occupants[usize::from(reg.number())]
    }

    /// Releases every placed value for which `keep` returns false.
    fn keep(&mut self, keep: impl Fn(VReg) -> bool) {
        let (locations, occupants) = (&mut self.locations, &mut self.occupants);
        self.placed.retain(|&value| {
            if keep(value) {
                return true;
            }
            if let Some(Location::Register(reg)) = locations[value.index()] {
                occupants[usize::from(reg.number())] = None;
            }
            locations[value.index()] = None;
            false
        });
    }
}

/// The locations where an allocation puts each operand, result, parameter
/// and condition.
struct Placed<R> {
    operands: Vec<Location<R>>,
    sources: Vec<Location<R>>,
    results: Vec<Option<Location<R>>>,
    params: Vec<Location<R>>,
    conditions: Vec<Option<Location<R>>>,
}

struct Allocator<'a, R: 'static> {
    code: &'a Code<R>,
    liveness: &'a Liveness,
    states: States<R>,
    placement: Placement<R>,
    /// For each value, the register it is best defined in, when every fixed
    /// use of it agrees on one register.
    preferred: Vec<Option<R>>,
    /// The preferred bank for placement that is otherwise unconstrained.
    ///
    /// Definitions bound it, and uses that agree narrow it. A use can still
    /// request another bank.
    homes: Vec<RegSet>,
    /// For each value passed along an edge, indexed by value, the block it is
    /// passed to and the parameter it becomes in that block.
    passed_to: Vec<Vec<PassedAs>>,
    /// For each value, the value an instruction overwrites it with, if an
    /// instruction does.
    overwritten: Vec<Option<VReg>>,
    /// Whether each block is the head of a loop, indexed by block.
    loop_heads: Vec<bool>,
    operand_locations: Vec<Option<Vec<Location<R>>>>,
    /// The moves between consecutive points of a block, in order, each
    /// added as it is recorded.
    transitions: Vec<Transition<R>>,
    /// For each recorded point, the registers that hold a value, and whether
    /// some value is kept in memory there.
    occupancy: Vec<Occupancy>,
    operand_moves: Vec<Option<Vec<CopyMove<R>>>>,
    edge_moves: Vec<EdgeMoves<R>>,
    edge_cost: TransitionCost,
    edges: u32,
    value_spills: Vec<Option<SpillSlot>>,
    /// The function whose blocks are being allocated.
    owner: FunctionId,
    /// Each function's next spill slot. Slots are numbered within a
    /// function, so its frame contains only the values it spills.
    next_spill: Vec<u32>,
    /// The registers that the instruction being allocated reads, writes or
    /// uses as scratch.
    ///
    /// A value moved out of its register may be kept in any other register.
    busy: RegSet,
    /// For each value, every register that some instruction it is live
    /// across writes or needs.
    ///
    /// A register outside this set can hold the value without it having to
    /// move.
    hazards: Vec<RegSet>,
    /// How far each value is from its next read.
    ///
    /// When registers run out, the value whose next read is furthest ahead is
    /// kept in memory.
    distances: Distances,
    /// The block and point being allocated.
    now: Position,
    /// The largest number of values live at once in each block.
    pressure: Vec<usize>,
    /// Space, indexed by value, to record which banks each value seen in a
    /// loop takes up room in.
    ///
    /// Every entry is zero between loops.
    value_banks: Vec<u64>,
}

/// The block a value is passed to along an edge, and the parameter it
/// becomes there.
#[derive(Clone, Copy, Debug)]
struct PassedAs {
    target: BlockId,
    param: VReg,
}

#[derive(Clone, Copy, Debug)]
struct Position {
    block: BlockId,
    point: Point,
}

impl Position {
    const START: Self = Self {
        block: BlockId(0),
        point: Point(0),
    };
}

/// The registers where already allocated blocks await a value.
#[derive(Clone, Copy, Debug)]
struct Destinations<R> {
    /// Where a loop's head awaits it.
    loop_head: Option<R>,
    /// Where the first block found awaiting it does.
    first: Option<R>,
}

/// A predecessor of a block, with the arguments it passes to the block.
#[derive(Clone, Copy, Debug)]
struct Predecessor {
    from: BlockId,
    args: Range,
}

/// Where an allocated predecessor leaves its values, with the arguments it
/// passes to the block.
#[derive(Clone, Copy, Debug)]
struct Incoming<'a, R> {
    state: PointState<'a, R>,
    args: Range,
}

/// A bank, with the most values that take room in it at once.
#[derive(Clone, Copy, Debug)]
struct BankPressure {
    bank: RegSet,
    most: usize,
}

impl<'a, R: Register> Allocator<'a, R> {
    fn new(code: &'a Code<R>, liveness: &'a Liveness) -> Result<Self, String> {
        if code.values > usize::try_from(u32::MAX).expect("u32 fits usize") {
            return Err("selected allocation has over 4G values".to_owned());
        }
        Ok(Self {
            code,
            liveness,
            states: States::new(liveness),
            placement: Placement::new(code.values),
            preferred: preferred_registers(code),
            homes: preferred_sets(code),
            passed_to: passed_to(code),
            overwritten: overwritten(code),
            loop_heads: distance::loop_heads(code),
            operand_locations: vec![None; code.instructions.len()],
            transitions: Vec::new(),
            occupancy: vec![Occupancy::default(); liveness.points()],
            operand_moves: vec![None; code.instructions.len()],
            edge_moves: Vec::new(),
            edge_cost: TransitionCost::default(),
            edges: 0,
            value_spills: vec![None; code.values],
            // Set as each block is allocated.
            owner: FunctionId::at(0),
            // Slot zero is reserved for breaking parallel-copy cycles.
            next_spill: vec![1; function_count(code)],
            busy: RegSet::EMPTY,
            hazards: hazards(code, liveness),
            distances: Distances::new(code, liveness),
            now: Position::START,
            pressure: liveness
                .blocks
                .iter()
                .map(|points| {
                    let (start, end) = (points.entry.index(), points.terminator.index());
                    (start..=end)
                        .map(|at| liveness.live_at(at).len())
                        .max()
                        .unwrap_or(0)
                })
                .collect(),
            value_banks: vec![0; code.values],
        })
    }

    fn run(mut self) -> Result<(Allocation<R>, States<R>), String> {
        self.allocate_blocks()?;
        let spills = self.place_spills(&predecessors(self.code, self.liveness));
        self.plan_edges(&spills)?;
        self.verify_states()?;
        let stores = self.stores(&spills);
        let placed = self.placed()?;
        let operand_moves =
            collect_instruction_data(std::mem::take(&mut self.operand_moves), "operand move plan")?;
        let mut spill_slots = function_spill_slots(
            self.code,
            self.liveness,
            &self.states,
            &self.transitions,
            &operand_moves,
            &self.edge_moves,
        )?;
        widen_for_stores(self.code, self.liveness, &stores, &mut spill_slots)?;
        let mut allocation = Allocation {
            index: Index::default(),
            operands: placed.operands,
            sources: placed.sources,
            results: placed.results,
            params: placed.params,
            conditions: placed.conditions,
            transitions: self.transitions,
            occupancy: self.occupancy,
            operand_moves,
            edge_moves: self.edge_moves,
            edge_cost: self.edge_cost,
            edges: self.edges,
            spill_slots,
            stores,
        };
        allocation.index = Index::new(&allocation, self.liveness.points());
        Ok((allocation, self.states))
    }

    /// Allocates each block in order.
    ///
    /// Each block starts with its values where an already allocated
    /// predecessor left them. See [`allocation_order`].
    fn allocate_blocks(&mut self) -> Result<(), String> {
        let predecessors = predecessors(self.code, self.liveness);
        let successors = successor_lists(self.code, self.liveness);
        for at in allocation_order(self.liveness, &predecessors, &successors, &self.code.rare) {
            let layout = &self.liveness.blocks[at];
            self.owner = self.code.blocks[layout.block].owner;
            self.placement.keep(|_| false);
            self.inherit(layout, &predecessors[layout.block.index()]);
            self.spill_across_loop(layout, &predecessors[layout.block.index()])?;
            self.settle_for_loop(layout, &predecessors[layout.block.index()]);
            self.allocate_entry(layout)?;
            for points in &layout.instructions {
                self.allocate_instruction(layout.block, points)?;
            }
            self.allocate_terminator(layout)?;
        }
        // Each block's moves are recorded as the block is allocated, and a
        // deferred block is allocated out of order.
        if !self
            .transitions
            .is_sorted_by_key(|transition| transition.at.0)
        {
            self.transitions.sort_by_key(|transition| transition.at.0);
        }
        Ok(())
    }

    /// Returns a store for each value that is written to memory where it is
    /// defined.
    ///
    /// Each store is made where the value is defined, from the register it
    /// is defined in. For an instruction's result, that is after the
    /// instruction. For a block's parameter, it is on entry to the block. A
    /// value passed to a block already in memory was written there by the
    /// edge.
    fn stores(&self, spills: &spills::Spills) -> Vec<Store<R>> {
        let mut stores = Vec::new();
        let mut record_store = |point: Point, value: VReg| {
            if let Some(slot) = self.value_spills[value.index()]
                && spills.at_definition[value.index()]
                && let Ok(Location::Register(reg)) = self.location(point, value)
            {
                stores.push(Store {
                    at: point,
                    register: reg,
                    slot,
                });
            }
        };
        for layout in &self.liveness.blocks {
            let block = self.code.blocks[layout.block];
            for &param in &self.code.block_params[block.params.range()] {
                record_store(layout.entry, param);
            }
            for points in &layout.instructions {
                if let Some(result) = self.code.instructions[points.instruction].result {
                    record_store(points.late, result);
                }
            }
        }
        stores.sort_by_key(|store| store.at.0);
        stores
    }

    /// Starts a block with the values an already allocated predecessor
    /// forwards to it, placed where that predecessor left them.
    ///
    /// Each value live across the edge starts where it was. Each parameter
    /// starts in the register its argument was in. A block started from
    /// scratch would place everything in whatever order it encountered it,
    /// and every edge into it would then move everything back.
    fn inherit(&mut self, layout: &BlockPoints, predecessors: &[Predecessor]) {
        for (value, location) in self.predecessor_locations(layout, predecessors) {
            let free = match location {
                Location::Register(reg) => self.placement.occupant(reg).is_none(),
                Location::Spill(_) => true,
            };
            if free && self.placement.get(value).is_none() {
                self.placement.set(value, location);
            }
        }
    }

    /// At the head of a loop, spills values that nothing in the loop reads,
    /// as Braun and Hack do at the head of a loop.
    ///
    /// The number of values spilled is how many more values the loop holds
    /// than there are registers. They stay in memory from the head onward.
    /// Registers are counted bank by bank. A value that only one bank holds
    /// takes no room in another. Counting every register in the file as
    /// room for it would instead leave the loop to spill what it runs short
    /// of on every iteration, and leave the back edge to reload it.
    fn spill_across_loop(
        &mut self,
        layout: &BlockPoints,
        predecessors: &[Predecessor],
    ) -> Result<(), String> {
        let Some(last) = self.loop_end(predecessors) else {
            return Ok(());
        };
        let mut candidates = self.unread_in_loop(layout);
        if candidates.is_empty() || !self.can_run_short(last, layout) {
            return Ok(());
        }
        let pressures = self.pressures(&candidates, layout, last);
        let mut sorted = false;
        for BankPressure { bank, most } in pressures {
            let over = self.over_in_bank(layout, bank, most);
            if over == 0 {
                continue;
            }
            if !sorted {
                candidates.sort_by_cached_key(|&value| {
                    std::cmp::Reverse(self.distances.next(
                        self.liveness,
                        layout.block,
                        layout.entry,
                        value,
                    ))
                });
                sorted = true;
            }
            let chosen: Vec<_> = candidates
                .iter()
                .copied()
                .filter(|&value| self.takes_room_in(value, bank))
                .take(over)
                .collect();
            for &value in &chosen {
                let slot = self.spill(value)?;
                self.placement.set(value, slot);
            }
            candidates.retain(|value| !chosen.contains(value));
        }
        Ok(())
    }

    /// Returns each bank that the loop from `layout`'s block to the block
    /// numbered `last` holds values in, with the most it holds there at once.
    ///
    /// When the values in `candidates` share the narrowest bank, returns that
    /// one bank and counts everything live in it. Otherwise, counts bank by
    /// bank.
    fn pressures(
        &mut self,
        candidates: &[VReg],
        layout: &BlockPoints,
        last: usize,
    ) -> Vec<BankPressure> {
        match self.one_bank(candidates, layout) {
            Some(bank) => {
                // A value already in memory, from any bank, counts here as
                // providing its own room, because it is counted among
                // everything live.
                let elsewhere = self
                    .liveness
                    .live(layout.entry)
                    .iter()
                    .filter(|&value| matches!(self.placement.get(value), Some(Location::Spill(_))))
                    .filter(|&value| !self.takes_room_in(value, bank))
                    .count();
                vec![BankPressure {
                    bank,
                    most: self.most_live(layout, last).saturating_sub(elsewhere),
                }]
            }
            None => self.loop_pressures(layout, last),
        }
    }

    /// Returns whether a loop from `layout`'s block to the block numbered
    /// `last` may hold more values at once than some bank has registers.
    ///
    /// Only the banks that hold the loop's starting values are considered.
    /// When the registers of the narrowest of those banks could hold
    /// everything the loop holds, no bank runs short, and the loop need not
    /// be counted bank by bank.
    fn can_run_short(&self, last: usize, layout: &BlockPoints) -> bool {
        let narrowest = self
            .liveness
            .live(layout.entry)
            .iter()
            .map(|value| {
                let home = self.homes[value.index()];
                self.code
                    .registers
                    .iter()
                    .filter(|&&reg| home.contains(reg))
                    .count()
            })
            .min();
        narrowest.is_some_and(|room| self.most_live(layout, last) > room)
    }

    /// Returns the most values live at once in the loop from `layout`'s
    /// block to the block numbered `last`, whichever bank holds them.
    fn most_live(&self, layout: &BlockPoints, last: usize) -> usize {
        self.pressure[layout.block.index()..=last]
            .iter()
            .copied()
            .max()
            .unwrap_or(0)
    }

    /// Returns the one bank that every value in `candidates` is best held in,
    /// if it is the narrowest bank of the values `layout`'s block starts
    /// with.
    ///
    /// In that case, counting everything live as taking room in that bank
    /// is close enough, and much cheaper than counting bank by bank.
    fn one_bank(&self, candidates: &[VReg], layout: &BlockPoints) -> Option<RegSet> {
        let bank = self.homes[candidates.first()?.index()];
        let narrowest = self
            .liveness
            .live(layout.entry)
            .iter()
            .all(|value| self.homes[value.index()].0.count_ones() >= bank.0.count_ones());
        let shared = candidates
            .iter()
            .all(|value| self.homes[value.index()] == bank);
        (narrowest && shared).then_some(bank)
    }

    /// Returns how many more values than `bank` has registers for a loop
    /// headed by `layout`'s block would hold there, holding `most` at once.
    ///
    /// A value that is already in memory counts as providing its own room.
    fn over_in_bank(&self, layout: &BlockPoints, bank: RegSet, most: usize) -> usize {
        let room = self
            .code
            .registers
            .iter()
            .filter(|&&reg| bank.contains(reg))
            .count();
        let spilled = self
            .liveness
            .live(layout.entry)
            .iter()
            .filter(|&value| matches!(self.placement.get(value), Some(Location::Spill(_))))
            .filter(|&value| self.takes_room_in(value, bank))
            .count();
        most.saturating_sub(room + spilled)
    }

    /// Returns whether `value` takes a register of `bank`.
    ///
    /// A value already in a register of `bank` does, wherever else it could
    /// go. So will a value that is not placed yet and could go there, such
    /// as a loop's parameters and the values the loop defines. A value in
    /// memory is reloaded into a register of `bank` only when it can go
    /// nowhere else.
    fn takes_room_in(&self, value: VReg, bank: RegSet) -> bool {
        let home = self.homes[value.index()].0;
        match self.placement.get(value) {
            Some(Location::Register(reg)) => bank.contains(reg),
            Some(Location::Spill(_)) => home & !bank.0 == 0,
            None => home & bank.0 != 0,
        }
    }

    /// At the head of a loop, moves each value out of a register the loop
    /// overwrites and into a free register the loop leaves alone.
    ///
    /// The loop overwrites a register that is a clobber, a scratch register
    /// or the fixed result register of an instruction in the loop. The move
    /// happens once, on entry, instead of moving the value out of the way
    /// and back on every iteration. A value that the loop reads in that
    /// same register stays.
    fn settle_for_loop(&mut self, layout: &BlockPoints, predecessors: &[Predecessor]) {
        let Some(last) = self.loop_end(predecessors) else {
            return;
        };
        let (disturbed, fixed_reads) = self.disturbed_in_loop(layout, last);
        for value in self.liveness.live(layout.entry).iter() {
            let Some(Location::Register(current)) = self.placement.get(value) else {
                continue;
            };
            if !disturbed.contains(current) || fixed_reads.contains(&(value, current)) {
                continue;
            }
            let reserved = RegSet(!self.homes[value.index()].0 | disturbed.0);
            if let Some(free) = self.free_register(reserved) {
                self.placement.set(value, Location::Register(free));
            }
        }
    }

    /// Returns the last block of the loop that a block heads, as determined
    /// by the block's `predecessors`.
    ///
    /// The last block is the furthest predecessor not yet allocated, which
    /// branches back to the head.
    fn loop_end(&self, predecessors: &[Predecessor]) -> Option<usize> {
        predecessors
            .iter()
            .filter(|predecessor| {
                self.state(self.liveness.blocks[predecessor.from.index()].terminator)
                    .is_none()
            })
            .map(|predecessor| predecessor.from.index())
            .max()
    }

    /// Returns the registers that the loop from `layout`'s block to the
    /// block numbered `last` overwrites.
    ///
    /// Also returns each value the loop reads in a fixed register, paired
    /// with that register.
    fn disturbed_in_loop(&self, layout: &BlockPoints, last: usize) -> (RegSet, Vec<(VReg, R)>) {
        let start = self
            .liveness
            .blocks
            .iter()
            .position(|other| other.block == layout.block)
            .expect("a block laid out");
        let mut disturbed = RegSet::EMPTY;
        let mut fixed_reads = Vec::new();
        let inner = self.liveness.blocks[start..]
            .iter()
            .take_while(|inner| inner.block.index() <= last);
        for points in inner.flat_map(|inner| &inner.instructions) {
            let inst = self.code.instructions[points.instruction];
            disturbed = disturbed.union(inst.clobbers).union(inst.scratch);
            let offset = usize::from(inst.result.is_some());
            if inst.result.is_some()
                && let Some(Constraint::Fixed(reg)) =
                    self.code.spec(&inst, 0).map(|spec| spec.constraint)
            {
                disturbed = disturbed.union(RegSet::of(&[reg]));
            }
            for (at, &operand) in self.code.operands[inst.operands.range()].iter().enumerate() {
                if let Some(Constraint::Fixed(reg)) = self
                    .code
                    .spec(&inst, offset + at)
                    .map(|spec| spec.constraint)
                {
                    fixed_reads.push((operand, reg));
                }
            }
        }
        (disturbed, fixed_reads)
    }

    /// Returns the values a loop's head holds in registers that nothing in
    /// the loop reads before exiting the loop.
    fn unread_in_loop(&self, layout: &BlockPoints) -> Vec<VReg> {
        let block = self.code.blocks[layout.block];
        let params = &self.code.block_params[block.params.range()];
        self.liveness
            .live(layout.entry)
            .iter()
            .filter(|value| !params.contains(value))
            .filter(|&value| matches!(self.placement.get(value), Some(Location::Register(_))))
            .filter(|&value| {
                self.distances
                    .next(self.liveness, layout.block, layout.entry, value)
                    >= distance::LOOP_EXIT_COST
            })
            .collect()
    }

    /// Returns each bank that a value live in the loop from `layout`'s block
    /// to the block numbered `last` is best held in.
    ///
    /// Each bank comes with the most values that take room in it at once in
    /// the loop. The banks are ordered narrowest first, so that values
    /// spilled to make room in one bank are removed from the count of the
    /// banks that hold them.
    fn loop_pressures(&mut self, layout: &BlockPoints, last: usize) -> Vec<BankPressure> {
        let start = self
            .liveness
            .blocks
            .iter()
            .position(|other| other.block == layout.block)
            .expect("a block laid out");
        let points: Vec<_> = self.liveness.blocks[start..]
            .iter()
            .take_while(|inner| inner.block.index() <= last)
            .flat_map(|inner| inner.entry.index()..=inner.terminator.index())
            .collect();
        let mut value_banks = std::mem::take(&mut self.value_banks);
        let (mut pressures, seen) = self.banks_used(&points, &mut value_banks);
        let mut counts = vec![0; pressures.len()];
        for at in points {
            counts.fill(0);
            for value in self.liveness.live_at(at).iter() {
                let bits = value_banks[value.index()];
                for (bank, count) in counts.iter_mut().enumerate() {
                    *count += usize::from(bits >> bank & 1 == 1);
                }
            }
            for (&count, pressure) in counts.iter().zip(&mut pressures) {
                pressure.most = pressure.most.max(count);
            }
        }
        for value in seen {
            value_banks[value.index()] = 0;
        }
        self.value_banks = value_banks;
        pressures
    }

    /// Returns the banks of the values live at `points`, narrowest first,
    /// each with a count of zero.
    ///
    /// Also returns every value found. For each one, records in `value_banks`
    /// which of those banks it takes room in, one bit per bank. Each value
    /// is recorded once, not at every point.
    fn banks_used(
        &self,
        points: &[usize],
        value_banks: &mut [u64],
    ) -> (Vec<BankPressure>, Vec<VReg>) {
        let mut seen = Vec::new();
        let mut pressures: Vec<BankPressure> = Vec::new();
        for &at in points {
            for value in self.liveness.live_at(at).iter() {
                if value_banks[value.index()] == 0 {
                    value_banks[value.index()] = 1;
                    seen.push(value);
                    let home = self.homes[value.index()];
                    if !pressures.iter().any(|pressure| pressure.bank == home) {
                        pressures.push(BankPressure {
                            bank: home,
                            most: 0,
                        });
                    }
                }
            }
        }
        pressures.sort_by_key(|pressure| pressure.bank.0.count_ones());
        pressures.truncate(64);
        for &value in &seen {
            value_banks[value.index()] = pressures
                .iter()
                .enumerate()
                .filter(|(_, pressure)| self.takes_room_in(value, pressure.bank))
                .fold(0, |bits, (at, _)| bits | 1 << at);
        }
        (pressures, seen)
    }

    /// Returns where the first predecessor that is already allocated leaves
    /// each value the block starts with; see [`Self::inherit`].
    fn predecessor_locations(
        &self,
        layout: &BlockPoints,
        predecessors: &[Predecessor],
    ) -> Vec<(VReg, Location<R>)> {
        // A block starts where a frequently run predecessor left its
        // values, if one did. A value that had to live across a rarely made
        // call is then brought back on the rare path, not on the other one.
        let allocated = predecessors
            .iter()
            .filter_map(|&Predecessor { from, args }| {
                let exit = self.liveness.blocks[from.index()].terminator;
                self.state(exit)
                    .map(|state| (from, Incoming { state, args }))
            });
        let Some((_, Incoming { state, args })) = allocated
            .clone()
            .find(|&(from, _)| !self.code.rare.get(from.index()).copied().unwrap_or(false))
            .or_else(|| allocated.clone().next())
        else {
            return Vec::new();
        };
        let location_of = |value: VReg| state.location(value);
        let predecessor_states: Vec<_> = allocated
            .clone()
            .map(|(_, incoming)| incoming.state)
            .collect();
        let incoming: Vec<_> = allocated.map(|(_, incoming)| incoming).collect();
        let block = self.code.blocks[layout.block];
        let params = &self.code.block_params[block.params.range()];
        let mut locations: Vec<_> = self
            .liveness
            .live(layout.entry)
            .iter()
            .filter(|value| !params.contains(value))
            .filter_map(|value| {
                Some((
                    value,
                    self.entry_location(layout, &predecessor_states, value, location_of(value)?),
                ))
            })
            .collect();
        let args = &self.code.operands[args.range()];
        locations.extend(self.parameter_locations(layout.block, args, location_of, &incoming));
        locations
    }

    /// Returns where each parameter of `block` starts, given the arguments
    /// `args` passed by the incoming edge that leaves its values where
    /// `location_of` specifies.
    ///
    /// A parameter starts where its argument was only if that is in the bank
    /// the parameter is best in. Otherwise a loop's parameter would stay
    /// wherever the loop's entry left it, and every iteration would move it
    /// to where the loop body works on it and back. If an incoming edge
    /// already passes it in the register it is expected in, as a return
    /// expects its result, it starts there. If it started where the first
    /// incoming edge left it instead, every edge out of nested arms would
    /// move it back and forth on its way to the return.
    fn parameter_locations(
        &self,
        block: BlockId,
        args: &[VReg],
        location_of: impl Fn(VReg) -> Option<Location<R>>,
        incoming: &[Incoming<'_, R>],
    ) -> Vec<(VReg, Location<R>)> {
        let id = block;
        let block = self.code.blocks[block];
        let params = &self.code.block_params[block.params.range()];
        let specs = &self.code.block_param_specs[block.params.range()];
        let mut locations = Vec::new();
        for (position, ((&param, &arg), spec)) in params.iter().zip(args).zip(specs).enumerate() {
            let inherited = match location_of(arg) {
                Some(Location::Register(reg)) => Some(reg),
                _ => None,
            };
            let start = self
                .expected_register_on_edge(id, param, position, incoming)
                .or(inherited);
            if let (Some(reg), Constraint::Any) = (start, spec.constraint)
                && spec.allowed.contains(reg)
                && self.homes[param.index()].contains(reg)
            {
                locations.push((param, Location::Register(reg)));
            }
        }
        locations
    }

    /// Returns the register that `param`, the parameter at `position`, is
    /// expected in, if an incoming edge that is already allocated passes its
    /// argument in that register.
    ///
    /// A parameter in a loop goes where the incoming edge left it instead,
    /// because that edge is taken on every iteration and the return only
    /// once.
    fn expected_register_on_edge(
        &self,
        block: BlockId,
        param: VReg,
        position: usize,
        incoming: &[Incoming<'_, R>],
    ) -> Option<R> {
        let preferred = self.preferred[param.index()]?;
        if self.distances.is_in_loop(block) || self.destination_registers(param).loop_head.is_some()
        {
            return None;
        }
        incoming
            .iter()
            .any(|incoming| {
                self.code.operands[incoming.args.range()]
                    .get(position)
                    .is_some_and(|&arg| {
                        incoming.state.location(arg) == Some(Location::Register(preferred))
                    })
            })
            .then_some(preferred)
    }

    /// Returns where `value` starts the block, given that the incoming edge
    /// the block starts from left it at `inherited`.
    ///
    /// The value starts in memory if another incoming edge left it there and
    /// the block does not read it soon. If it were brought back into a
    /// register on that other edge only to wait, it would be brought back for
    /// nothing. It is brought back when the block reads it instead.
    fn entry_location(
        &self,
        layout: &BlockPoints,
        predecessor_states: &[PointState<'_, R>],
        value: VReg,
        inherited: Location<R>,
    ) -> Location<R> {
        let soon = self
            .distances
            .next(self.liveness, layout.block, layout.entry, value)
            < ENTRY_RELOAD_DISTANCE;
        if soon || matches!(inherited, Location::Spill(_)) {
            return inherited;
        }
        predecessor_states
            .iter()
            .find_map(|state| match state.location(value) {
                Some(slot @ Location::Spill(_)) => Some(slot),
                _ => None,
            })
            .unwrap_or(inherited)
    }

    fn allocate_entry(&mut self, layout: &BlockPoints) -> Result<(), String> {
        let block = self.code.blocks[layout.block];
        self.now = Position {
            block: layout.block,
            point: layout.entry,
        };
        self.expire_to(layout.entry);
        let params = &self.code.block_params[block.params.range()];
        let specs = &self.code.block_param_specs[block.params.range()];
        let mut protected = Vec::new();
        for (&value, &spec) in params.iter().zip(specs) {
            if let Constraint::Fixed(reg) = spec.constraint {
                self.put_in_register(value, reg, &protected)?;
                protected.push(value);
            }
        }
        for (&value, spec) in params.iter().zip(specs) {
            if self.placement.get(value).is_none() {
                self.put_anywhere(value, &protected, RegSet(!spec.allowed.0))?;
                protected.push(value);
            }
        }
        self.fill_live(layout.entry, &protected, RegSet::EMPTY)?;
        self.record(layout.block, layout.entry);
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "early uses, clobbers, and late definitions are allocated as one instruction"
    )]
    fn allocate_instruction(&mut self, block: BlockId, points: &InstPoints) -> Result<(), String> {
        let inst = self.code.instructions[points.instruction];
        // A value that waits in a register the instruction clobbers would
        // only wait there to be moved again.
        let requirements = inst;
        self.busy = RegSet(requirements.scratch.0 | requirements.clobbers.0);
        self.now = Position {
            block,
            point: points.early,
        };
        self.expire_to(points.early);
        self.fill_live(points.early, &[], inst.scratch)?;
        let operands = &self.code.operands[inst.operands.range()];
        let before: Vec<_> = operands
            .iter()
            .map(|&value| self.placement.get(value))
            .collect();
        let def_offset = usize::from(inst.result.is_some());
        let mut protected = Vec::new();
        let mut tied = None;
        let mut assigned = vec![None; operands.len()];

        for (at, &value) in operands.iter().enumerate() {
            let spec = self
                .code
                .spec(&inst, def_offset + at)
                .expect("verified operand");
            if let Constraint::Fixed(reg) = spec.constraint {
                if assigned.iter().zip(operands).any(|(&location, &other)| {
                    location == Some(Location::Register(reg)) && other != value
                }) {
                    return Err("fixed register holds two simultaneous operands".to_owned());
                }
                self.put_in_register(value, reg, &protected)?;
                assigned[at] = Some(Location::Register(reg));
                self.busy.0 |= RegSet::of(&[reg]).0;
                protected.push(value);
            }
        }
        for (at, &value) in operands.iter().enumerate() {
            let spec = self
                .code
                .spec(&inst, def_offset + at)
                .expect("verified operand");
            if matches!(spec.constraint, Constraint::Fixed(_)) {
                continue;
            }
            let mut allowed = spec.allowed;
            let mut fixed = None;
            match spec.constraint {
                Constraint::Tied(0) => {
                    let def = self.code.spec(&inst, 0).expect("verified tied result");
                    allowed.0 &= def.allowed.0;
                    if let Constraint::Fixed(reg) = def.constraint {
                        fixed = Some(reg);
                    }
                }
                Constraint::Any => {}
                Constraint::Tied(other) => {
                    return Err(format!("allocator does not support tie to operand {other}"));
                }
                Constraint::Fixed(_) => unreachable!(),
            }
            let reserved = assigned
                .iter()
                .flatten()
                .fold(inst.scratch.0, |set, location| {
                    if let Location::Register(reg) = location {
                        set | RegSet::of(&[*reg]).0
                    } else {
                        set
                    }
                });
            self.busy.0 |= reserved;
            // Repeated operands may need several physical copies, even in
            // different banks. Never reuse an earlier copy for another value.
            let reused = assigned
                .iter()
                .zip(operands)
                .find_map(|(&location, &other)| {
                    if other == value
                        && let Some(Location::Register(reg)) = location
                        && allowed.contains(reg)
                        && fixed.is_none_or(|fixed| fixed == reg)
                    {
                        Some(reg)
                    } else {
                        None
                    }
                });
            let reg = if let Some(reg) = reused {
                reg
            } else if let Some(reg) = fixed {
                if reserved & RegSet::of(&[reg]).0 != 0 {
                    return Err("tied result conflicts with an assigned operand".to_owned());
                }
                self.put_in_register(value, reg, &protected)?;
                reg
            } else if spec.constraint == Constraint::Tied(0)
                && let Some(reg) = self.copy_for_result(
                    value,
                    inst.result,
                    points.late,
                    RegSet(reserved | !allowed.0),
                )
            {
                reg
            } else {
                self.put_in_some_register(value, &protected, RegSet(reserved | !allowed.0))?
            };
            if spec.constraint == Constraint::Tied(0) {
                if tied.is_some_and(|before| before != reg) {
                    return Err("tied operands require different registers".to_owned());
                }
                tied = Some(reg);
            }
            assigned[at] = Some(Location::Register(reg));
            self.busy.0 |= RegSet::of(&[reg]).0;
            protected.push(value);
        }
        let assigned = assigned
            .into_iter()
            .map(|location| location.ok_or_else(|| "use has no allocated location".to_owned()))
            .collect::<Result<Vec<_>, _>>()?;
        let read = assigned
            .iter()
            .fold(0, |registers, location| match *location {
                Location::Register(reg) => registers | RegSet::of(&[reg]).0,
                Location::Spill(_) => registers,
            });
        self.plan_operand_moves(points.instruction, operands, &before, &assigned)?;
        self.operand_locations[points.instruction.index()] = Some(assigned);
        self.evict_reserved(inst.scratch, &protected)?;
        self.record(block, points.early);

        self.now = Position {
            block,
            point: points.late,
        };
        self.expire_to(points.late);
        let requirements = inst;
        let result = inst.result;
        // These are the registers the instruction reads, the registers it
        // writes, and the register its result goes to. A value that lives
        // past the instruction can wait anywhere else.
        let result_register = match self.code.spec(&inst, 0).map(|spec| spec.constraint) {
            Some(Constraint::Fixed(reg)) if result.is_some() => Some(reg),
            _ => tied,
        };
        let written = RegSet(
            read | requirements.clobbers.0
                | requirements.scratch.0
                | result_register.map_or(0, |reg| RegSet::of(&[reg]).0),
        );
        self.busy = written;
        for &reg in &self.code.registers {
            if requirements.clobbers.contains(reg) || requirements.scratch.contains(reg) {
                self.evacuate(reg, result)?;
            }
        }
        if let Some(value) = result {
            let spec = self
                .code
                .spec(&inst, 0)
                .ok_or_else(|| "selected result has no allocation constraint".to_owned())?;
            if let Some(reg) = tied {
                self.put_in_register(value, reg, &[])?;
            } else {
                match spec.constraint {
                    Constraint::Fixed(reg) => self.put_in_register(value, reg, &[])?,
                    Constraint::Any => {
                        // A preferred register is worth taking if it is
                        // free, but not worth evicting another value for.
                        if let Some(reg) = self.preferred_register(value)
                            && !requirements.scratch.contains(reg)
                            && spec.allowed.contains(reg)
                            && self.register_occupant(reg).is_none()
                        {
                            self.put_in_register(value, reg, &[])?;
                        } else {
                            self.put_in_some_register(
                                value,
                                &[],
                                RegSet(requirements.scratch.0 | !spec.allowed.0),
                            )?;
                        }
                    }
                    Constraint::Tied(other) => {
                        return Err(format!("allocator does not support result tie {other}"));
                    }
                }
            }
        }
        self.fill_live(
            points.late,
            &result.into_iter().collect::<Vec<_>>(),
            requirements.scratch,
        )?;
        self.record(block, points.late);
        self.busy = RegSet::EMPTY;
        Ok(())
    }

    fn allocate_terminator(&mut self, layout: &BlockPoints) -> Result<(), String> {
        let block = self.code.blocks[layout.block];
        self.now = Position {
            block: layout.block,
            point: layout.terminator,
        };
        self.expire_to(layout.terminator);
        self.fill_live(layout.terminator, &[], RegSet::EMPTY)?;
        let mut protected = Vec::new();
        match block.terminator {
            Terminator::Branch {
                condition, allowed, ..
            } => {
                self.put_in_some_register(condition, &protected, RegSet(!allowed.0))?;
                protected.push(condition);
            }
            Terminator::Return { values, registers } => {
                for (&value, &reg) in self.code.operands[values.range()].iter().zip(registers) {
                    self.put_in_register(value, reg, &protected)?;
                    protected.push(value);
                }
            }
            Terminator::Jump { .. } | Terminator::Halt => {}
        }
        self.record(layout.block, layout.terminator);
        Ok(())
    }

    fn fill_live(
        &mut self,
        point: Point,
        protected: &[VReg],
        reserved: RegSet,
    ) -> Result<(), String> {
        let live = &self.liveness.live(point);
        if live.iter().all(|value| self.placement.get(value).is_some()) {
            return Ok(());
        }
        let mut unplaced: Vec<_> = live
            .iter()
            .filter(|&value| self.placement.get(value).is_none())
            .collect();
        unplaced.sort_by_cached_key(|&value| self.ahead(value));
        for value in unplaced {
            self.put_anywhere(value, protected, reserved)?;
        }
        Ok(())
    }

    fn expire_to(&mut self, point: Point) {
        let live = &self.liveness.live(point);
        self.placement.keep(|value| live.contains(value));
    }

    fn put_anywhere(
        &mut self,
        value: VReg,
        protected: &[VReg],
        reserved: RegSet,
    ) -> Result<(), String> {
        let reserved = RegSet(reserved.0 | !self.homes[value.index()].0);
        if let Some(reg) = self.free_register_for(value, reserved) {
            return self.put_in_register(value, reg, protected);
        }
        // It is worth taking a register from a value that is read further
        // ahead.
        if let Some(reg) = self.furthest(protected, reserved)
            && self
                .register_occupant(reg)
                .is_some_and(|occupant| self.ahead(occupant) > self.ahead(value))
        {
            return self.put_in_register(value, reg, protected);
        }
        let spilled = self.spill(value)?;
        self.placement.set(value, spilled);
        Ok(())
    }

    /// Returns the registers in which already allocated blocks await `value`.
    ///
    /// A block awaits `value` in a register when it keeps, in that register,
    /// the parameter that `value` is passed to it as. A value that goes
    /// around a loop does so without moving if it is created in the register
    /// where the loop's start keeps what it becomes. What `value` becomes
    /// counts too, up to a few steps: the result an instruction overwrites it
    /// with, and the parameter it is passed as to a block that is not yet
    /// allocated. Returns the register where a loop's head awaits it, and the
    /// register where the first block found awaiting it does.
    fn destination_registers(&self, value: VReg) -> Destinations<R> {
        let mut first = None;
        if self.passed_to[value.index()].is_empty() && self.overwritten[value.index()].is_none() {
            return Destinations {
                loop_head: None,
                first,
            };
        }
        let mut next = vec![value];
        for _ in 0..DESTINATION_SEARCH_STEPS {
            let mut later = Vec::new();
            for value in next {
                for &PassedAs { target, param } in &self.passed_to[value.index()] {
                    let entry = self.liveness.blocks[target.index()].entry;
                    match self.state(entry).map(|state| state.location(param)) {
                        Some(Some(Location::Register(reg))) => {
                            if self.loop_heads[target.index()] {
                                return Destinations {
                                    loop_head: Some(reg),
                                    first: first.or(Some(reg)),
                                };
                            }
                            first = first.or(Some(reg));
                        }
                        Some(_) => {}
                        None => later.push(param),
                    }
                }
                later.extend(self.overwritten[value.index()]);
            }
            if later.is_empty() {
                break;
            }
            next = later;
        }
        Destinations {
            loop_head: None,
            first,
        }
    }

    /// Returns the register that `value` is best created in.
    ///
    /// The first choice is the register where a loop's start keeps what
    /// `value` becomes on the way around the loop, because that path is taken
    /// on every iteration. Otherwise it is the register that every fixed use
    /// of `value` agrees on. Otherwise it is the register where another,
    /// already allocated block awaits what `value` becomes.
    fn preferred_register(&self, value: VReg) -> Option<R> {
        let destinations = self.destination_registers(value);
        destinations
            .loop_head
            .or_else(|| self.preferred[value.index()])
            .or(destinations.first)
    }

    /// Returns a free register to copy `value` into, for an instruction that
    /// overwrites `value` with `result` while `value` stays live in a
    /// register past the instruction.
    ///
    /// The instruction overwrites the copy, and `value` stays where it is. If
    /// `value` were moved out of the way for the result instead, a value that
    /// goes around a loop would be moved out and back on every iteration. If
    /// the result is expected in the same register that `value` is in, the
    /// result takes that register. That happens when the result is requested
    /// there, or when it is passed to a loop's head that keeps it there, as a
    /// loop counter is. In those cases the result is what belongs in it.
    fn copy_for_result(
        &self,
        value: VReg,
        result: Option<VReg>,
        late: Point,
        reserved: RegSet,
    ) -> Option<R> {
        let result = result?;
        let Some(Location::Register(current)) = self.placement.get(value) else {
            return None;
        };
        let preferred = self.preferred[result.index()];
        let Destinations {
            loop_head,
            first: first_destination,
        } = self.destination_registers(result);
        if preferred == Some(current)
            || first_destination == Some(current)
            || !self.liveness.live(late).contains(value)
        {
            return None;
        }
        let reserved = RegSet(reserved.0 | self.busy.0);
        loop_head
            .or(preferred)
            .or(first_destination)
            .filter(|&reg| !reserved.contains(reg) && self.register_occupant(reg).is_none())
            .or_else(|| self.free_register_for(result, reserved))
    }

    /// Returns how far `value` is from its next read, measured from the
    /// point being allocated.
    fn ahead(&self, value: VReg) -> u32 {
        let Position { block, point } = self.now;
        self.distances.next(self.liveness, block, point, value)
    }

    /// Returns the register whose value is read furthest ahead, among the
    /// registers outside `reserved` that contain none of `protected`.
    fn furthest(&self, protected: &[VReg], reserved: RegSet) -> Option<R> {
        self.code
            .registers
            .iter()
            .copied()
            .filter(|&candidate| {
                !reserved.contains(candidate)
                    && self
                        .register_occupant(candidate)
                        .is_none_or(|occupant| !protected.contains(&occupant))
            })
            .max_by_key(|&candidate| {
                self.register_occupant(candidate)
                    .map_or(u32::MAX, |occupant| self.ahead(occupant))
            })
    }

    fn put_in_some_register(
        &mut self,
        value: VReg,
        protected: &[VReg],
        reserved: RegSet,
    ) -> Result<R, String> {
        if let Some(Location::Register(reg)) = self.placement.get(value)
            && !reserved.contains(reg)
        {
            return Ok(reg);
        }
        let reg = self
            .free_register_for(value, reserved)
            .or_else(|| self.furthest(protected, reserved));
        let reg = reg.ok_or_else(|| "instruction needs more registers than exist".to_owned())?;
        self.put_in_register(value, reg, protected)?;
        Ok(reg)
    }

    fn put_in_register(&mut self, value: VReg, reg: R, protected: &[VReg]) -> Result<(), String> {
        if let Some(occupant) = self.register_occupant(reg)
            && occupant != value
        {
            if protected.contains(&occupant) {
                return Err(format!(
                    "fixed register {reg:?} holds two simultaneous operands"
                ));
            }
            // The register `value` is going into is taken, so the displaced
            // value cannot be put there.
            let busy = self.busy;
            self.busy = RegSet(busy.0 | RegSet::of(&[reg]).0);
            self.displace(occupant)?;
            self.busy = busy;
        }
        self.placement.set(value, Location::Register(reg));
        Ok(())
    }

    fn spill(&mut self, value: VReg) -> Result<Location<R>, String> {
        let slot = if let Some(slot) = self.value_spills[value.index()] {
            slot
        } else {
            let next = &mut self.next_spill[self.owner.index()];
            let slot = SpillSlot(*next);
            *next = next
                .checked_add(1)
                .ok_or_else(|| "allocation has over 4G spill slots".to_owned())?;
            self.value_spills[value.index()] = Some(slot);
            slot
        };
        Ok(Location::Spill(slot))
    }

    /// Moves the value in `reg` out of the way of the instruction being
    /// allocated.
    fn evacuate(&mut self, reg: R, except: Option<VReg>) -> Result<(), String> {
        if let Some(value) = self.register_occupant(reg)
            && Some(value) != except
        {
            self.displace(value)?;
        }
        Ok(())
    }

    /// Moves `value` out of its register.
    ///
    /// It goes to a free register that the instruction being allocated does
    /// not use, if one is free, and otherwise to memory. Either way, it moves
    /// before the instruction writes the register it left. It also does not
    /// go to a register that something it is live across overwrites. It
    /// would only sit there until it was moved out again, as every call does
    /// to a value parked in a vector register. Each move there and back
    /// costs as much as one move to memory would.
    fn displace(&mut self, value: VReg) -> Result<(), String> {
        let home = RegSet(self.busy.0 | !self.homes[value.index()].0);
        let undisturbed = RegSet(home.0 | self.hazards[value.index()].0);
        let moved = match self.free_register(undisturbed) {
            Some(free) => Location::Register(free),
            None => self.spill(value)?,
        };
        self.placement.set(value, moved);
        Ok(())
    }

    fn evict_reserved(&mut self, reserved: RegSet, protected: &[VReg]) -> Result<(), String> {
        for &reg in &self.code.registers {
            if reserved.contains(reg)
                && let Some(value) = self.register_occupant(reg)
            {
                if protected.contains(&value) {
                    return Err(format!(
                        "scratch register {reg:?} conflicts with an operand"
                    ));
                }
                let spilled = self.spill(value)?;
                self.placement.set(value, spilled);
            }
        }
        Ok(())
    }

    fn register_occupant(&self, reg: R) -> Option<VReg> {
        self.placement.occupant(reg)
    }

    fn free_register(&self, reserved: RegSet) -> Option<R> {
        self.code
            .registers
            .iter()
            .copied()
            .find(|&reg| !reserved.contains(reg) && self.register_occupant(reg).is_none())
    }

    /// Returns a free register for `value`.
    ///
    /// It returns a register that nothing `value` is live across disturbs,
    /// if there is one, and otherwise any free register.
    fn free_register_for(&self, value: VReg, reserved: RegSet) -> Option<R> {
        let home = RegSet(reserved.0 | !self.homes[value.index()].0);
        let undisturbed = RegSet(home.0 | self.hazards[value.index()].0);
        self.free_register(undisturbed)
            .or_else(|| self.free_register(home))
            .or_else(|| self.free_register(reserved))
    }

    fn record(&mut self, block: BlockId, point: Point) {
        let LiveSpan { start, end } = self.liveness.at[point.index()];
        let locations = &mut self.states.locations[span(start, end)];
        let (mut occupied, mut spilled) = (RegSet::EMPTY, false);
        for (value, location) in self.liveness.live(point).iter().zip(locations) {
            *location = self
                .placement
                .get(value)
                .expect("every live value has a location");
            match *location {
                Location::Register(reg) => occupied = occupied.union(RegSet::of(&[reg])),
                Location::Spill(_) => spilled = true,
            }
        }
        self.occupancy[point.index()] = Occupancy { occupied, spilled };
        self.states.blocks[point.index()] = Some(block);
        self.note_transitions(point);
    }

    /// Records the moves that values make between the point before `point`
    /// and `point`.
    ///
    /// It covers each value that is live at both points, when the point
    /// before is in the same block. Each move goes from where the value is at
    /// the earlier point to where it is at `point`.
    fn note_transitions(&mut self, point: Point) {
        let Some(before) = point.index().checked_sub(1) else {
            return;
        };
        let (states, transitions) = (&self.states, &mut self.transitions);
        let now = states
            .at(self.liveness, point.index())
            .expect("a point just recorded");
        let Some(earlier) = states
            .at(self.liveness, before)
            .filter(|earlier| earlier.block == now.block)
        else {
            return;
        };
        let (mut was, mut is) = (0, 0);
        while was < earlier.live.0.len() && is < now.live.0.len() {
            let (old, new) = (earlier.live.0[was], now.live.0[is]);
            match old.cmp(&new) {
                std::cmp::Ordering::Less => was += 1,
                std::cmp::Ordering::Greater => is += 1,
                std::cmp::Ordering::Equal => {
                    let (from, to) = (earlier.locations[was], now.locations[is]);
                    if from != to {
                        transitions.push(Transition {
                            value: new,
                            at: point,
                            from,
                            to,
                        });
                    }
                    was += 1;
                    is += 1;
                }
            }
        }
    }

    /// Returns the location of each operand, result, parameter and
    /// condition, read from the recorded points.
    fn placed(&self) -> Result<Placed<R>, String> {
        let unset = Location::Spill(SpillSlot(0));
        let mut placed = Placed {
            operands: vec![unset; self.code.operands.len()],
            sources: vec![unset; self.code.operands.len()],
            results: vec![None; self.code.instructions.len()],
            params: vec![unset; self.code.block_params.len()],
            conditions: vec![None; self.code.blocks.len()],
        };
        for layout in &self.liveness.blocks {
            let block = self.code.blocks[layout.block];
            for (at, &param) in block
                .params
                .range()
                .zip(&self.code.block_params[block.params.range()])
            {
                placed.params[at] = self.location(layout.entry, param)?;
            }
            for points in &layout.instructions {
                self.place_instruction(points, &mut placed)?;
            }
            self.place_terminator(layout, &mut placed)?;
        }
        Ok(placed)
    }

    /// Records where an instruction reads its operands, where they were just
    /// before it, and where its result is created.
    fn place_instruction(&self, points: &InstPoints, placed: &mut Placed<R>) -> Result<(), String> {
        let inst = self.code.instructions[points.instruction];
        let before = Point(points.early.0 - 1);
        let assigned = self.operand_locations[points.instruction.index()]
            .as_ref()
            .ok_or_else(|| "instruction operands were not allocated".to_owned())?;
        for ((at, &value), &location) in inst
            .operands
            .range()
            .zip(&self.code.operands[inst.operands.range()])
            .zip(assigned)
        {
            placed.operands[at] = location;
            placed.sources[at] = self.location(before, value)?;
        }
        placed.results[points.instruction.index()] = inst
            .result
            .map(|result| self.location(points.late, result))
            .transpose()?;
        Ok(())
    }

    /// Records where a block's terminator reads the values it forwards, and
    /// where it reads its condition.
    fn place_terminator(&self, layout: &BlockPoints, placed: &mut Placed<R>) -> Result<(), String> {
        let read = |range: Range, placed: &mut Placed<R>| -> Result<(), String> {
            for (at, &value) in range.range().zip(&self.code.operands[range.range()]) {
                let location = self.location(layout.terminator, value)?;
                placed.operands[at] = location;
                placed.sources[at] = location;
            }
            Ok(())
        };
        match self.code.blocks[layout.block].terminator {
            Terminator::Jump { args, .. } => read(args, placed),
            Terminator::Branch {
                condition,
                then_args,
                else_args,
                ..
            } => {
                placed.conditions[layout.block.index()] =
                    Some(self.location(layout.terminator, condition)?);
                read(then_args, placed)?;
                read(else_args, placed)
            }
            Terminator::Return { values, .. } => read(values, placed),
            Terminator::Halt => Ok(()),
        }
    }

    /// Returns the locations of the values live at `point`, once `point` is
    /// allocated.
    fn state(&self, point: Point) -> Option<PointState<'_, R>> {
        self.states.at(self.liveness, point.index())
    }

    fn plan_operand_moves(
        &mut self,
        instruction: InstId,
        operands: &[VReg],
        before: &[Option<Location<R>>],
        assigned: &[Location<R>],
    ) -> Result<(), String> {
        let mut copies = Vec::new();
        let mut distinct = parallel_copy::Distinct::default();
        for ((&value, &source), &destination) in operands.iter().zip(before).zip(assigned) {
            let source = source
                .ok_or_else(|| format!("operand v{} has no incoming location", value.index()))?;
            let copy = ParallelCopy::between(place(source), place(destination));
            if distinct.new_copy(&copies, copy) {
                copies.push(copy);
            }
        }
        let plan = parallel_copy::plan(&copies, Some(self.code.temporary(&copies)))?;
        self.operand_moves[instruction.index()] = Some(plan.moves().to_vec());
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "parameter and live-through transfers form one edge copy set"
    )]
    fn plan_edges(&mut self, spills: &spills::Spills) -> Result<(), String> {
        for layout in &self.liveness.blocks {
            let terminator = self.code.blocks[layout.block].terminator;
            for (target, args) in edges(terminator) {
                let target_layout = &self.liveness.blocks[target.index()];
                let params = self.code.blocks[target].params;
                let parameters = &self.code.block_params[params.range()];
                let mut copies: Vec<_> = self.code.operands[args.range()]
                    .iter()
                    .zip(parameters)
                    .map(|(&source, &destination)| {
                        Ok(ParallelCopy::between(
                            place(self.location(layout.terminator, source)?),
                            place(self.location(target_layout.entry, destination)?),
                        ))
                    })
                    .collect::<Result<_, String>>()?;
                let mut distinct = parallel_copy::Distinct::default();
                // A dominating value used directly in the successor is not
                // a block parameter, but independently allocated blocks may
                // still choose different locations for it.
                for value in self.liveness.live(target_layout.entry).iter() {
                    if parameters.contains(&value) {
                        continue;
                    }
                    if !self.liveness.live(layout.terminator).contains(value) {
                        return Err(format!(
                            "edge does not carry live-through v{}",
                            value.index()
                        ));
                    }
                    let (from, to) = (
                        self.location(layout.terminator, value)?,
                        self.location(target_layout.entry, value)?,
                    );
                    // No move is needed into a slot that already contains the
                    // value.
                    if matches!(from, Location::Register(_))
                        && matches!(to, Location::Spill(slot) if self.value_spills[value.index()] == Some(slot))
                        && spills.is_already_stored(layout.block, value)
                    {
                        continue;
                    }
                    let copy = ParallelCopy::between(place(from), place(to));
                    if distinct.new_copy(&copies, copy) {
                        copies.push(copy);
                    }
                }
                let plan = parallel_copy::plan(&copies, Some(self.code.temporary(&copies)))?;
                self.edge_moves.push(EdgeMoves {
                    from: layout.block,
                    target,
                    moves: plan.moves().to_vec(),
                });
                self.edges = self
                    .edges
                    .checked_add(1)
                    .ok_or_else(|| "edge count overflow".to_owned())?;
                self.edge_cost.instructions = self
                    .edge_cost
                    .instructions
                    .checked_add(plan.cost().instructions)
                    .ok_or_else(|| "edge-copy instruction cost overflow".to_owned())?;
                self.edge_cost.memory_accesses = self
                    .edge_cost
                    .memory_accesses
                    .checked_add(plan.cost().memory_accesses)
                    .ok_or_else(|| "edge-copy memory cost overflow".to_owned())?;
            }
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "all selected operand and resource constraints are checked at their points"
    )]
    fn verify_states(&self) -> Result<(), String> {
        for at in 0..self.liveness.points() {
            let state = self
                .states
                .at(self.liveness, at)
                .ok_or_else(|| format!("allocation has no state at p{at}"))?;
            let mut assigned = RegSet::EMPTY;
            for &location in state.locations {
                if let Location::Register(reg) = location {
                    if assigned.contains(reg) {
                        return Err(format!("allocation assigns {reg:?} twice at p{at}"));
                    }
                    assigned = assigned.union(RegSet::of(&[reg]));
                }
            }
        }
        for layout in &self.liveness.blocks {
            let block = self.code.blocks[layout.block];
            for (&param, &spec) in self.code.block_params[block.params.range()]
                .iter()
                .zip(&self.code.block_param_specs[block.params.range()])
            {
                if let Location::Register(reg) = self.location(layout.entry, param)?
                    && !spec.allowed.contains(reg)
                {
                    return Err("block parameter is in a disallowed register".to_owned());
                }
                match spec.constraint {
                    Constraint::Fixed(reg) => verify_constraint(
                        self.location(layout.entry, param)?,
                        Constraint::Fixed(reg),
                        None,
                    )?,
                    Constraint::Any => {}
                    Constraint::Tied(_) => {
                        return Err("block parameter has a tied constraint".to_owned());
                    }
                }
            }
            for points in &layout.instructions {
                let inst = self.code.instructions[points.instruction];
                let operands = &self.code.operands[inst.operands.range()];
                let def_offset = usize::from(inst.result.is_some());
                let allocated = self.operand_locations[points.instruction.index()]
                    .as_ref()
                    .ok_or_else(|| "instruction operands were not allocated".to_owned())?;
                if allocated.len() != operands.len() {
                    return Err("instruction operand allocation has the wrong arity".to_owned());
                }
                let mut tied = None;
                for (at, &location) in allocated.iter().enumerate() {
                    let spec = self
                        .code
                        .spec(&inst, def_offset + at)
                        .expect("verified operand");
                    let constraint = spec.constraint;
                    verify_allowed(location, spec.allowed)?;
                    verify_constraint(location, constraint, tied)?;
                    if constraint == Constraint::Tied(0) {
                        tied = Some(location);
                    }
                }
                let requirements = inst;
                let occupied =
                    occupied_registers(self.state(points.early).expect("point state").locations);
                let operand_registers =
                    allocated
                        .iter()
                        .fold(RegSet::EMPTY, |registers, &location| match location {
                            Location::Register(reg) => registers.union(RegSet::of(&[reg])),
                            Location::Spill(_) => registers,
                        });
                if requirements.scratch.0 & (operand_registers.0 | occupied.0) != 0 {
                    for &reg in &self.code.registers {
                        if requirements.scratch.contains(reg) && operand_registers.contains(reg) {
                            return Err(format!(
                                "scratch register {reg:?} is an instruction operand"
                            ));
                        }
                        if requirements.scratch.contains(reg) && occupied.contains(reg) {
                            return Err(format!(
                                "scratch register {reg:?} is occupied at p{}",
                                points.early.index()
                            ));
                        }
                    }
                }
                if let Some(result) = inst.result {
                    let location = self.location(points.late, result)?;
                    let spec = self.code.spec(&inst, 0).expect("verified result");
                    verify_allowed(location, spec.allowed)?;
                    verify_constraint(location, spec.constraint, None)?;
                    if let Some(tied) = tied {
                        if location != tied {
                            return Err("tied input and result have different locations".to_owned());
                        }
                    } else {
                        let constraint = self
                            .code
                            .spec(&inst, 0)
                            .expect("selected result")
                            .constraint;
                        verify_constraint(location, constraint, None)?;
                    }
                }
                for (value, location) in self.state(points.late).expect("point state").values() {
                    if Some(value) != inst.result
                        && matches!(location, Location::Register(reg) if requirements.clobbers.contains(reg))
                    {
                        return Err(format!(
                            "value v{} survives a clobber in a register",
                            value.index()
                        ));
                    }
                }
            }
            match block.terminator {
                Terminator::Branch {
                    condition, allowed, ..
                } => {
                    verify_allowed(self.location(layout.terminator, condition)?, allowed)?;
                }
                Terminator::Return { values, registers } => {
                    let values = &self.code.operands[values.range()];
                    if values.len() > registers.len() {
                        return Err("a return has more values than registers".to_owned());
                    }
                    for (&value, &reg) in values.iter().zip(registers) {
                        verify_constraint(
                            self.location(layout.terminator, value)?,
                            Constraint::Fixed(reg),
                            None,
                        )?;
                    }
                }
                Terminator::Jump { .. } | Terminator::Halt => {}
            }
        }
        Ok(())
    }

    fn location(&self, point: Point, value: VReg) -> Result<Location<R>, String> {
        self.state(point)
            .and_then(|state| state.location(value))
            .ok_or_else(|| format!("v{} has no location at p{}", value.index(), point.index()))
    }
}

/// Returns the registers that contain any of `values`.
fn occupied_registers<R: Register>(locations: &[Location<R>]) -> RegSet {
    locations
        .iter()
        .fold(RegSet::EMPTY, |registers, &location| match location {
            Location::Register(reg) => registers.union(RegSet::of(&[reg])),
            Location::Spill(_) => registers,
        })
}

/// Checks the masks before allocation, including intersections that ties
/// impose.
#[expect(
    clippy::too_many_lines,
    reason = "validate register sets, fixed locations and ties together"
)]
fn verify_register_sets<R: Register>(code: &Code<R>) -> Result<(), String> {
    let mut file = RegSet::EMPTY;
    for &reg in &code.registers {
        if reg.number() >= 64 || file.contains(reg) {
            return Err("register file has duplicate or out-of-range numbers".to_owned());
        }
        file.0 |= RegSet::of(&[reg]).0;
    }
    if let Some(reg) = code.copy_scratch
        && (reg.number() >= 64 || file.contains(reg))
    {
        return Err("copy scratch must be outside the allocatable register file".to_owned());
    }
    let check = |spec: OperandSpec<R>| -> Result<(), String> {
        if spec.allowed.0 & file.0 == 0 {
            return Err("operand has no allowed allocatable register".to_owned());
        }
        if let Constraint::Fixed(reg) = spec.constraint
            && (reg.number() >= 64 || !file.contains(reg) || !spec.allowed.contains(reg))
        {
            return Err("fixed register is outside its allowed register set".to_owned());
        }
        Ok(())
    };
    for &spec in code.specs.iter().chain(&code.block_param_specs) {
        check(spec)?;
    }
    if code.block_param_specs.len() != code.block_params.len() {
        return Err("block parameters have the wrong specification count".to_owned());
    }
    for inst in &code.instructions {
        if code.specs.get(inst.specs.range()).is_none()
            || inst.specs.len() != inst.operands.len() + usize::from(inst.result.is_some())
        {
            return Err("instruction has the wrong specification count".to_owned());
        }
        for at in usize::from(inst.result.is_some())..inst.specs.len() {
            let spec = code.spec(inst, at).expect("operand spec");
            if let Constraint::Tied(_) = spec.constraint {
                let def = code.spec(inst, 0).ok_or("tie has no result")?;
                if inst.result.is_none() || spec.allowed.0 & def.allowed.0 & file.0 == 0 {
                    return Err("tied operand and result have no common register".to_owned());
                }
                if let Constraint::Fixed(reg) = def.constraint
                    && !spec.allowed.contains(reg)
                {
                    return Err("tied operand excludes the fixed result register".to_owned());
                }
            }
        }
    }
    for block in &code.blocks {
        if let Terminator::Branch { allowed, .. } = block.terminator
            && allowed.0 & file.0 == 0
        {
            return Err("branch has no allowed condition register".to_owned());
        }
    }
    Ok(())
}

fn verify_allowed<R: Register>(location: Location<R>, allowed: RegSet) -> Result<(), String> {
    if matches!(location, Location::Register(reg) if allowed.contains(reg)) {
        Ok(())
    } else {
        Err(format!(
            "allocation location {location:?} is outside {allowed:?}"
        ))
    }
}

/// Computes a preferred bank for each value.
///
/// The preference is the bank of the value's definition, narrowed by its uses
/// when they agree. Uses that conflict require transfers. They do not make a
/// value impossible to allocate.
#[expect(
    clippy::too_many_lines,
    reason = "derive and coalesce bank preferences in one monotonic analysis"
)]
fn preferred_sets<R: Register>(code: &Code<R>) -> Vec<RegSet> {
    let file = RegSet::of(&code.registers);
    let mut definitions = vec![file; code.values];
    let mut uses = vec![file; code.values];
    for (&value, spec) in code.block_params.iter().zip(&code.block_param_specs) {
        definitions[value.index()].0 &= spec.allowed.0;
    }
    for inst in &code.instructions {
        let offset = usize::from(inst.result.is_some());
        if let Some(value) = inst.result {
            definitions[value.index()].0 &= code.spec(inst, 0).expect("result spec").allowed.0;
        }
        for (at, &value) in code.operands[inst.operands.range()].iter().enumerate() {
            uses[value.index()].0 &= code.spec(inst, offset + at).expect("use spec").allowed.0;
        }
    }
    for block in &code.blocks {
        if let Terminator::Branch {
            condition, allowed, ..
        } = block.terminator
        {
            uses[condition.index()].0 &= allowed.0;
        }
    }
    // A return names an exact register, not a bank. That preference is kept
    // in `preferred_registers` instead. Narrowing a home to that register
    // would prevent a live value from staying in a callee-saved register
    // across a call.
    let mut homes: Vec<_> = definitions
        .into_iter()
        .zip(uses)
        .map(|(definition, uses)| {
            let common = definition.0 & uses.0;
            if common == 0 {
                definition
            } else {
                RegSet(common)
            }
        })
        .collect();
    let mut reads = vec![0u8; code.values];
    for &value in &code.operands {
        reads[value.index()] = reads[value.index()].saturating_add(1);
    }
    for block in &code.blocks {
        if let Terminator::Branch { condition, .. } = block.terminator {
            reads[condition.index()] = reads[condition.index()].saturating_add(1);
        }
    }
    // Coalesce each tied input that has a single use into the preferred bank
    // of the instruction that consumes it. This includes copies that only
    // change the representation. Without that, a word load before a float
    // bitcast would choose a GPR only because its copy allows both.
    loop {
        let mut changed = false;
        for inst in code.instructions.iter().rev() {
            let Some(result) = inst.result else { continue };
            for (at, &input) in code.operands[inst.operands.range()].iter().enumerate() {
                if reads[input.index()] != 1
                    || code.spec(inst, at + 1).expect("use spec").constraint != Constraint::Tied(0)
                {
                    continue;
                }
                let common = homes[input.index()].0 & homes[result.index()].0;
                if common != 0 && common != homes[input.index()].0 {
                    homes[input.index()].0 = common;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    homes
}

/// Returns, for each value, the value that an instruction overwrites it with.
///
/// That is the result of an instruction that takes the value in the result's
/// own register.
fn overwritten<R: Register>(code: &Code<R>) -> Vec<Option<VReg>> {
    let mut overwritten = vec![None; code.values];
    for inst in &code.instructions {
        if let (Some(result), Some(&tied)) =
            (inst.result, code.operands[inst.operands.range()].first())
            && code.spec(inst, 1).map(|spec| spec.constraint) == Some(Constraint::Tied(0))
        {
            overwritten[tied.index()].get_or_insert(result);
        }
    }
    overwritten
}

/// Returns, indexed by value, where each value is passed along an edge.
///
/// Each entry is the target block and the parameter that receives the value.
fn passed_to<R: Register>(code: &Code<R>) -> Vec<Vec<PassedAs>> {
    let mut passed = vec![Vec::new(); code.values];
    for block in &code.blocks {
        for (target, args) in edges(block.terminator) {
            let params = &code.block_params[code.blocks[target].params.range()];
            for (&arg, &param) in code.operands[args.range()].iter().zip(params) {
                passed[arg.index()].push(PassedAs { target, param });
            }
        }
    }
    passed
}

/// Returns the register each value is best defined in.
///
/// That is the register that every fixed use of the value, and every return
/// of it, requests, where they all agree. There is none where they differ or
/// where nothing requests a register.
fn preferred_registers<R: Register>(code: &Code<R>) -> Vec<Option<R>> {
    // `None` means nothing has requested a register yet. `Some(None)` means
    // uses requested different registers.
    let mut requested: Vec<Option<Option<R>>> = vec![None; code.values];
    let mut request = |value: VReg, reg: Option<R>| {
        let entry = &mut requested[value.index()];
        *entry = match *entry {
            None => Some(reg),
            Some(Some(before)) if Some(before) == reg => Some(Some(before)),
            Some(_) => Some(None),
        };
    };
    for inst in &code.instructions {
        let def_offset = usize::from(inst.result.is_some());
        for (at, &operand) in code.operands[inst.operands.range()].iter().enumerate() {
            match code.spec(inst, def_offset + at).map(|spec| spec.constraint) {
                Some(Constraint::Fixed(reg)) => request(operand, Some(reg)),
                Some(_) => {}
                None => request(operand, None),
            }
        }
    }
    for block in &code.blocks {
        let Terminator::Return { values, registers } = block.terminator else {
            continue;
        };
        for (&value, &reg) in code.operands[values.range()].iter().zip(registers) {
            request(value, Some(reg));
        }
    }
    let mut preferred: Vec<_> = requested.into_iter().map(Option::flatten).collect();
    tie_back(code, &mut preferred);
    preferred
}

/// Returns, for each value, every register the value would have to move out
/// of.
///
/// These are the registers that an instruction the value is live across
/// clobbers or uses as scratch. They also include each register that such an
/// instruction names itself for one of its operands or for its result.
fn hazards<R: Register>(code: &Code<R>, liveness: &Liveness) -> Vec<RegSet> {
    let mut hazards = vec![RegSet::EMPTY; code.values];
    for layout in &liveness.blocks {
        for points in &layout.instructions {
            let inst = code.instructions[points.instruction];
            let requirements = inst;
            let mut disturbed = requirements.clobbers.0 | requirements.scratch.0;
            let count = usize::from(inst.result.is_some()) + inst.operands.range().len();
            for at in 0..count {
                if let Some(Constraint::Fixed(reg)) =
                    code.spec(&inst, at).map(|spec| spec.constraint)
                {
                    disturbed |= RegSet::of(&[reg]).0;
                }
            }
            if disturbed == 0 {
                continue;
            }
            let before = &liveness.live(points.early);
            for value in liveness.live(points.late).iter() {
                if before.contains(value) && Some(value) != inst.result {
                    hazards[value.index()].0 |= disturbed;
                }
            }
        }
    }
    tie_hazards(code, liveness, &mut hazards);
    hazards
}

/// Handles each value passed to a block that is not needed after the pass.
///
/// Such a value is located where the block's parameter will be. Returns
/// whether anything was learned.
fn propagate_parameter_hazards<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    entries: &[Option<Point>],
    hazards: &mut [RegSet],
) -> bool {
    let mut learned = false;
    for block in &code.blocks {
        for (target, args) in edges(block.terminator) {
            let target_block = code.blocks[target];
            let params = &code.block_params[target_block.params.range()];
            let Some(entry) = entries[target.index()] else {
                continue;
            };
            for (&arg, &param) in code.operands[args.range()].iter().zip(params) {
                if arg == param || liveness.live(entry).contains(arg) {
                    continue;
                }
                let joined = hazards[arg.index()].0 | hazards[param.index()].0;
                if joined != hazards[arg.index()].0 {
                    hazards[arg.index()].0 = joined;
                    learned = true;
                }
            }
        }
    }
    learned
}

/// Makes an operand that is overwritten with the result avoid whatever the
/// result must avoid.
///
/// Where the operand is read for the last time, it is in the same place
/// that the result will be. So it should avoid the same registers.
fn tie_hazards<R: Register>(code: &Code<R>, liveness: &Liveness, hazards: &mut [RegSet]) {
    let mut entries = vec![None; code.blocks.len()];
    for layout in &liveness.blocks {
        entries[layout.block.index()] = Some(layout.entry);
    }
    loop {
        let mut learned = propagate_parameter_hazards(code, liveness, &entries, hazards);
        for points in liveness
            .blocks
            .iter()
            .rev()
            .flat_map(|layout| layout.instructions.iter().rev())
        {
            let inst = code.instructions[points.instruction];
            let (Some(result), Some(&tied)) =
                (inst.result, code.operands[inst.operands.range()].first())
            else {
                continue;
            };
            if code.spec(&inst, 1).map(|spec| spec.constraint) != Some(Constraint::Tied(0))
                || liveness.live(points.late).contains(tied)
            {
                continue;
            }
            let joined = hazards[tied.index()].0 | hazards[result.index()].0;
            if joined != hazards[tied.index()].0 {
                hazards[tied.index()].0 = joined;
                learned = true;
            }
        }
        if !learned {
            return;
        }
    }
}

/// Prefers to hold an operand that an instruction overwrites with its
/// result where that result is, so that nothing moves between them.
///
/// In the same way, it prefers to hold a value passed to a block where the
/// block's parameter is. It works backward along a run of such instructions
/// and jumps until nothing more is learned.
///
/// This applies even to an operand that is also read elsewhere. The
/// instruction that reads it first reads it where it is. Only a preference
/// is learned, and liveness overrides it where the two values would
/// conflict.
fn tie_back<R: Register>(code: &Code<R>, preferred: &mut [Option<R>]) {
    loop {
        let mut learned = prefer_parameter_registers(code, preferred);
        for inst in code.instructions.iter().rev() {
            let Some(result) = inst.result else {
                continue;
            };
            let Some(&tied) = code.operands[inst.operands.range()].first() else {
                continue;
            };
            if code.spec(inst, 1).map(|spec| spec.constraint) != Some(Constraint::Tied(0))
                || preferred[tied.index()].is_some()
            {
                continue;
            }
            if let Some(reg) = preferred[result.index()] {
                preferred[tied.index()] = Some(reg);
                learned = true;
            }
        }
        if !learned {
            return;
        }
    }
}

/// Prefers to hold a value that a jump passes to a block where the block's
/// parameter is, so that the jump moves nothing.
///
/// Returns whether anything was learned.
fn prefer_parameter_registers<R: Register>(code: &Code<R>, preferred: &mut [Option<R>]) -> bool {
    let mut learned = false;
    for block in &code.blocks {
        let edges = match block.terminator {
            Terminator::Jump { target, args } => [Some((target, args)), None],
            Terminator::Branch {
                then_target,
                then_args,
                else_target,
                else_args,
                ..
            } => [
                Some((then_target, then_args)),
                Some((else_target, else_args)),
            ],
            Terminator::Return { .. } | Terminator::Halt => [None, None],
        };
        for (target, args) in edges.into_iter().flatten() {
            let params = &code.block_params[code.blocks[target].params.range()];
            for (&arg, &param) in code.operands[args.range()].iter().zip(params) {
                if preferred[arg.index()].is_none()
                    && let Some(reg) = preferred[param.index()]
                {
                    preferred[arg.index()] = Some(reg);
                    learned = true;
                }
            }
        }
    }
    learned
}

/// Returns the number of frame slots each function needs.
///
/// A function needs slots up to one past the last slot that any of its
/// values or moves uses. It needs at least one slot if a move it makes goes
/// through the frame, if only for the temporary slot zero that breaks a
/// cycle of copies. It needs none if it uses no frame.
///
/// Slots are numbered within a function, and a move stays within one
/// function, so each function is sized by its own slots and moves. The
/// transitions at one point are planned together, once, as the moves made
/// at that point.
fn function_spill_slots<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    states: &States<R>,
    transitions: &[Transition<R>],
    operand_moves: &[Vec<CopyMove<R>>],
    edge_moves: &[EdgeMoves<R>],
) -> Result<Vec<u32>, String> {
    // Records, for each function, whether it uses its frame and the last
    // slot it refers to.
    let mut frame: Vec<FrameUse> = vec![FrameUse::default(); function_count(code)];
    let owner_at = |point| owner_at(code, liveness, point);
    note_points(code, liveness, states, &mut frame);
    // Plan the transitions at each point as the moves made at that point.
    for PointCopies { at: point, copies } in &copies_at_points(transitions) {
        let owner =
            owner_at(*point).ok_or_else(|| "transition has no owning function".to_owned())?;
        let plan = parallel_copy::plan(copies, Some(code.temporary(copies)))
            .expect("allocation transition copies were already planned");
        note_moves(&mut frame, owner, plan.moves());
    }
    for layout in &liveness.blocks {
        let owner = code.blocks[layout.block].owner;
        for points in &layout.instructions {
            note_moves(
                &mut frame,
                owner,
                &operand_moves[points.instruction.index()],
            );
        }
    }
    for edge in edge_moves {
        note_moves(&mut frame, code.blocks[edge.from].owner, &edge.moves);
    }
    frame
        .into_iter()
        .map(|FrameUse { used, last }| {
            if !used {
                return Ok(0);
            }
            last.unwrap_or(0)
                .checked_add(1)
                .ok_or_else(|| "spill frame exceeds 4G slots".to_owned())
        })
        .collect()
}

/// Whether a function uses its frame, and the last slot it refers to.
#[derive(Clone, Copy, Debug, Default)]
struct FrameUse {
    used: bool,
    last: Option<u32>,
}

/// Widens each function's frame to hold every slot that a value is written
/// to where the value is created.
///
/// A value is still written to its slot even if nothing that refers to that
/// slot reads it back. The value must not land on whatever lies past the
/// spills.
fn widen_for_stores<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    stores: &[Store<R>],
    spill_slots: &mut [u32],
) -> Result<(), String> {
    for &Store {
        at: point,
        slot: SpillSlot(slot),
        ..
    } in stores
    {
        let owner = owner_at(code, liveness, point)
            .ok_or_else(|| "spill store has no owning function".to_owned())?;
        let needed = slot
            .checked_add(1)
            .ok_or_else(|| "spill frame exceeds 4G slots".to_owned())?;
        let slots = &mut spill_slots[owner.index()];
        *slots = (*slots).max(needed);
    }
    Ok(())
}

/// Returns how many functions an index keyed by function source needs room
/// for.
fn function_count<R>(code: &Code<R>) -> usize {
    code.functions
        .iter()
        .map(|function| function.source.index())
        .max()
        .map_or(0, |last| last + 1)
}

/// Returns the function whose block contains `point`.
fn owner_at<R>(code: &Code<R>, liveness: &Liveness, point: Point) -> Option<FunctionId> {
    let block = *liveness.point_blocks.get(point.index())?;
    Some(code.blocks[block].owner)
}

/// Returns the copies each transition makes, grouped by the point where they
/// are made, in the order the points first appear.
fn copies_at_points<R: Register>(transitions: &[Transition<R>]) -> Vec<PointCopies<R>> {
    let mut at_point: Vec<PointCopies<R>> = Vec::new();
    let mut found: HashMap<usize, usize> = HashMap::default();
    for transition in transitions {
        let copy = ParallelCopy::between(place(transition.from), place(transition.to));
        if let Some(&group) = found.get(&transition.at.index()) {
            at_point[group].copies.push(copy);
        } else {
            found.insert(transition.at.index(), at_point.len());
            at_point.push(PointCopies {
                at: transition.at,
                copies: vec![copy],
            });
        }
    }
    at_point
}

#[derive(Debug)]
struct PointCopies<R> {
    at: Point,
    copies: Vec<ParallelCopy<R>>,
}

/// Records that each function uses its frame wherever a value is in the
/// frame at a point in one of the function's blocks.
fn note_points<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    states: &States<R>,
    frame: &mut [FrameUse],
) {
    for at in 0..liveness.points() {
        let Some(state) = states.at(liveness, at) else {
            continue;
        };
        let owner = code.blocks[state.block].owner;
        for &location in state.locations {
            frame_note(frame, owner, place(location));
        }
    }
}

/// Records that `owner` uses its frame wherever `moves` go through the
/// frame.
fn note_moves<R: Register>(frame: &mut [FrameUse], owner: FunctionId, moves: &[CopyMove<R>]) {
    for movement in moves {
        let CopySource::Place(source) = movement.source();
        frame_note(frame, owner, source);
        frame_note(frame, owner, movement.destination());
    }
}

/// Records that `owner` uses its frame at `place`, if `place` is in the
/// frame.
fn frame_note<R: Copy>(frame: &mut [FrameUse], owner: FunctionId, place: Place<R>) {
    let entry = &mut frame[owner.index()];
    if let Place::Frame(slot) = place {
        entry.used = true;
        entry.last = Some(
            entry
                .last
                .map_or_else(|| slot.number(), |last| last.max(slot.number())),
        );
    }
}

fn collect_instruction_data<T>(
    data: Vec<Option<Vec<T>>>,
    what: &str,
) -> Result<Vec<Vec<T>>, String> {
    data.into_iter()
        .enumerate()
        .map(|(at, entry)| entry.ok_or_else(|| format!("instruction i{at} has no {what}")))
        .collect()
}

fn verify_constraint<R: Register>(
    location: Location<R>,
    constraint: Constraint<R>,
    tied: Option<Location<R>>,
) -> Result<(), String> {
    let valid = match constraint {
        Constraint::Any => matches!(location, Location::Register(_)),
        Constraint::Fixed(reg) => location == Location::Register(reg),
        Constraint::Tied(0) => {
            matches!(location, Location::Register(_)) && tied.is_none_or(|tied| tied == location)
        }
        Constraint::Tied(_) => false,
    };
    if valid {
        Ok(())
    } else {
        Err(format!(
            "allocation location {location:?} violates {constraint:?}"
        ))
    }
}

/// Returns the order in which to allocate blocks, as positions in the block
/// list of `liveness`.
///
/// This is the order the blocks are laid out in, except that a block none
/// of whose predecessors is allocated yet is put off until one of them is,
/// and is taken then. A block allocated before any of its predecessors
/// starts with its values wherever they fall. Every predecessor, allocated
/// later, then moves everything to match. For example, a loop's exit block
/// laid out before the loop would shuffle every value on each exit.
///
/// Likewise, a block whose only allocated predecessors run rarely, as
/// `rare` specifies, waits for a predecessor that does not, if there is one
/// that does not depend on the block. If the block started where a rare
/// predecessor left its values, everything moved out around that
/// predecessor's call would be moved back on the edge taken often.
fn allocation_order(
    liveness: &Liveness,
    predecessors: &[Vec<Predecessor>],
    successors: &[Vec<BlockId>],
    rare: &[bool],
) -> Vec<usize> {
    let count = liveness.blocks.len();
    let mut position = vec![usize::MAX; predecessors.len()];
    for (at, layout) in liveness.blocks.iter().enumerate() {
        position[layout.block.index()] = at;
    }
    let mut order = Ordering {
        liveness,
        predecessors,
        successors,
        rare,
        position,
        done: vec![false; count],
        deferred: vec![Vec::new(); count],
        deferred_for_frequent: vec![false; count],
        released: vec![false; count],
        marks: Marks {
            seen: vec![0; successors.len()],
            search: 0,
        },
        order: Vec::with_capacity(count),
    };
    // Take each block in layout order. Then, while a block still waits for
    // a predecessor that runs often and in turn waits on it, take the first
    // such block as it is.
    for next in 0..count {
        order.take(next);
    }
    while let Some(at) = order.release_next() {
        order.take(at);
    }
    // Blocks that no allocated block leads to go last, in layout order.
    let Ordering {
        done, mut order, ..
    } = order;
    order.extend((0..count).filter(|&at| !done[at]));
    order
}

/// The state used while computing [`allocation_order`]. Blocks are indexed
/// by position.
struct Ordering<'a> {
    liveness: &'a Liveness,
    predecessors: &'a [Vec<Predecessor>],
    successors: &'a [Vec<BlockId>],
    rare: &'a [bool],
    /// Each block's position, indexed by block.
    position: Vec<usize>,
    done: Vec<bool>,
    /// For each block, the blocks put off until it is allocated.
    deferred: Vec<Vec<usize>>,
    /// Whether each block has waited for a predecessor that runs often, and
    /// whether it was then taken without one.
    deferred_for_frequent: Vec<bool>,
    released: Vec<bool>,
    /// Marks the blocks that a search from a block reaches, each with the
    /// search's number.
    marks: Marks,
    order: Vec<usize>,
}

#[derive(Debug)]
struct Marks {
    seen: Vec<u32>,
    search: u32,
}

impl Ordering<'_> {
    /// Allocates `start` if nothing holds it back, and then the blocks that
    /// waited for it, lowest position first.
    fn take(&mut self, start: usize) {
        let mut ready = std::collections::BinaryHeap::from([std::cmp::Reverse(start)]);
        while let Some(std::cmp::Reverse(at)) = ready.pop() {
            if self.done[at] {
                continue;
            }
            let pending = self.pending_predecessors(at);
            if !pending.is_empty() {
                self.deferred_for_frequent[at] |= self.has_done_predecessor(at);
                for from in pending {
                    self.deferred[from].push(at);
                }
                continue;
            }
            self.done[at] = true;
            self.order.push(at);
            ready.extend(
                std::mem::take(&mut self.deferred[at])
                    .into_iter()
                    .map(std::cmp::Reverse),
            );
        }
    }

    fn predecessors_of(&self, at: usize) -> &[Predecessor] {
        &self.predecessors[self.liveness.blocks[at].block.index()]
    }

    fn is_done(&self, block: BlockId) -> bool {
        self.done[self.position[block.index()]]
    }

    fn is_rare(&self, block: BlockId) -> bool {
        self.rare.get(block.index()).copied().unwrap_or(false)
    }

    fn has_done_predecessor(&self, at: usize) -> bool {
        self.predecessors_of(at)
            .iter()
            .any(|predecessor| self.is_done(predecessor.from))
    }

    /// Returns the blocks that `at` waits for.
    ///
    /// If none of its predecessors is allocated, it waits for every
    /// predecessor. If only rare predecessors are allocated, it waits for
    /// the predecessors that run often, except those it leads to.
    fn pending_predecessors(&mut self, at: usize) -> Vec<usize> {
        if !self.has_done_predecessor(at) {
            let predecessors = self.predecessors_of(at);
            return predecessors
                .iter()
                .map(|predecessor| self.position[predecessor.from.index()])
                .collect();
        }
        let predecessors = self.predecessors_of(at);
        if self.released[at]
            || predecessors.iter().any(|predecessor| {
                self.is_done(predecessor.from) && !self.is_rare(predecessor.from)
            })
        {
            return Vec::new();
        }
        let often: Vec<_> = predecessors
            .iter()
            .filter(|predecessor| {
                !self.is_rare(predecessor.from) && !self.is_done(predecessor.from)
            })
            .map(|predecessor| predecessor.from)
            .collect();
        if often.is_empty() {
            return Vec::new();
        }
        reach_from(
            self.liveness.blocks[at].block,
            self.successors,
            &mut self.marks,
        );
        let Marks { seen, search } = &self.marks;
        often
            .into_iter()
            .filter(|from| seen[from.index()] != *search)
            .map(|from| self.position[from.index()])
            .collect()
    }

    /// Returns the first block that is still waiting for a frequently run
    /// predecessor and has one predecessor already allocated.
    ///
    /// The block is now taken without that frequently run predecessor.
    fn release_next(&mut self) -> Option<usize> {
        let at = (0..self.done.len()).find(|&at| {
            !self.done[at]
                && self.deferred_for_frequent[at]
                && !self.released[at]
                && self.has_done_predecessor(at)
        })?;
        self.released[at] = true;
        Some(at)
    }
}

/// Marks every block reachable from `block` through `successors` with the
/// number of a new search.
fn reach_from(block: BlockId, successors: &[Vec<BlockId>], marks: &mut Marks) {
    let Marks { seen, search } = marks;
    *search += 1;
    let mut stack = successors[block.index()].clone();
    while let Some(next) = stack.pop() {
        if seen[next.index()] == *search {
            continue;
        }
        seen[next.index()] = *search;
        stack.extend(&successors[next.index()]);
    }
}

/// Returns each block's successors, following only the edges that do not
/// close a loop.
fn successor_lists<R: Register>(code: &Code<R>, liveness: &Liveness) -> Vec<Vec<BlockId>> {
    let back = distance::depth_first(code).back;
    let mut found = vec![Vec::new(); code.blocks.len()];
    for layout in &liveness.blocks {
        let at = layout.block.index();
        found[at] = successors(code.blocks[layout.block].terminator)
            .into_iter()
            .zip(back[at])
            .filter_map(|(target, back)| target.filter(|_| !back))
            .collect();
    }
    found
}

/// Returns each block's predecessors, each with the arguments it passes to
/// the block.
fn predecessors<R: Register>(code: &Code<R>, liveness: &Liveness) -> Vec<Vec<Predecessor>> {
    let mut found = vec![Vec::new(); code.blocks.len()];
    for layout in &liveness.blocks {
        for (target, args) in edges(code.blocks[layout.block].terminator) {
            found[target.index()].push(Predecessor {
                from: layout.block,
                args,
            });
        }
    }
    found
}

fn edges<R: Copy>(terminator: Terminator<R>) -> impl Iterator<Item = (BlockId, Range)> {
    match terminator {
        Terminator::Jump { target, args } => [Some((target, args)), None],
        Terminator::Branch {
            then_target,
            then_args,
            else_target,
            else_args,
            ..
        } => [
            Some((then_target, then_args)),
            Some((else_target, else_args)),
        ],
        Terminator::Return { .. } | Terminator::Halt => [None, None],
    }
    .into_iter()
    .flatten()
}

#[must_use]
pub const fn place<R: Register>(location: Location<R>) -> Place<R> {
    match location {
        Location::Register(reg) => Place::Register(reg),
        Location::Spill(SpillSlot(slot)) => Place::Frame(FrameSlot::at(slot)),
    }
}

impl<R: Register> Allocation<R> {
    /// Returns the values created at `point` that are written to memory
    /// there, each with the register it is written from.
    pub fn stores_at(&self, point: Point) -> impl Iterator<Item = (R, SpillSlot)> + '_ {
        let at = point.index();
        self.stores[run_of(&self.index.stores, at)]
            .iter()
            .map(|store| (store.register, store.slot))
    }

    /// Returns the transitions that take place at `point`.
    #[must_use]
    pub fn transitions_at(&self, point: Point) -> &[Transition<R>] {
        let at = point.index();
        &self.transitions[run_of(&self.index.transitions, at)]
    }

    /// Returns the registers that contain a value at `point`.
    #[must_use]
    pub fn occupied(&self, point: Point) -> RegSet {
        self.occupancy[point.index()].occupied
    }

    /// Returns whether a value is kept in memory at `point`.
    #[must_use]
    pub fn has_spill_at(&self, point: Point) -> bool {
        self.occupancy[point.index()].spilled
    }

    #[expect(
        clippy::too_many_lines,
        reason = "the allocation boundary verifies ranges, transitions, moves, and costs"
    )]
    fn verify(&self, code: &Code<R>, liveness: &Liveness) -> Result<(), String> {
        if [self.operands.len(), self.sources.len()] != [code.operands.len(); 2]
            || self.results.len() != code.instructions.len()
            || self.operand_moves.len() != code.instructions.len()
            || self.params.len() != code.block_params.len()
            || self.conditions.len() != code.blocks.len()
            || self.occupancy.len() != liveness.points()
        {
            return Err("allocation omitted a placement".to_owned());
        }
        // A spill slot that is referred to anywhere was referred to at a
        // point. Each function's frame is sized by the slots that its points
        // refer to.
        for &Store {
            at: point,
            slot: SpillSlot(slot),
            ..
        } in &self.stores
        {
            let owner = owner_at(code, liveness, point)
                .ok_or_else(|| "spill store has no owning function".to_owned())?;
            if self
                .spill_slots
                .get(owner.index())
                .is_none_or(|&slots| slot >= slots)
            {
                return Err("allocation stores past its spill frame".to_owned());
            }
        }
        if !self
            .transitions
            .is_sorted_by_key(|transition| transition.at.0)
        {
            return Err("allocation transitions are out of point order".to_owned());
        }
        for transition in &self.transitions {
            if transition.from == transition.to
                || transition.at.index() >= liveness.points()
                || transition.value.index() >= code.values
            {
                return Err("allocation contains an invalid split transition".to_owned());
            }
        }
        if usize::try_from(self.edges).expect("edge count fits") != self.edge_moves.len() {
            return Err("allocation omitted edge move plans".to_owned());
        }
        let mut cost = TransitionCost::default();
        for movement in self.edge_moves.iter().flat_map(|edge| &edge.moves) {
            let requirements = movement.requirements();
            cost.instructions = cost
                .instructions
                .checked_add(u32::from(requirements.instructions))
                .ok_or_else(|| "verified edge instruction cost overflow".to_owned())?;
            cost.memory_accesses = cost
                .memory_accesses
                .checked_add(
                    u32::from(requirements.memory_reads) + u32::from(requirements.memory_writes),
                )
                .ok_or_else(|| "verified edge memory cost overflow".to_owned())?;
        }
        if cost != self.edge_cost {
            return Err("allocation edge cost disagrees with its moves".to_owned());
        }
        if self.edges > u32::try_from(liveness.blocks.len().saturating_mul(2)).unwrap_or(u32::MAX) {
            return Err("allocation has too many CFG edges".to_owned());
        }
        Ok(())
    }
}

impl<R: Register> From<parallel_copy::PlanError<R>> for String {
    fn from(error: parallel_copy::PlanError<R>) -> Self {
        format!("edge copy cannot be planned: {error:?}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use barb::index::Range;

    /// A machine with two registers and nothing else known about it.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Two {
        A,
        B,
    }

    impl Register for Two {
        fn number(self) -> u8 {
            match self {
                Self::A => 0,
                Self::B => 1,
            }
        }
    }

    const ANY: OperandSpec<Two> = OperandSpec {
        role: Role::Use,
        timing: Timing::Early,
        constraint: Constraint::Any,
        allowed: RegSet(u64::MAX),
    };

    /// Builds code that creates `count` values, then reads each once, last
    /// first.
    ///
    /// Nothing is returned. More values are live at once than two registers
    /// can hold.
    fn under_pressure(count: usize) -> Code<Two> {
        let reads: Vec<_> = (0..count).rev().collect();
        defines_then_reads(count, &reads)
    }

    /// Builds code that creates `count` values, then reads each once in the
    /// order that `reads` gives.
    #[expect(
        clippy::too_many_lines,
        reason = "one straight-line function built by hand"
    )]
    fn defines_then_reads(count: usize, reads: &[usize]) -> Code<Two> {
        let mut code = Code {
            values: count,
            operands: Vec::new(),
            instructions: Pool::default(),
            specs: Vec::new(),
            order: Vec::new(),
            block_params: Vec::new(),
            block_param_specs: Vec::new(),
            blocks: Pool::default(),
            functions: vec![Function {
                source: FunctionId::at(0),
                entry: BlockId::at(0),
            }],
            registers: vec![Two::A, Two::B],
            copy_scratch: None,
            rare: Vec::new(),
        };
        let push_instruction = |code: &mut Code<Two>, operands: &[VReg], result: Option<VReg>| {
            let start = code.operands.len();
            code.operands.extend_from_slice(operands);
            let specs = code.specs.len();
            let count = usize::from(result.is_some()) + operands.len();
            code.specs.extend((0..count).map(|_| ANY));
            let id = code.instructions.push(Inst {
                operands: Range::of(start, operands.len()),
                result,
                specs: Range::of(specs, count),
                scratch: RegSet::EMPTY,
                clobbers: RegSet::EMPTY,
            });
            code.order.push(id);
        };
        for at in 0..count {
            push_instruction(&mut code, &[], Some(VReg::at(at)));
        }
        for &at in reads {
            push_instruction(&mut code, &[VReg::at(at)], None);
        }
        code.blocks.push(Block {
            owner: FunctionId::at(0),
            params: Range::EMPTY,
            instructions: Range::of(0, code.order.len()),
            terminator: Terminator::Halt,
        });
        code
    }

    fn solve_live_out(code: &Code<Two>, blocks: &[BlockId]) -> Vec<BitSet<Local>> {
        let mut numbering = Numbering {
            local: vec![None; code.values],
            position: vec![0; code.blocks.len()],
        };
        let bound = numbering.number(code, blocks).len();
        live_out(code, blocks, bound, &numbering)
    }

    #[test]
    fn live_out_grows_even_if_live_in_does_not() {
        let mut code = defines_then_reads(1, &[0]);
        let define = BlockId::at(0);
        let read = code.blocks.push(Block {
            instructions: Range::of(1, 1),
            ..code.blocks[define]
        });
        code.blocks[define].instructions = Range::of(0, 1);
        code.blocks[define].terminator = Terminator::Jump {
            target: read,
            args: Range::EMPTY,
        };

        let empty = BitSet::new(1);
        let mut live = empty.clone();
        live.insert(Local::at(0));
        assert_eq!(
            solve_live_out(&code, &[define, read]),
            [live.clone(), empty.clone()]
        );
        // In this order the definition is processed before the use and must
        // be revisited.
        assert_eq!(solve_live_out(&code, &[read, define]), [empty, live]);
    }

    #[test]
    fn a_disconnected_self_loop_still_propagates_liveness() {
        let mut code = defines_then_reads(1, &[0]);
        let entry = BlockId::at(0);
        code.blocks[entry].instructions = Range::EMPTY;
        let define = BlockId::at(1);
        let read = BlockId::at(2);
        code.blocks.push(Block {
            instructions: Range::of(0, 1),
            terminator: Terminator::Jump {
                target: read,
                args: Range::EMPTY,
            },
            ..code.blocks[entry]
        });
        code.blocks.push(Block {
            instructions: Range::of(1, 1),
            terminator: Terminator::Jump {
                target: read,
                args: Range::EMPTY,
            },
            ..code.blocks[entry]
        });

        let empty = BitSet::new(1);
        let mut live = empty.clone();
        live.insert(Local::at(0));
        assert_eq!(
            solve_live_out(&code, &[entry, define, read]),
            [empty, live.clone(), live]
        );
    }

    /// Returns whether `value` is kept in memory at any point.
    fn spilled(liveness: &Liveness, states: &States<Two>, value: usize) -> bool {
        (0..liveness.points()).any(|at| {
            matches!(
                states.location(liveness, Point(u32::try_from(at).unwrap()), VReg::at(value)),
                Some(Location::Spill(_))
            )
        })
    }

    #[test]
    fn a_machine_of_two_registers_spills_what_it_cannot_hold() {
        let (liveness, _, states) = allocate_recording(&under_pressure(5)).unwrap();
        assert!((0..5).any(|value| spilled(&liveness, &states, value)));
        let (liveness, _, states) = allocate_recording(&under_pressure(2)).unwrap();
        assert!(!(0..2).any(|value| spilled(&liveness, &states, value)));
    }

    #[test]
    fn what_is_read_furthest_ahead_waits_in_memory() {
        let (liveness, _, states) = allocate_recording(&defines_then_reads(3, &[1, 2, 0])).unwrap();
        let spilled = |value: usize| spilled(&liveness, &states, value);
        assert!(spilled(0));
        assert!(!spilled(1));
    }

    /// A value evicted from its register once, in code with no loop, is
    /// written to memory at the eviction rather than where it is created.
    ///
    /// The store is placed where the value moves into memory, and nothing
    /// writes the value twice.
    #[test]
    fn a_value_spilled_once_is_written_where_it_goes_into_memory() {
        let code = defines_then_reads(3, &[1, 2, 0]);
        let (liveness, allocation, states) = allocate_recording(&code).unwrap();
        assert!(spilled(&liveness, &states, 0));
        assert!(allocation.stores.is_empty(), "{:?}", allocation.stores);
        let written = allocation
            .transitions
            .iter()
            .filter(|transition| {
                transition.value == VReg::at(0)
                    && matches!(transition.from, Location::Register(_))
                    && matches!(transition.to, Location::Spill(_))
            })
            .count();
        assert_eq!(written, 1, "{:?}", allocation.transitions);
    }

    /// Appends one instruction to `code`'s order, with every place it names
    /// allowed in any register.
    fn append(code: &mut Code<Two>, operands: &[VReg], result: Option<VReg>) {
        let start = code.operands.len();
        code.operands.extend_from_slice(operands);
        let specs = code.specs.len();
        let count = usize::from(result.is_some()) + operands.len();
        code.specs.extend((0..count).map(|_| ANY));
        let id = code.instructions.push(Inst {
            operands: Range::of(start, operands.len()),
            result,
            specs: Range::of(specs, count),
            scratch: RegSet::EMPTY,
            clobbers: RegSet::EMPTY,
        });
        code.order.push(id);
    }

    /// Adds a block containing everything in `code`'s order from `from` on.
    fn close(code: &mut Code<Two>, from: usize, terminator: Terminator<Two>) {
        code.blocks.push(Block {
            owner: FunctionId::at(0),
            params: Range::EMPTY,
            instructions: Range::of(from, code.order.len() - from),
            terminator,
        });
    }

    /// Builds code that creates `v0`, then loops, reading `v1` and creating
    /// two values of its own on every iteration, and then reads `v0`.
    fn loop_past() -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 4;
        code.blocks = Pool::default();
        append(&mut code, &[], Some(VReg::at(0)));
        append(&mut code, &[], Some(VReg::at(1)));
        let jump = Terminator::Jump {
            target: BlockId::at(1),
            args: Range::EMPTY,
        };
        close(&mut code, 0, jump);
        let body = code.order.len();
        append(&mut code, &[VReg::at(1)], Some(VReg::at(2)));
        append(&mut code, &[VReg::at(2), VReg::at(1)], Some(VReg::at(3)));
        let loop_back = Terminator::Branch {
            condition: VReg::at(3),
            allowed: RegSet(u64::MAX),
            then_target: BlockId::at(1),
            then_args: Range::EMPTY,
            else_target: BlockId::at(2),
            else_args: Range::EMPTY,
        };
        close(&mut code, body, loop_back);
        let after = code.order.len();
        append(&mut code, &[VReg::at(0)], None);
        close(&mut code, after, Terminator::Halt);
        code
    }

    /// A loop needs more values than two registers can hold, and `v0` is
    /// created before the loop and read only after it.
    ///
    /// From the loop's head on, `v0` is kept in memory. The loop's own values
    /// therefore get both registers, and nothing is reloaded on each
    /// iteration.
    #[test]
    fn what_a_loop_never_reads_waits_in_memory_from_its_head() {
        let (liveness, _, states) = allocate_recording(&loop_past()).unwrap();
        let head = liveness.blocks[1].entry;
        assert!(matches!(
            states.location(&liveness, head, VReg::at(0)),
            Some(Location::Spill(_))
        ));
        assert!(matches!(
            states.location(&liveness, head, VReg::at(1)),
            Some(Location::Register(_))
        ));
    }

    /// Builds a loop whose exit, which reads `v0` and `v1`, is laid out
    /// before the loop.
    ///
    /// The code creates `v0` and `v1`, then has the exit, then the loop's
    /// head, which creates `v2` from `v1`. Last comes a block that runs the
    /// loop again while `v2` is true.
    fn exit_laid_out_first() -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 3;
        code.blocks = Pool::default();
        append(&mut code, &[], Some(VReg::at(1)));
        append(&mut code, &[], Some(VReg::at(0)));
        let into = |target| Terminator::Jump {
            target: BlockId::at(target),
            args: Range::EMPTY,
        };
        close(&mut code, 0, into(2));
        let out = code.order.len();
        append(&mut code, &[VReg::at(1), VReg::at(0)], None);
        close(&mut code, out, Terminator::Halt);
        let head = code.order.len();
        append(&mut code, &[VReg::at(1)], Some(VReg::at(2)));
        close(&mut code, head, into(3));
        let loop_back = Terminator::Branch {
            condition: VReg::at(2),
            allowed: RegSet(u64::MAX),
            then_target: BlockId::at(2),
            then_args: Range::EMPTY,
            else_target: BlockId::at(1),
            else_args: Range::EMPTY,
        };
        let end = code.order.len();
        close(&mut code, end, loop_back);
        code
    }

    /// A loop exit laid out before its loop is allocated after the block
    /// that leads to it.
    ///
    /// The exit starts with each value where that block ends with it, so
    /// exiting the loop moves nothing.
    #[test]
    fn a_way_out_laid_out_before_its_loop_starts_where_the_loop_leaves() {
        let code = exit_laid_out_first();
        let liveness = Liveness::build(&code).unwrap();
        let order = allocation_order(
            &liveness,
            &predecessors(&code, &liveness),
            &successor_lists(&code, &liveness),
            &code.rare,
        );
        assert_eq!(order, [0, 2, 3, 1]);
        let (_, allocation, _) = allocate_recording(&code).unwrap();
        let out = allocation
            .edge_moves
            .iter()
            .find(|edge| edge.target == BlockId::at(1))
            .expect("the way out");
        assert!(out.moves.is_empty(), "{:?}", out.moves);
    }

    /// Builds code that creates `v0` and `v1`, then branches on `v1`.
    ///
    /// One target is a rare arm, laid out first. The other is a frequently
    /// taken arm, laid out after the join where the two arms meet. The join
    /// reads `v0`. With [`Shape::Loop`], the join leads back to the branch.
    #[expect(clippy::too_many_lines, reason = "six blocks, built one at a time")]
    fn rare_arm_first(shape: Shape) -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 2;
        code.blocks = Pool::default();
        let jump = |target| Terminator::Jump {
            target: BlockId::at(target),
            args: Range::EMPTY,
        };
        append(&mut code, &[], Some(VReg::at(0)));
        append(&mut code, &[], Some(VReg::at(1)));
        close(&mut code, 0, jump(1));
        let branch = Terminator::Branch {
            condition: VReg::at(1),
            allowed: RegSet(u64::MAX),
            then_target: BlockId::at(2),
            then_args: Range::EMPTY,
            else_target: BlockId::at(4),
            else_args: Range::EMPTY,
        };
        let head = code.order.len();
        close(&mut code, head, branch);
        let rare = code.order.len();
        close(&mut code, rare, jump(3));
        let join = code.order.len();
        append(&mut code, &[VReg::at(0)], None);
        let back = Terminator::Branch {
            condition: VReg::at(1),
            allowed: RegSet(u64::MAX),
            then_target: BlockId::at(1),
            then_args: Range::EMPTY,
            else_target: BlockId::at(5),
            else_args: Range::EMPTY,
        };
        let exit = if shape == Shape::Loop { back } else { jump(5) };
        close(&mut code, join, exit);
        let often = code.order.len();
        close(&mut code, often, jump(3));
        let end = code.order.len();
        append(&mut code, &[VReg::at(0), VReg::at(1)], None);
        close(&mut code, end, Terminator::Halt);
        code.rare = vec![false, false, true, false, false, false];
        code
    }

    /// Whether the join of [`rare_arm_first`] leads back to the branch.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Shape {
        Straight,
        Loop,
    }

    /// A join whose only predecessor allocated so far runs rarely waits for
    /// its frequently taken predecessor, which is laid out after it.
    ///
    /// The join then starts with each value where that predecessor ends with
    /// it. This also happens inside a loop, where the join leads back round
    /// to that predecessor.
    #[test]
    fn a_join_waits_for_its_way_in_taken_often() {
        for shape in [Shape::Straight, Shape::Loop] {
            let code = rare_arm_first(shape);
            let liveness = Liveness::build(&code).unwrap();
            let order = allocation_order(
                &liveness,
                &predecessors(&code, &liveness),
                &successor_lists(&code, &liveness),
                &code.rare,
            );
            assert_eq!(order, [0, 1, 2, 4, 3, 5], "{shape:?}");
            let mut common = code.clone();
            common.rare = Vec::new();
            let liveness = Liveness::build(&common).unwrap();
            let order = allocation_order(
                &liveness,
                &predecessors(&common, &liveness),
                &successor_lists(&common, &liveness),
                &common.rare,
            );
            assert_eq!(order, [0, 1, 2, 3, 4, 5], "{shape:?}");
            allocate_recording(&code).unwrap();
        }
    }

    /// Builds a loop that goes back to its head from two arms, one of which
    /// reads `v0` before it goes back.
    ///
    /// `v0` is read again after the loop.
    fn back_from_two_arms() -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 2;
        code.blocks = Pool::default();
        append(&mut code, &[], Some(VReg::at(0)));
        append(&mut code, &[], Some(VReg::at(1)));
        let jump = |target| Terminator::Jump {
            target: BlockId::at(target),
            args: Range::EMPTY,
        };
        let branch = |then, other| Terminator::Branch {
            condition: VReg::at(1),
            allowed: RegSet(u64::MAX),
            then_target: BlockId::at(then),
            then_args: Range::EMPTY,
            else_target: BlockId::at(other),
            else_args: Range::EMPTY,
        };
        close(&mut code, 0, jump(1));
        let head = code.order.len();
        close(&mut code, head, branch(2, 3));
        let arm = code.order.len();
        append(&mut code, &[VReg::at(0)], None);
        close(&mut code, arm, jump(1));
        let other = code.order.len();
        close(&mut code, other, branch(1, 4));
        let after = code.order.len();
        append(&mut code, &[VReg::at(0)], None);
        close(&mut code, after, Terminator::Halt);
        code
    }

    /// Every path back to the same head closes the same loop.
    ///
    /// An arm that goes back is not an exit from the loop that the other arm
    /// closes, so what it reads is read within the loop.
    #[test]
    fn two_arms_going_back_to_one_head_close_one_loop() {
        let code = back_from_two_arms();
        let liveness = Liveness::build(&code).unwrap();
        let distances = Distances::new(&code, &liveness);
        let head = liveness.blocks[1].entry;
        let next = distances.next(&liveness, BlockId::at(1), head, VReg::at(0));
        assert!(next < distance::LOOP_EXIT_COST, "{next}");
    }

    /// `v0` is evicted from register A by `v1`, which is created there.
    ///
    /// Register B is free, but an instruction that `v0` is live across
    /// overwrites B before `v0` is read. So `v0` moves to memory once, rather
    /// than to B and then on again.
    #[test]
    fn what_is_put_out_waits_nowhere_it_would_be_put_out_again() {
        let mut code = defines_then_reads(1, &[]);
        code.values = 2;
        code.blocks = Pool::default();
        append(&mut code, &[], Some(VReg::at(1)));
        let fixed = code.specs.len() - 1;
        code.specs[fixed].constraint = Constraint::Fixed(Two::A);
        append(&mut code, &[], None);
        let clobbering = code.order[code.order.len() - 1];
        code.instructions[clobbering].clobbers = RegSet::of(&[Two::B]);
        append(&mut code, &[VReg::at(0), VReg::at(1)], None);
        close(&mut code, 0, Terminator::Halt);
        let (liveness, _, states) = allocate_recording(&code).unwrap();
        // Look only up to the instruction that overwrites B. After it, `v0`
        // is read in B.
        let overwritten = liveness.blocks[0].instructions[2].late.index();
        let in_b = (0..=overwritten).any(|at| {
            states.location(&liveness, Point(u32::try_from(at).unwrap()), VReg::at(0))
                == Some(Location::Register(Two::B))
        });
        assert!(!in_b);
    }

    /// `v1` is created from `v0` by an instruction that overwrites its
    /// operand, and `v0` is read again afterwards.
    ///
    /// The instruction overwrites a copy of `v0` in the register that was
    /// left free, and `v0` itself never moves.
    #[test]
    fn what_outlives_an_instruction_overwriting_it_stays_where_it_is() {
        let mut code = defines_then_reads(1, &[]);
        code.values = 2;
        code.blocks = Pool::default();
        append(&mut code, &[VReg::at(0)], Some(VReg::at(1)));
        let tied = code.specs.len() - 1;
        code.specs[tied].constraint = Constraint::Tied(0);
        append(&mut code, &[VReg::at(0)], None);
        append(&mut code, &[VReg::at(1)], None);
        close(&mut code, 0, Terminator::Halt);
        let (_, allocation, _) = allocate_recording(&code).unwrap();
        assert!(
            allocation
                .transitions
                .iter()
                .all(|transition| transition.value != VReg::at(0)),
            "{:?}",
            allocation.transitions
        );
    }
}
