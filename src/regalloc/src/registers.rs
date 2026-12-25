//! Register allocation for a machine with a file of registers.
//!
//! A target passes its code as [`Code`]. Register requirements are sets,
//! which can describe banks, so this module does not need to know
//! target-specific register classes, aliases, encodings or ABI rules.
//!
//! When the registers run out, the value whose next read is furthest ahead,
//! counting loops, goes to memory. A block starts with its values where an
//! already allocated predecessor left them, so an edge moves only what
//! changed.

#[cfg(test)]
mod banks_tests;
mod called;
mod distance;
mod preferences;
#[cfg(test)]
mod random_tests;
mod slots;
mod spills;
mod written;

use called::Called;
use distance::Distances;
use preferences::{Banks, preferred_banks};

use super::parallel_copy::{
    self, Copy as ParallelCopy, CopySource, Move as CopyMove, Place, TransitionCost,
};
use super::{FrameOrder, FrameSlot, FunctionId, RegSet, Register};
use barb::index::{Pool, Range, index};

index!(pub VReg, BlockId, InstId);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constraint<R> {
    Any,
    Fixed(R),
    /// Only the first position is supported.
    Tied(u8),
    /// The second operand of a commutative instruction whose first is tied
    /// to its result. The allocator ties this one instead where it is read
    /// for the last time and the first is read again, so the result is
    /// written over the operand that dies rather than over a copy of the
    /// one that lives on. Otherwise it is [`Constraint::Any`].
    Commutes,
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
    /// This set is independent of fixed and tied location constraints.
    pub allowed: RegSet,
}

/// `specs` lists the result first, if there is one, and then each operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inst {
    pub operands: Range,
    pub result: Option<VReg>,
    pub specs: Range,
    pub scratch: RegSet,
    /// Registers overwritten by the instruction, including caller-saved registers for calls.
    pub clobbers: RegSet,
    /// The function it calls, whose own allocation says which of `clobbers`
    /// it writes.
    pub calls: Option<FunctionId>,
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
    /// `registers` names one register for each of `values`, at the same
    /// position. A function the block `becomes` is entered in place of
    /// returning, with `values` as its arguments, once the frame is closed.
    Return {
        values: Range,
        registers: &'static [R],
        becomes: Option<FunctionId>,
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

#[derive(Clone, Debug)]
pub struct Code<R: 'static> {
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
    pub registers: Vec<R>,
    /// It must lie outside `registers`. The target's lowering must transfer a
    /// complete scalar bit pattern between any allocatable register, this
    /// scratch register, and a frame slot.
    pub copy_scratch: Option<R>,
    /// Blocks to allocate later, including direct calls even on targets
    /// where calls overwrite at most half the registers.
    pub deferred: Vec<bool>,
    /// This list is indexed by block and read at loop heads. A block past
    /// its end heads a loop expected to run few rounds.
    pub rounds: Vec<Rounds>,
}

/// How many rounds a loop is expected to run each time it is entered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rounds {
    Few,
    Many,
}

impl<R: Register> Code<R> {
    /// Returns where a cycle among `copies` is broken.
    #[must_use]
    pub fn temporary(&self, copies: &[ParallelCopy<R>]) -> Place<R> {
        parallel_copy::temporary(copies, self.copy_scratch)
    }

    /// The positions count the result first.
    #[must_use]
    pub fn spec(&self, inst: &Inst, at: usize) -> Option<OperandSpec<R>> {
        self.specs[inst.specs.range()].get(at).copied()
    }
}

/// Returns the allocation and the points at which it was computed.
///
/// # Errors
///
/// Returns an error when the registers run out or the result is not valid.
pub fn allocate<R: Register>(code: &Code<R>) -> Result<(Liveness, Allocation<R>), String> {
    let Recorded {
        liveness,
        allocation,
        states: _states,
    } = allocate_recording(code)?;
    Ok((liveness, allocation))
}

struct Recorded<R> {
    liveness: Liveness,
    allocation: Allocation<R>,
    states: States<R>,
}

struct PlacedAllocation<R> {
    allocation: Allocation<R>,
    states: States<R>,
}

fn allocate_recording<R: Register>(code: &Code<R>) -> Result<Recorded<R>, String> {
    verify_register_sets(code)?;
    let flow = Flow::new(code);
    let liveness = Liveness::build(code, &flow)?;
    let banks = preferred_banks(code);
    let PlacedAllocation { allocation, states } =
        Allocator::new(code, &liveness, &banks, &flow)?.run(flow)?;
    allocation.verify(code, &liveness)?;
    Ok(Recorded {
        liveness,
        allocation,
        states,
    })
}

/// See [`Allocator::entry_location`].
const ENTRY_RELOAD_DISTANCE: u32 = 64;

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

/// A write of a value to its slot, where the value is produced or on entry
/// to a block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Store<R> {
    pub at: Point,
    pub value: VReg,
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
    /// Where each operand is read, indexed as in [`Code::operands`].
    pub operands: Vec<Location<R>>,
    /// Where each operand is just before its instruction, indexed as in
    /// [`Code::operands`]. A terminator's operand is where it is read.
    pub sources: Vec<Location<R>>,
    pub results: Vec<Option<Location<R>>>,
    /// Where each block parameter is on entry, indexed as in
    /// [`Code::block_params`].
    pub params: Vec<Location<R>>,
    pub conditions: Vec<Option<Location<R>>>,
    /// The transitions are ordered by point.
    pub transitions: Vec<Transition<R>>,
    pub edge_moves: Vec<EdgeMoves<R>>,
    pub edge_cost: TransitionCost,
    pub edges: u32,
    pub spill_slots: Vec<u32>,
    /// The stores are ordered by point. A value never changes, so its slot
    /// contains it from then on. Every other value is written where it goes
    /// into memory, and only where no path there has written it already.
    pub stores: Vec<Store<R>>,
    /// How often each function's slots are read and written, most first,
    /// as numbered from slot one.
    slot_uses: Vec<Vec<u32>>,
    occupancy: Vec<Occupancy>,
    index: Index,
}

#[derive(Clone, Copy, Debug, Default)]
struct Occupancy {
    occupied: RegSet,
    spilled: bool,
}

/// A lookup for one value or point searches only its own entries. Each list
/// contains where each point's run starts, followed by where the last ends.
#[derive(Debug, Default)]
struct Index {
    transitions: Vec<u32>,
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

fn span(start: u32, end: u32) -> std::ops::Range<usize> {
    usize::try_from(start).expect("u32 fits usize")..usize::try_from(end).expect("u32 fits usize")
}

fn run_of(starts: &[u32], at: usize) -> std::ops::Range<usize> {
    span(starts[at], starts[at + 1])
}

/// `items` must be ordered by key.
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

impl BlockPoints {
    fn points(&self) -> std::ops::Range<usize> {
        self.entry.index()..self.terminator.index() + 1
    }
}

/// Liveness never crosses functions, so each is solved over its own values.
///
/// A point stores only its live values, so the cost does not depend on every
/// value at every point.
#[derive(Debug)]
pub struct Liveness {
    live: Vec<VReg>,
    at: Vec<LiveSpan>,
    point_blocks: Vec<BlockId>,
    pub blocks: Vec<BlockPoints>,
}

#[derive(Clone, Copy, Debug, Default)]
struct LiveSpan {
    start: u32,
    end: u32,
}

/// The values are in ascending order.
#[derive(Clone, Copy, Debug)]
struct LiveSet<'a>(&'a [VReg]);

impl LiveSet<'_> {
    fn iter(&self) -> impl Iterator<Item = VReg> + '_ {
        self.0.iter().copied()
    }

    fn contains(&self, value: VReg) -> bool {
        self.0.binary_search(&value).is_ok()
    }

    fn position(&self, value: VReg) -> Option<usize> {
        self.0.binary_search(&value).ok()
    }

    const fn len(&self) -> usize {
        self.0.len()
    }
}

/// The backward walk often crosses a point without changing the live
/// values. Such points share one slice, already in program value order.
#[derive(Default)]
struct LiveValues {
    values: Vec<VReg>,
    saved: Option<LiveSpan>,
}

impl LiveValues {
    fn start(&mut self, values: impl Iterator<Item = VReg>) {
        self.values.clear();
        self.values.extend(values);
        self.saved = None;
    }

    fn insert(&mut self, value: VReg) -> usize {
        match self.values.binary_search(&value) {
            Ok(at) => at,
            Err(at) => {
                self.values.insert(at, value);
                self.saved = None;
                at
            }
        }
    }

    fn save(&mut self, entries: &mut Vec<VReg>) -> LiveSpan {
        *self.saved.get_or_insert_with(|| {
            let start = u32::try_from(entries.len()).expect("fewer than 4G live entries");
            entries.extend_from_slice(&self.values);
            let end = u32::try_from(entries.len()).expect("fewer than 4G live entries");
            LiveSpan { start, end }
        })
    }

    fn define(&mut self, result: Option<VReg>, entries: &mut Vec<VReg>) -> LiveSpan {
        let Some(result) = result else {
            return self.save(entries);
        };
        let at = self.insert(result);
        let late = self.save(entries);
        self.values.remove(at);
        // Without its greatest value, a slice is the start of the one saved.
        self.saved = (at == self.values.len()).then(|| LiveSpan {
            end: late.end - 1,
            ..late
        });
        late
    }
}

/// Edges need both block boundaries. The verifier also inspects every
/// instruction. Snapshots are appended in allocation order, one block at a time.
struct States<R> {
    locations: Vec<Location<R>>,
    starts: Vec<Option<u32>>,
}

impl<R: Copy> States<R> {
    #[cfg(test)]
    fn location(&self, liveness: &Liveness, point: Point, value: VReg) -> Option<Location<R>> {
        self.at(liveness, point.index())?.location(value)
    }

    fn new(liveness: &Liveness) -> Self {
        // Release builds save placements only at block boundaries.
        let slots = liveness
            .blocks
            .iter()
            .map(|block| liveness.live(block.entry).len() + liveness.live(block.terminator).len())
            .sum();
        Self {
            locations: Vec::with_capacity(slots),
            starts: vec![None; liveness.points()],
        }
    }

    fn at<'a>(&'a self, liveness: &'a Liveness, at: usize) -> Option<PointState<'a, R>> {
        let start = usize::try_from(self.starts[at]?).expect("u32 fits usize");
        let live = liveness.live_at(at);
        Some(PointState {
            live,
            locations: &self.locations[start..start + live.len()],
        })
    }
}

#[derive(Clone, Copy, Debug)]
struct PointState<'a, R> {
    live: LiveSet<'a>,
    locations: &'a [Location<R>],
}

impl<R: Copy> PointState<'_, R> {
    fn location(&self, value: VReg) -> Option<Location<R>> {
        Some(self.locations[self.live.position(value)?])
    }

    /// Iterates in ascending order of value.
    fn values(&self) -> impl Iterator<Item = (VReg, Location<R>)> + '_ {
        self.live.iter().zip(self.locations.iter().copied())
    }
}

/// Looks up values in ascending order, each lookup going on from the last.
/// What enters a block is most of what leaves the block before it, so one
/// walk of both is less work than a search for each value.
#[derive(Clone, Copy, Debug)]
struct InOrder<'a, R> {
    state: PointState<'a, R>,
    at: usize,
}

impl<'a, R: Copy> InOrder<'a, R> {
    const fn of(state: PointState<'a, R>) -> Self {
        Self { state, at: 0 }
    }

    fn location(&mut self, value: VReg) -> Option<Location<R>> {
        let PointState {
            live: LiveSet(live),
            locations,
        } = self.state;
        while live.get(self.at).is_some_and(|&passed| passed < value) {
            self.at += 1;
        }
        (live.get(self.at) == Some(&value)).then(|| locations[self.at])
    }
}

impl Liveness {
    fn live(&self, point: Point) -> LiveSet<'_> {
        self.live_at(point.index())
    }

    fn live_at(&self, at: usize) -> LiveSet<'_> {
        let LiveSpan { start, end } = self.at[at];
        LiveSet(&self.live[span(start, end)])
    }

    const fn points(&self) -> usize {
        self.at.len()
    }

    /// # Panics
    ///
    /// Panics if `point` is past every block.
    #[must_use]
    pub fn block_at(&self, point: Point) -> BlockId {
        self.point_blocks[point.index()]
    }

    fn build<R: Register>(code: &Code<R>, flow: &Flow) -> Result<Self, String> {
        let NumberedPoints { blocks, points } = number_points(code)?;
        // Each block occupies a consecutive run of points, in block order.
        let mut point_blocks = Vec::with_capacity(points);
        for layout in &blocks {
            point_blocks.resize(layout.terminator.index() + 1, layout.block);
        }
        let mut liveness = Self {
            live: Vec::new(),
            at: vec![LiveSpan::default(); points],
            point_blocks,
            blocks,
        };
        let live_out = flow.live_out(code);
        let mut live = LiveValues::default();
        for (layout, values) in liveness.blocks.iter().zip(live_out) {
            let block = code.blocks[layout.block];
            live.start(values.into_iter());
            visit_terminator_values(code, block.terminator, |value| {
                live.insert(value);
            });
            liveness.at[layout.terminator.index()] = live.save(&mut liveness.live);
            for points in layout.instructions.iter().rev() {
                let inst = code.instructions[points.instruction];
                liveness.at[points.late.index()] = live.define(inst.result, &mut liveness.live);
                for &operand in &code.operands[inst.operands.range()] {
                    live.insert(operand);
                }
                liveness.at[points.early.index()] = live.save(&mut liveness.live);
            }
            for &param in &code.block_params[block.params.range()] {
                live.insert(param);
            }
            liveness.at[layout.entry.index()] = live.save(&mut liveness.live);
        }
        Ok(liveness)
    }
}

struct NumberedPoints {
    blocks: Vec<BlockPoints>,
    points: usize,
}

fn number_points<R: Register>(code: &Code<R>) -> Result<NumberedPoints, String> {
    let mut seen = vec![false; code.instructions.len()];
    let mut cursor = 0;
    let mut blocks = Vec::with_capacity(code.blocks.len());
    for (id, block) in code.blocks.iter_enumerated() {
        let entry = Point::at(cursor)?;
        cursor += 1;
        let mut instructions = Vec::with_capacity(block.instructions.len());
        for &instruction in &code.order[block.instructions.range()] {
            seen[instruction.index()] = true;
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
    if let Some(at) = seen.iter().position(|&present| !present) {
        return Err(format!("instruction i{at} belongs to no block"));
    }
    Ok(NumberedPoints {
        blocks,
        points: cursor,
    })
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

/// Locations between consecutive points. Only a move of an existing
/// value can cause a transition.
struct Placement<R> {
    locations: Vec<Option<Location<R>>>,
    occupants: [Option<VReg>; 64],
    occupied: RegSet,
    changes: Vec<(VReg, Location<R>)>,
    /// The parameter each register holds as the function starts.
    arrived: [Option<VReg>; 64],
    /// The registers that have held anything else since.
    written: RegSet,
}

impl<R: Register> Placement<R> {
    fn new(values: usize) -> Self {
        Self {
            locations: vec![None; values],
            occupants: [None; 64],
            occupied: RegSet::EMPTY,
            changes: Vec::new(),
            arrived: [None; 64],
            written: RegSet::EMPTY,
        }
    }

    fn get(&self, value: VReg) -> Option<Location<R>> {
        self.locations[value.index()]
    }

    fn remove(&mut self, value: VReg) {
        if let Some(Location::Register(reg)) = self.locations[value.index()].take() {
            self.occupants[usize::from(reg.number())] = None;
            self.occupied.0 &= !RegSet::of(&[reg]).0;
        }
    }

    /// The register's previous occupant must already have left `location`.
    fn set(&mut self, value: VReg, location: Location<R>) {
        if let Some(from) = self.get(value) {
            if from == location {
                return;
            }
            self.changes.push((value, from));
            self.remove(value);
        }
        if let Location::Register(reg) = location {
            debug_assert!(self.occupant(reg).is_none());
            let at = usize::from(reg.number());
            self.occupants[at] = Some(value);
            self.occupied.0 |= RegSet::of(&[reg]).0;
            if self.arrived[at] != Some(value) {
                self.written.0 |= RegSet::of(&[reg]).0;
            }
        }
        self.locations[value.index()] = Some(location);
    }

    fn occupant(&self, reg: R) -> Option<VReg> {
        self.occupants[usize::from(reg.number())]
    }

    fn transitions(&mut self, at: Point, out: &mut Vec<Transition<R>>) {
        // A value may move several times while satisfying constraints.
        // Keep its first source and its final destination, in value order.
        self.changes.sort_by_key(|&(value, _)| value);
        self.changes.dedup_by_key(|(value, _)| *value);
        for (value, from) in self.changes.drain(..) {
            let to = self.locations[value.index()].expect("a moved value is live");
            if from != to {
                out.push(Transition {
                    value,
                    at,
                    from,
                    to,
                });
            }
        }
    }
}

struct Placed<R> {
    operands: Vec<Location<R>>,
    sources: Vec<Location<R>>,
    results: Vec<Option<Location<R>>>,
    params: Vec<Location<R>>,
    conditions: Vec<Option<Location<R>>>,
}

impl<R: Register> Placed<R> {
    fn new(code: &Code<R>) -> Self {
        let unset = Location::Spill(SpillSlot(0));
        Self {
            operands: vec![unset; code.operands.len()],
            sources: vec![unset; code.operands.len()],
            results: vec![None; code.instructions.len()],
            params: vec![unset; code.block_params.len()],
            conditions: vec![None; code.blocks.len()],
        }
    }
}

struct OperandScratch<R> {
    assigned: Vec<Option<Location<R>>>,
    protected: Vec<VReg>,
}

#[derive(Clone, Default)]
struct SpillFrame {
    /// In original slot order, starting at one. Zero breaks copy cycles.
    values: Vec<VReg>,
    /// Only these incoming operands can change when slots are renumbered.
    sources: Vec<usize>,
    /// One entry per frame read or write, including cycle saves.
    accesses: Vec<FrameSlot>,
}

impl SpillFrame {
    const fn slots(&self) -> usize {
        self.values.len() + 1
    }
}

struct Allocator<'a, R: 'static> {
    code: &'a Code<R>,
    liveness: &'a Liveness,
    states: States<R>,
    placement: Placement<R>,
    /// A value has one only when every fixed use of it agrees on one
    /// register.
    preferred: Vec<Option<R>>,
    /// Definitions bound each value's bank, and uses that agree narrow it. A
    /// use can still request another bank.
    homes: &'a [RegSet],
    uses: &'a [RegSet],
    /// Those that every read within the loop being entered takes.
    loop_uses: Vec<RegSet>,
    passed_to: Vec<Vec<PassedAs>>,
    loop_heads: Vec<bool>,
    placed: Placed<R>,
    transitions: Vec<Transition<R>>,
    occupancy: Vec<Occupancy>,
    edge_moves: Vec<EdgeMoves<R>>,
    edge_cost: TransitionCost,
    edges: u32,
    value_spills: Vec<Option<SpillSlot>>,
    owner: FunctionId,
    /// Slots are numbered within a function, so its frame contains only the
    /// values it spills.
    frames: Vec<SpillFrame>,
    busy: RegSet,
    /// A register outside a value's set can hold the value without a move.
    /// Known once its function is entered.
    hazards: Vec<RegSet>,
    called: Called,
    distances: Distances,
    now: Position,
    pressure: Vec<usize>,
    heavy: Vec<bool>,
    /// Every entry is zero between loops.
    value_banks: Vec<u64>,
    /// The fewest registers that any value may be kept in.
    narrowest: usize,
}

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

#[derive(Clone, Copy, Debug)]
struct Destinations<R> {
    loop_head: Option<R>,
    first: Option<R>,
}

#[derive(Clone, Copy, Debug)]
struct Predecessor {
    from: BlockId,
    args: Range,
}

#[derive(Clone, Copy, Debug)]
struct Incoming<'a, R> {
    state: PointState<'a, R>,
    /// Where each value live into the block is, asked in order.
    leaving: InOrder<'a, R>,
    args: Range,
    heavy: bool,
}

#[derive(Clone, Copy, Debug)]
struct BankPressure {
    bank: RegSet,
    most: usize,
}

#[derive(PartialEq, Eq)]
struct FixedRead<R> {
    value: VReg,
    register: R,
}

struct LoopClobbers<R> {
    disturbed: RegSet,
    fixed_reads: Vec<FixedRead<R>>,
}

fn narrowest(homes: &[RegSet], registers: RegSet) -> usize {
    let room = |home: &RegSet| (home.0 & registers.0).count_ones();
    let fewest = homes.iter().map(room).min().unwrap_or(0);
    usize::try_from(fewest).expect("a count of registers")
}

struct UsedBanks {
    pressures: Vec<BankPressure>,
    seen: Vec<VReg>,
}

struct EntryLocation<R> {
    value: VReg,
    location: Location<R>,
}

impl<'a, R: Register> Allocator<'a, R> {
    fn new(
        code: &'a Code<R>,
        liveness: &'a Liveness,
        banks: &'a Banks,
        flow: &Flow,
    ) -> Result<Self, String> {
        if code.values > usize::try_from(u32::MAX).expect("u32 fits usize") {
            return Err("selected allocation has over 4G values".to_owned());
        }
        let preferences = preferences::Preferences::new(code);
        Ok(Self {
            code,
            liveness,
            states: States::new(liveness),
            placement: Placement::new(code.values),
            preferred: preferences.registers,
            homes: &banks.homes,
            uses: &banks.uses,
            loop_uses: vec![RegSet::EMPTY; code.values],
            passed_to: preferences.passed,
            loop_heads: distance::loop_heads(code, &flow.traversal),
            placed: Placed::new(code),
            transitions: Vec::new(),
            occupancy: vec![Occupancy::default(); liveness.points()],
            edge_moves: Vec::new(),
            edge_cost: TransitionCost::default(),
            edges: 0,
            value_spills: vec![None; code.values],
            // Set as each block is allocated.
            owner: FunctionId::at(0),
            frames: vec![SpillFrame::default(); function_count(code)],
            busy: RegSet::EMPTY,
            hazards: vec![RegSet::EMPTY; code.values],
            called: Called::new(code),
            distances: Distances::new(code, liveness, flow),
            now: Position::START,
            pressure: pressures(liveness),
            heavy: heavy_blocks(code),
            value_banks: vec![0; code.values],
            narrowest: narrowest(&banks.homes, RegSet::of(&code.registers)),
        })
    }

    fn run(mut self, flow: Flow) -> Result<PlacedAllocation<R>, String> {
        self.allocate_blocks(&flow)?;
        let spills = self.place_spills(&flow);
        drop(flow);
        self.share_slots();
        self.plan_edges(&spills)?;
        // The allocation's own `verify` checks what leaves; this checks every point.
        if cfg!(debug_assertions) {
            self.verify_states()?;
        }
        let mut stores = self.stores(&spills)?;
        let slot_uses = self.order_slots(&mut stores);
        self.place_boundaries()?;
        let spill_slots = self.frame_sizes(&stores)?;
        let mut allocation = Allocation {
            index: Index::default(),
            operands: self.placed.operands,
            sources: self.placed.sources,
            results: self.placed.results,
            params: self.placed.params,
            conditions: self.placed.conditions,
            transitions: self.transitions,
            occupancy: self.occupancy,
            edge_moves: self.edge_moves,
            edge_cost: self.edge_cost,
            edges: self.edges,
            spill_slots,
            stores,
            slot_uses,
        };
        allocation.index = Index::new(&allocation, self.liveness.points());
        Ok(PlacedAllocation {
            allocation,
            states: self.states,
        })
    }

    fn frame_sizes(&self, stores: &[Store<R>]) -> Result<Vec<u32>, String> {
        let mut spill_slots = function_spill_slots(
            self.code,
            self.liveness,
            &self.states,
            &self.transitions,
            &self.frames,
            &self.edge_moves,
        )?;
        widen_for_stores(self.code, self.liveness, stores, &mut spill_slots)?;
        Ok(spill_slots)
    }

    fn allocate_blocks(&mut self, flow: &Flow) -> Result<(), String> {
        let mut scratch = OperandScratch {
            assigned: Vec::new(),
            protected: Vec::new(),
        };
        let mut order = allocation_order(self.liveness, flow, &self.heavy);
        let owner = |at: usize| self.code.blocks[self.liveness.blocks[at].block].owner;
        self.called.callees_first(self.code, &mut order, owner);
        let mut entered = None;
        for at in order {
            let layout = &self.liveness.blocks[at];
            self.owner = self.code.blocks[layout.block].owner;
            if entered != Some(self.owner) {
                if let Some(finished) = entered.replace(self.owner) {
                    self.called
                        .finish(self.code, finished, self.placement.written);
                }
                self.enter_function();
            }
            self.allocate_block(layout, &flow.incoming[layout.block.index()], &mut scratch)?;
        }
        // A deferred block is allocated out of order, and each block's moves
        // are recorded as it is allocated.
        if !self
            .transitions
            .is_sorted_by_key(|transition| transition.at.0)
        {
            self.transitions.sort_by_key(|transition| transition.at.0);
        }
        Ok(())
    }

    fn allocate_block(
        &mut self,
        layout: &BlockPoints,
        predecessors: &[Predecessor],
        scratch: &mut OperandScratch<R>,
    ) -> Result<(), String> {
        self.distances.enter(self.code, self.liveness, layout);
        self.inherit(layout, predecessors);
        self.spill_across_loop(layout, predecessors)?;
        // A join is entered as often as what follows it, so a value moved
        // there saves nothing and is often wanted back where it was.
        if self.loop_heads[layout.block.index()] {
            self.settle_for_loop(layout, predecessors)?;
        }
        self.load_for_loop(layout, predecessors);
        self.allocate_entry(layout)?;
        let block = self.code.blocks[layout.block];
        self.expire(&self.code.block_params[block.params.range()]);
        for points in &layout.instructions {
            self.allocate_instruction(layout.block, points, scratch)?;
        }
        self.allocate_terminator(layout)?;
        self.distances.clear(self.liveness, layout.terminator);
        for value in self.liveness.live(layout.terminator).iter() {
            self.placement.remove(value);
        }
        Ok(())
    }

    fn enter_function(&mut self) {
        self.called.enter(self.code, self.owner);
        preferences::find_hazards(
            self.code,
            self.liveness,
            &self.called,
            self.owner,
            &mut self.hazards,
        );
        self.placement.written = RegSet::EMPTY;
        self.placement.arrived = [None; 64];
        let entries = (self.code.functions.iter()).filter(|function| function.source == self.owner);
        for function in entries {
            let params = self.code.blocks[function.entry].params.range();
            let specs = &self.code.block_param_specs[params.clone()];
            for (&param, spec) in self.code.block_params[params].iter().zip(specs) {
                if let Constraint::Fixed(reg) = spec.constraint {
                    self.placement.arrived[usize::from(reg.number())] = Some(param);
                }
            }
        }
    }

    fn is_heavy(&self, block: BlockId) -> bool {
        self.heavy[block.index()]
    }

    fn stores(&self, spills: &spills::Spills) -> Result<Vec<Store<R>>, String> {
        let mut stores = Vec::new();
        let mut record_store = |point: Point, value: VReg, location| {
            if let Some(slot) = self.value_spills[value.index()]
                && let Some(Location::Register(reg)) = location
            {
                stores.push(Store {
                    at: point,
                    value,
                    register: reg,
                    slot,
                });
            }
        };
        for layout in &self.liveness.blocks {
            let block = self.code.blocks[layout.block];
            let params = self.code.block_params[block.params.range()].iter();
            for &value in params
                .filter(|param| spills.at_definition[param.index()])
                .chain(&spills.at_entry[layout.block.index()])
            {
                record_store(layout.entry, value, self.location(layout.entry, value).ok());
            }
            for points in &layout.instructions {
                if let Some(result) = self.code.instructions[points.instruction].result
                    && spills.at_definition[result.index()]
                {
                    record_store(
                        points.late,
                        result,
                        self.placed.results[points.instruction.index()],
                    );
                }
            }
        }
        stores.sort_by_key(|store| store.at.0);
        if cfg!(debug_assertions) {
            self.verify_slots_written(&stores)?;
        }
        Ok(stores)
    }

    /// A block started from scratch would make every edge into it move
    /// everything back.
    fn inherit(&mut self, layout: &BlockPoints, predecessors: &[Predecessor]) {
        for EntryLocation { value, location } in self.predecessor_locations(layout, predecessors) {
            let free = match location {
                Location::Register(reg) => self.placement.occupant(reg).is_none(),
                Location::Spill(_) => true,
            };
            if free && self.placement.get(value).is_none() {
                self.placement.set(value, location);
            }
        }
    }

    /// Spills at the head of a loop as Braun and Hack do. Registers are
    /// counted bank by bank: counting the whole file would leave the loop to
    /// spill on every iteration and the back edge to reload.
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
                    std::cmp::Reverse(self.distances.next(layout.entry, value))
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

    fn pressures(
        &mut self,
        candidates: &[VReg],
        layout: &BlockPoints,
        last: usize,
    ) -> Vec<BankPressure> {
        match self.one_bank(candidates, layout) {
            Some(bank) => {
                // A value in memory, from any bank, provides its own room,
                // because it is counted among everything live, unless the loop
                // reads it and so needs a register for it there.
                let elsewhere = self
                    .liveness
                    .live(layout.entry)
                    .iter()
                    .filter(|&value| matches!(self.placement.get(value), Some(Location::Spill(_))))
                    .filter(|&value| !self.takes_room_in(value, bank))
                    .filter(|&value| self.is_unread_in_loop(layout, value))
                    .count();
                vec![BankPressure {
                    bank,
                    most: self.most_live(layout, last).saturating_sub(elsewhere),
                }]
            }
            None => self.loop_pressures(layout, last),
        }
    }

    fn can_run_short(&self, last: usize, layout: &BlockPoints) -> bool {
        let narrowest = self
            .liveness
            .live(layout.entry)
            .iter()
            .map(|value| self.registers_for(value))
            .min();
        narrowest.is_some_and(|room| self.most_live(layout, last) > room)
    }

    fn most_live(&self, layout: &BlockPoints, last: usize) -> usize {
        self.pressure[layout.block.index()..=last]
            .iter()
            .copied()
            .max()
            .unwrap_or(0)
    }

    /// Counting everything live as taking room in this bank is close enough,
    /// and much cheaper than counting bank by bank.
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
            .filter(|&value| self.is_unread_in_loop(layout, value))
            .count();
        most.saturating_sub(room + spilled)
    }

    /// A value in memory is reloaded into a register of `bank` only when it
    /// can go nowhere else.
    fn takes_room_in(&self, value: VReg, bank: RegSet) -> bool {
        let home = self.homes[value.index()].0;
        match self.placement.get(value) {
            Some(Location::Register(reg)) => bank.contains(reg),
            Some(Location::Spill(_)) => home & !bank.0 == 0,
            None => home & bank.0 != 0,
        }
    }

    /// A loop expected to run many rounds loads on entry what it reads soon,
    /// rather than on every round. Loading for a loop that runs about once
    /// saves nothing, and the registers taken move what follows the loop.
    fn load_for_loop(&mut self, layout: &BlockPoints, predecessors: &[Predecessor]) {
        if self.code.rounds.get(layout.block.index()) != Some(&Rounds::Many) {
            return;
        }
        let Some(last) = self.loop_end(predecessors) else {
            return;
        };
        let next = |value| self.distances.next(layout.entry, value);
        let mut read: Vec<_> = self
            .liveness
            .live(layout.entry)
            .iter()
            .filter(|&value| matches!(self.placement.get(value), Some(Location::Spill(_))))
            .filter(|&value| next(value) < ENTRY_RELOAD_DISTANCE)
            .collect();
        if read.is_empty() {
            return;
        }
        read.sort_by_cached_key(|&value| next(value));
        let disturbed = self.disturbed_in_loop(layout, last).disturbed;
        for value in read {
            let reserved = RegSet(!self.homes[value.index()].0 | disturbed.0);
            if let Some(free) = self.free_register(reserved) {
                self.placement.set(value, Location::Register(free));
            }
        }
    }

    /// The move happens once, on entry, instead of out of the way and back on
    /// every iteration. With no register to move to, a value the loop never
    /// reads goes to memory.
    fn settle_for_loop(
        &mut self,
        layout: &BlockPoints,
        predecessors: &[Predecessor],
    ) -> Result<(), String> {
        let Some(last) = self.loop_end(predecessors) else {
            return Ok(());
        };
        let LoopClobbers {
            disturbed,
            fixed_reads,
        } = self.disturbed_in_loop(layout, last);
        let crossing = self.crossing_in_loop(layout);
        if !crossing.is_empty() {
            self.find_loop_uses(layout, last, &crossing);
        }
        for value in self.liveness.live(layout.entry).iter() {
            let Some(Location::Register(current)) = self.placement.get(value) else {
                continue;
            };
            if crossing.contains(&value)
                && let uses = self.loop_uses[value.index()]
                && !uses.contains(current)
                && let Some(free) = self.free_register(RegSet(!uses.0 | disturbed.0))
            {
                self.placement.set(value, Location::Register(free));
                continue;
            }
            if !disturbed.contains(current)
                || fixed_reads.contains(&FixedRead {
                    value,
                    register: current,
                })
            {
                continue;
            }
            let reserved = RegSet(!self.homes[value.index()].0 | disturbed.0);
            if let Some(free) = self.free_register(reserved) {
                self.placement.set(value, Location::Register(free));
            } else if self.is_unread_in_loop(layout, value) {
                let slot = self.spill(value)?;
                self.placement.set(value, slot);
            }
        }
        Ok(())
    }

    /// The values that the loop `layout` heads reads, if at all in a
    /// register, where they are not kept: they may cross over every round.
    /// A parameter crosses over on the edges instead.
    fn crossing_in_loop(&self, layout: &BlockPoints) -> Vec<VReg> {
        let params = self.code.blocks[layout.block].params;
        let params = &self.code.block_params[params.range()];
        (self.liveness.live(layout.entry).iter())
            .filter(|value| !params.contains(value))
            .filter(|&value| match self.placement.get(value) {
                Some(Location::Register(reg)) => !self.uses[value.index()].contains(reg),
                _ => false,
            })
            .filter(|&value| !self.is_unread_in_loop(layout, value))
            .collect()
    }

    /// A predecessor that is not yet allocated branches back to the head, or
    /// is an arm laid out after a join that is allocated first.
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

    fn disturbed_in_loop(&self, layout: &BlockPoints, last: usize) -> LoopClobbers<R> {
        let mut disturbed = RegSet::EMPTY;
        let mut fixed_reads = Vec::new();
        for id in self.instructions_in_loop(layout, last) {
            let inst = self.code.instructions[id];
            let clobbers = self.called.clobbers(id);
            disturbed = disturbed.union(clobbers).union(inst.scratch);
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
                    fixed_reads.push(FixedRead {
                        value: operand,
                        register: reg,
                    });
                }
            }
        }
        LoopClobbers {
            disturbed,
            fixed_reads,
        }
    }

    fn instructions_in_loop(
        &self,
        layout: &BlockPoints,
        last: usize,
    ) -> impl Iterator<Item = InstId> {
        // number_points emits blocks in BlockId order.
        let start = layout.block.index();
        debug_assert_eq!(self.liveness.blocks[start].block, layout.block);
        self.liveness.blocks[start..]
            .iter()
            .take_while(move |inner| inner.block.index() <= last)
            .flat_map(|inner| &inner.instructions)
            .map(|points| points.instruction)
    }

    /// Find the registers that every read of each of `values` in a loop takes.
    /// The entries of other values are left holding nothing of use.
    fn find_loop_uses(&mut self, layout: &BlockPoints, last: usize, values: &[VReg]) {
        let mut uses = std::mem::take(&mut self.loop_uses);
        for value in values {
            uses[value.index()] = self.uses[value.index()];
        }
        // Where reads disagree, those in the loop may not. An inner loop
        // settles its own, so each instruction is looked at once.
        let disagreed: Vec<_> = (values.iter().map(|value| value.index()))
            .filter(|&value| uses[value].0 == 0)
            .collect();
        let innermost = !self.loop_heads[layout.block.index() + 1..=last].contains(&true);
        if innermost && !disagreed.is_empty() {
            for value in disagreed {
                uses[value] = RegSet(!0);
            }
            for id in self.instructions_in_loop(layout, last) {
                let inst = &self.code.instructions[id];
                let specs = &self.code.specs[inst.specs.range()];
                let specs = &specs[usize::from(inst.result.is_some())..];
                let operands = &self.code.operands[inst.operands.range()];
                for (operand, spec) in operands.iter().zip(specs) {
                    uses[operand.index()].0 &= spec.allowed.0;
                }
            }
        }
        self.loop_uses = uses;
    }

    fn is_unread_in_loop(&self, layout: &BlockPoints, value: VReg) -> bool {
        self.distances.next(layout.entry, value) >= distance::LOOP_EXIT_COST
    }

    fn unread_in_loop(&self, layout: &BlockPoints) -> Vec<VReg> {
        let block = self.code.blocks[layout.block];
        let params = &self.code.block_params[block.params.range()];
        self.liveness
            .live(layout.entry)
            .iter()
            .filter(|value| !params.contains(value))
            .filter(|&value| matches!(self.placement.get(value), Some(Location::Register(_))))
            .filter(|&value| self.is_unread_in_loop(layout, value))
            .collect()
    }

    /// The banks are ordered narrowest first, so that values spilled to make
    /// room in one bank leave the count of every bank they take room in.
    fn loop_pressures(&mut self, layout: &BlockPoints, last: usize) -> Vec<BankPressure> {
        let start = self
            .liveness
            .blocks
            .iter()
            .position(|other| other.block == layout.block)
            .expect("a block laid out");
        // No bank is short where all that is live fits the narrowest.
        let points: Vec<_> = self.liveness.blocks[start..]
            .iter()
            .take_while(|inner| inner.block.index() <= last)
            .filter(|inner| self.pressure[inner.block.index()] > self.narrowest)
            .flat_map(|inner| inner.entry.index()..=inner.terminator.index())
            .filter(|&at| self.liveness.live_at(at).0.len() > self.narrowest)
            .collect();
        let mut value_banks = std::mem::take(&mut self.value_banks);
        let UsedBanks {
            mut pressures,
            seen,
        } = self.banks_used(&points, &mut value_banks);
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

    fn banks_used(&self, points: &[usize], value_banks: &mut [u64]) -> UsedBanks {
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
        UsedBanks { pressures, seen }
    }

    fn predecessor_locations(
        &self,
        layout: &BlockPoints,
        predecessors: &[Predecessor],
    ) -> Vec<EntryLocation<R>> {
        // A predecessor that is neither rare nor makes a call comes first, so
        // that a value that lived across a call is brought back on the call's
        // path, where the call costs far more than the reload.
        let mut incoming: Vec<_> = predecessors
            .iter()
            .filter_map(|&Predecessor { from, args }| {
                let exit = self.liveness.blocks[from.index()].terminator;
                let state = self.state(exit)?;
                Some(Incoming {
                    state,
                    leaving: InOrder::of(state),
                    args,
                    heavy: self.is_heavy(from),
                })
            })
            .collect();
        let light = incoming.iter().find(|edge| !edge.heavy);
        let Some(&Incoming {
            state: first,
            mut leaving,
            args,
            ..
        }) = light.or_else(|| incoming.first())
        else {
            return Vec::new();
        };
        let block = self.code.blocks[layout.block];
        let params = &self.code.block_params[block.params.range()];
        let mut locations: Vec<_> = self
            .liveness
            .live(layout.entry)
            .iter()
            .filter(|value| !params.contains(value))
            .filter_map(|value| {
                let from = leaving.location(value)?;
                let location = self.entry_location(layout, &mut incoming, value, from);
                Some(EntryLocation { value, location })
            })
            .collect();
        let args = &self.code.operands[args.range()];
        let location_of = |value: VReg| first.location(value);
        locations.extend(self.parameter_locations(layout.block, args, location_of, &incoming));
        locations
    }

    /// A parameter starts in its argument's register only in its best bank,
    /// or every loop iteration would move it. One already in its expected
    /// register stays, or edges out of nested arms would move it to and fro.
    fn parameter_locations(
        &self,
        block: BlockId,
        args: &[VReg],
        location_of: impl Fn(VReg) -> Option<Location<R>>,
        incoming: &[Incoming<'_, R>],
    ) -> Vec<EntryLocation<R>> {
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
                locations.push(EntryLocation {
                    value: param,
                    location: Location::Register(reg),
                });
            }
        }
        locations
    }

    /// A parameter that goes around a loop starts in the register the loop's
    /// start keeps, where an edge has it there already. Any other in a loop
    /// stays where the incoming edge left it, because that edge is taken on
    /// every iteration and the return only once.
    fn expected_register_on_edge(
        &self,
        block: BlockId,
        param: VReg,
        position: usize,
        incoming: &[Incoming<'_, R>],
    ) -> Option<R> {
        let expected = match self.destination_registers(param).loop_head {
            Some(head) => head,
            None if self.distances.is_in_loop(block) => return None,
            None => self.preferred[param.index()]?,
        };
        incoming
            .iter()
            .any(|incoming| {
                self.code.operands[incoming.args.range()]
                    .get(position)
                    .is_some_and(|&arg| {
                        incoming.state.location(arg) == Some(Location::Register(expected))
                    })
            })
            .then_some(expected)
    }

    /// A value another edge left in memory starts there unless the block reads
    /// it soon. Reloading it on that edge only to wait would be for nothing.
    /// A heavy edge into a loop with a register to spare reloads it all the
    /// same, or the loop would reload it on every iteration for its head.
    fn entry_location(
        &self,
        layout: &BlockPoints,
        incoming: &mut [Incoming<'_, R>],
        value: VReg,
        inherited: Location<R>,
    ) -> Location<R> {
        let soon = self.distances.next(layout.entry, value) < ENTRY_RELOAD_DISTANCE;
        if soon || matches!(inherited, Location::Spill(_)) {
            return inherited;
        }
        let spare = self.distances.is_in_loop(layout.block)
            && self.pressure[layout.block.index()] < self.registers_for(value);
        incoming
            .iter_mut()
            .filter(|edge| !(edge.heavy && spare))
            .find_map(|edge| match edge.leaving.location(value) {
                Some(slot @ Location::Spill(_)) => Some(slot),
                _ => None,
            })
            .unwrap_or(inherited)
    }

    fn registers_for(&self, value: VReg) -> usize {
        let home = self.homes[value.index()];
        self.code
            .registers
            .iter()
            .filter(|&&reg| home.contains(reg))
            .count()
    }

    fn allocate_entry(&mut self, layout: &BlockPoints) -> Result<(), String> {
        let block = self.code.blocks[layout.block];
        self.now = Position {
            block: layout.block,
            point: layout.entry,
        };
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
        self.placement.changes.clear();
        self.record(layout.entry);
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "early uses, clobbers, and late definitions are allocated as one instruction"
    )]
    fn allocate_instruction(
        &mut self,
        block: BlockId,
        points: &InstPoints,
        scratch: &mut OperandScratch<R>,
    ) -> Result<(), String> {
        let inst = self.code.instructions[points.instruction];
        let clobbers = self.called.clobbers(points.instruction);
        // A value that waits in a register the instruction clobbers would
        // only wait there to be moved again.
        self.busy = RegSet(inst.scratch.0 | clobbers.0);
        self.now = Position {
            block,
            point: points.early,
        };
        let operands = &self.code.operands[inst.operands.range()];
        for (at, &value) in inst.operands.range().zip(operands) {
            self.placed.sources[at] = self
                .placement
                .get(value)
                .ok_or_else(|| format!("operand v{} has no incoming location", value.index()))?;
        }
        let def_offset = usize::from(inst.result.is_some());
        let OperandScratch {
            assigned,
            protected,
        } = scratch;
        protected.clear();
        assigned.clear();
        assigned.resize(operands.len(), None);
        let mut tied = None;
        let mut read = 0;
        let commuted = self.commutes(&inst, operands, points.late);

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
                self.put_in_register(value, reg, protected)?;
                assigned[at] = Some(Location::Register(reg));
                read |= RegSet::of(&[reg]).0;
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
            let constraint = match spec.constraint {
                Constraint::Commutes if commuted => Constraint::Tied(0),
                Constraint::Tied(0) if commuted => Constraint::Any,
                Constraint::Commutes => Constraint::Any,
                constraint => constraint,
            };
            let mut allowed = spec.allowed;
            let mut fixed = None;
            match constraint {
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
                Constraint::Fixed(_) | Constraint::Commutes => unreachable!(),
            }
            let reserved = read | inst.scratch.0;
            self.busy.0 |= reserved;
            // Repeated operands may need several physical copies, even in
            // different banks.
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
                self.put_in_register(value, reg, protected)?;
                reg
            } else if constraint == Constraint::Tied(0)
                && let Some(reg) = self.copy_for_result(
                    value,
                    inst.result,
                    points.late,
                    RegSet(reserved | !allowed.0),
                )
            {
                reg
            } else {
                self.put_in_some_register(value, protected, RegSet(reserved | !allowed.0))?
            };
            if constraint == Constraint::Tied(0) {
                if tied.is_some_and(|before| before != reg) {
                    return Err("tied operands require different registers".to_owned());
                }
                tied = Some(reg);
            }
            assigned[at] = Some(Location::Register(reg));
            read |= RegSet::of(&[reg]).0;
            self.busy.0 |= RegSet::of(&[reg]).0;
            protected.push(value);
        }
        for (at, &location) in inst.operands.range().zip(assigned.iter()) {
            self.placed.operands[at] =
                location.ok_or_else(|| "use has no allocated location".to_owned())?;
        }
        self.plan_operand_moves(inst.operands)?;
        self.evict_reserved(inst.scratch, protected)?;
        self.record(points.early);
        self.distances.consumed(operands);

        self.now = Position {
            block,
            point: points.late,
        };
        self.expire(operands);
        let result = inst.result;
        let result_register = match self.code.spec(&inst, 0).map(|spec| spec.constraint) {
            Some(Constraint::Fixed(reg)) if result.is_some() => Some(reg),
            _ => tied,
        };
        let written = RegSet(
            read | clobbers.0
                | inst.scratch.0
                | result_register.map_or(0, |reg| RegSet::of(&[reg]).0),
        );
        self.busy = written;
        let disturbed = clobbers.union(inst.scratch);
        if disturbed.0 & self.placement.occupied.0 != 0 {
            for &reg in &self.code.registers {
                if disturbed.contains(reg) {
                    self.evacuate(reg, result)?;
                }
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
                            && !inst.scratch.contains(reg)
                            && spec.allowed.contains(reg)
                            && self.register_occupant(reg).is_none()
                        {
                            self.put_in_register(value, reg, &[])?;
                        } else {
                            self.put_in_some_register(
                                value,
                                &[],
                                RegSet(inst.scratch.0 | !spec.allowed.0),
                            )?;
                        }
                    }
                    Constraint::Tied(other) => {
                        return Err(format!("allocator does not support result tie {other}"));
                    }
                    Constraint::Commutes => {
                        return Err("a result cannot commute".to_owned());
                    }
                }
            }
        }
        self.placed.results[points.instruction.index()] =
            result.and_then(|value| self.placement.get(value));
        self.record(points.late);
        self.expire(result.as_slice());
        self.busy = RegSet::EMPTY;
        Ok(())
    }

    fn allocate_terminator(&mut self, layout: &BlockPoints) -> Result<(), String> {
        let block = self.code.blocks[layout.block];
        self.now = Position {
            block: layout.block,
            point: layout.terminator,
        };
        let mut protected = Vec::new();
        match block.terminator {
            Terminator::Branch {
                condition, allowed, ..
            } => {
                self.put_in_some_register(condition, &protected, RegSet(!allowed.0))?;
                protected.push(condition);
            }
            Terminator::Return {
                values, registers, ..
            } => {
                for (&value, &reg) in self.code.operands[values.range()].iter().zip(registers) {
                    self.put_in_register(value, reg, &protected)?;
                    protected.push(value);
                }
            }
            Terminator::Jump { .. } | Terminator::Halt => {}
        }
        self.record(layout.terminator);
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

    fn expire(&mut self, values: &[VReg]) {
        for &value in values {
            if !self.distances.needed(value) {
                self.placement.remove(value);
            }
        }
    }

    fn put_anywhere(
        &mut self,
        value: VReg,
        protected: &[VReg],
        reserved: RegSet,
    ) -> Result<(), String> {
        let reserved = RegSet(reserved.0 | !self.homes[value.index()].0);
        // A value placed with no use yet made of it goes where it is read.
        if let Some(reg) = self.preferred[value.index()]
            && !reserved.contains(reg)
            && self.register_occupant(reg).is_none()
        {
            return self.put_in_register(value, reg, protected);
        }
        if let Some(reg) = self.free_register_for(value, reserved) {
            return self.put_in_register(value, reg, protected);
        }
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

    /// A value that goes around a loop does not move if it is created in the
    /// register where the loop's start keeps what it becomes.
    fn destination_registers(&self, value: VReg) -> Destinations<R> {
        let mut first = None;
        // Only an allocated successor has a register we can actually match.
        for &PassedAs { target, param } in &self.passed_to[value.index()] {
            let entry = self.liveness.blocks[target.index()].entry;
            let Some(Location::Register(reg)) =
                self.state(entry).and_then(|state| state.location(param))
            else {
                continue;
            };
            first.get_or_insert(reg);
            if self.loop_heads[target.index()] {
                return Destinations {
                    loop_head: Some(reg),
                    first,
                };
            }
        }
        Destinations {
            loop_head: None,
            first,
        }
    }

    /// The register a loop's start keeps comes first, because that path is
    /// taken on every iteration.
    fn preferred_register(&self, value: VReg) -> Option<R> {
        let destinations = self.destination_registers(value);
        destinations
            .loop_head
            .or_else(|| self.preferred[value.index()])
            .or(destinations.first)
    }

    /// Whether `inst` ties its result to its second operand in place of its
    /// first: the first is read again after it and the second is not, so
    /// tying the first would copy it. Where the result's register is to be
    /// the first's, that copy is the other way round, and nothing is gained.
    /// Where neither is read again, it is tied to the second where that is
    /// in the register the result is to be in, such as where a loop keeps
    /// what it becomes.
    fn commutes(&self, inst: &Inst, operands: &[VReg], late: Point) -> bool {
        let def_offset = usize::from(inst.result.is_some());
        let (&[left, right], Some(result)) = (operands, inst.result) else {
            return false;
        };
        let (Some(def), Some(tied), Some(other)) = (
            self.code.spec(inst, 0),
            self.code.spec(inst, def_offset),
            self.code.spec(inst, def_offset + 1),
        ) else {
            return false;
        };
        let live = self.liveness.live(late);
        let Some(Location::Register(current)) = self.placement.get(right) else {
            return false;
        };
        let Some(Location::Register(kept)) = self.placement.get(left) else {
            return false;
        };
        let preferred = self.preferred_register(result);
        def.constraint == Constraint::Any
            && tied.constraint == Constraint::Tied(0)
            && other.constraint == Constraint::Commutes
            && left != right
            && !live.contains(right)
            && def.allowed.contains(current)
            && other.allowed.contains(current)
            && if live.contains(left) {
                preferred != Some(kept)
            } else {
                preferred == Some(current) && kept != current
            }
    }

    /// The instruction overwrites a copy, because moving `value` out of the
    /// way would move a value that goes around a loop out and back on every
    /// iteration.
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

    fn ahead(&self, value: VReg) -> u32 {
        self.distances.next(self.now.point, value)
    }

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
            // `value` is taking `reg`, so the displaced value must not go
            // there.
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
            let frame = &mut self.frames[self.owner.index()];
            let slot = SpillSlot(
                u32::try_from(frame.slots())
                    .map_err(|_| "allocation has over 4G spill slots".to_owned())?,
            );
            frame.values.push(value);
            self.value_spills[value.index()] = Some(slot);
            slot
        };
        Ok(Location::Spill(slot))
    }

    fn evacuate(&mut self, reg: R, except: Option<VReg>) -> Result<(), String> {
        if let Some(value) = self.register_occupant(reg)
            && Some(value) != except
        {
            self.displace(value)?;
        }
        Ok(())
    }

    /// It avoids registers overwritten while `value` is live, since it would be
    /// moved out again. Each move there and back costs as much as one move to
    /// memory.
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
        if reserved.0 & self.placement.occupied.0 == 0 {
            return Ok(());
        }
        for &reg in &self.code.registers {
            if reserved.contains(reg)
                && let Some(value) = self.register_occupant(reg)
            {
                if protected.contains(&value) {
                    return Err(format!(
                        "scratch register {reg:?} conflicts with an operand"
                    ));
                }
                self.displace(value)?;
            }
        }
        Ok(())
    }

    fn register_occupant(&self, reg: R) -> Option<VReg> {
        self.placement.occupant(reg)
    }

    fn free_register(&self, reserved: RegSet) -> Option<R> {
        let outside = reserved.union(self.placement.occupied);
        self.code
            .registers
            .iter()
            .copied()
            .find(|&reg| !outside.contains(reg))
    }

    fn free_register_for(&self, value: VReg, reserved: RegSet) -> Option<R> {
        let home = RegSet(reserved.0 | !self.homes[value.index()].0);
        let undisturbed = RegSet(home.0 | self.hazards[value.index()].0);
        self.free_register(undisturbed)
            .or_else(|| self.free_register(home))
            .or_else(|| self.free_register(reserved))
    }

    fn record(&mut self, point: Point) {
        let live = self.liveness.live(point);
        let occupied = self.placement.occupied;
        let spilled =
            live.len() > usize::try_from(occupied.0.count_ones()).expect("at most 64 registers");
        self.occupancy[point.index()] = Occupancy { occupied, spilled };
        if !self.placement.changes.is_empty() {
            self.placement.transitions(point, &mut self.transitions);
        }

        let layout = &self.liveness.blocks[self.now.block.index()];
        if cfg!(any(debug_assertions, test)) || point == layout.entry || point == layout.terminator
        {
            let start = self.states.locations.len();
            self.states.starts[point.index()] =
                Some(u32::try_from(start).expect("fewer than 4G live entries"));
            self.states.locations.extend(live.iter().map(|value| {
                self.placement
                    .get(value)
                    .expect("every live value has a location")
            }));
        }
    }

    fn place_boundaries(&mut self) -> Result<(), String> {
        for layout in &self.liveness.blocks {
            let block = self.code.blocks[layout.block];
            for (at, &param) in block
                .params
                .range()
                .zip(&self.code.block_params[block.params.range()])
            {
                self.placed.params[at] = self.location(layout.entry, param)?;
            }
            self.place_terminator(layout)?;
        }
        Ok(())
    }

    fn place_terminator(&mut self, layout: &BlockPoints) -> Result<(), String> {
        if let Terminator::Branch { condition, .. } = self.code.blocks[layout.block].terminator {
            self.placed.conditions[layout.block.index()] =
                Some(self.location(layout.terminator, condition)?);
        }
        let ranges = match self.code.blocks[layout.block].terminator {
            Terminator::Jump { args, .. } => [args, Range::EMPTY],
            Terminator::Branch {
                then_args,
                else_args,
                ..
            } => [then_args, else_args],
            Terminator::Return { values, .. } => [values, Range::EMPTY],
            Terminator::Halt => [Range::EMPTY; 2],
        };
        for range in ranges {
            for (at, &value) in range.range().zip(&self.code.operands[range.range()]) {
                let location = self.location(layout.terminator, value)?;
                self.placed.operands[at] = location;
                self.placed.sources[at] = location;
            }
        }
        Ok(())
    }

    fn state(&self, point: Point) -> Option<PointState<'_, R>> {
        self.states.at(self.liveness, point.index())
    }

    fn plan_operand_moves(&mut self, range: Range) -> Result<(), String> {
        let before = &self.placed.sources[range.range()];
        let assigned = &self.placed.operands[range.range()];
        if before == assigned {
            return Ok(());
        }
        let mut copies = Vec::new();
        let frame = &mut self.frames[self.owner.index()];
        for (at, (&source, &destination)) in range.range().zip(before.iter().zip(assigned)) {
            if matches!(source, Location::Spill(_)) {
                frame.sources.push(at);
            }
            let copy = ParallelCopy::between(place(source), place(destination));
            if source != destination && !copies.contains(&copy) {
                copies.push(copy);
            }
        }
        let plan = parallel_copy::plan(&copies, Some(self.code.temporary(&copies)))?;
        for movement in plan.moves() {
            let CopySource::Place(source) = movement.source();
            for place in [source, movement.destination()] {
                if let Place::Frame(slot) = place {
                    frame.accesses.push(slot);
                }
            }
        }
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
                let mut copies = Vec::new();
                let args = &self.code.operands[args.range()];
                for (&source, &destination) in args.iter().zip(parameters) {
                    let from = self.location(layout.terminator, source)?;
                    let to = self.location(target_layout.entry, destination)?;
                    if from != to {
                        copies.push(ParallelCopy::between(place(from), place(to)));
                    }
                }
                // Blocks are allocated independently, so they may place a
                // dominating value differently although it is not a parameter.
                let mut leaving =
                    InOrder::of(self.state(layout.terminator).expect("allocated exit"));
                let entering = self.state(target_layout.entry).expect("allocated entry");
                for (value, to) in entering.values() {
                    if parameters.contains(&value) {
                        continue;
                    }
                    let from = leaving.location(value).ok_or_else(|| {
                        format!("edge does not carry live-through v{}", value.index())
                    })?;
                    if from == to {
                        continue;
                    }
                    // No move is needed into a slot that already contains the
                    // value.
                    if matches!(from, Location::Register(_))
                        && matches!(to, Location::Spill(slot) if self.value_spills[value.index()] == Some(slot))
                        && spills.is_already_stored(layout.block, value)
                    {
                        continue;
                    }
                    copies.push(ParallelCopy::between(place(from), place(to)));
                }
                let plan = parallel_copy::plan(&copies, Some(self.code.temporary(&copies)))?;
                let cost = plan.cost();
                self.edge_moves.push(EdgeMoves {
                    from: layout.block,
                    target,
                    moves: plan.into_moves(),
                });
                self.edges = self
                    .edges
                    .checked_add(1)
                    .ok_or_else(|| "edge count overflow".to_owned())?;
                self.edge_cost.instructions = self
                    .edge_cost
                    .instructions
                    .checked_add(cost.instructions)
                    .ok_or_else(|| "edge-copy instruction cost overflow".to_owned())?;
                self.edge_cost.memory_accesses = self
                    .edge_cost
                    .memory_accesses
                    .checked_add(cost.memory_accesses)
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
                    Constraint::Tied(_) | Constraint::Commutes => {
                        return Err("block parameter has a tied constraint".to_owned());
                    }
                }
            }
            for points in &layout.instructions {
                let inst = self.code.instructions[points.instruction];
                let def_offset = usize::from(inst.result.is_some());
                let allocated = &self.placed.operands[inst.operands.range()];
                let mut tied = None;
                let mut commuted = None;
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
                    if constraint == Constraint::Commutes {
                        commuted = Some(location);
                    }
                }
                let occupied =
                    occupied_registers(self.state(points.early).expect("point state").locations);
                let operand_registers =
                    allocated
                        .iter()
                        .fold(RegSet::EMPTY, |registers, &location| match location {
                            Location::Register(reg) => registers.union(RegSet::of(&[reg])),
                            Location::Spill(_) => registers,
                        });
                if inst.scratch.0 & (operand_registers.0 | occupied.0) != 0 {
                    for &reg in &self.code.registers {
                        if inst.scratch.contains(reg) && operand_registers.contains(reg) {
                            return Err(format!(
                                "scratch register {reg:?} is an instruction operand"
                            ));
                        }
                        if inst.scratch.contains(reg) && occupied.contains(reg) {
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
                        if location != tied && Some(location) != commuted {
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
                let clobbers = self.called.clobbers(points.instruction);
                for (value, location) in self.state(points.late).expect("point state").values() {
                    if Some(value) != inst.result
                        && matches!(location, Location::Register(reg) if clobbers.contains(reg))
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
                Terminator::Return {
                    values, registers, ..
                } => {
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

fn pressures(liveness: &Liveness) -> Vec<usize> {
    let most_live = |points: &BlockPoints| {
        points
            .points()
            .map(|at| liveness.live_at(at).len())
            .max()
            .unwrap_or(0)
    };
    liveness.blocks.iter().map(most_live).collect()
}

fn heavy_blocks<R: Register>(code: &Code<R>) -> Vec<bool> {
    let file = RegSet::of(&code.registers);
    let half = file.0.count_ones() / 2;
    let overwrites_most = |id: &InstId| {
        let clobbers = code.instructions[*id].clobbers;
        (clobbers.0 & file.0).count_ones() > half
    };
    (code.blocks.iter_enumerated())
        .map(|(id, block)| {
            code.deferred.get(id.index()).copied().unwrap_or(false)
                || code.order[block.instructions.range()]
                    .iter()
                    .any(overwrites_most)
        })
        .collect()
}

fn occupied_registers<R: Register>(locations: &[Location<R>]) -> RegSet {
    locations
        .iter()
        .fold(RegSet::EMPTY, |registers, &location| match location {
            Location::Register(reg) => registers.union(RegSet::of(&[reg])),
            Location::Spill(_) => registers,
        })
}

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

/// A function whose moves use the frame needs a slot, if only for slot zero,
/// which breaks a cycle of copies. Slots are numbered within a function and a
/// move stays within one, so each function is sized by its own.
fn function_spill_slots<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    states: &States<R>,
    transitions: &[Transition<R>],
    frames: &[SpillFrame],
    edge_moves: &[EdgeMoves<R>],
) -> Result<Vec<u32>, String> {
    let mut frame = vec![None; function_count(code)];
    note_points(code, liveness, states, &mut frame);
    note_transitions(code, liveness, transitions, &mut frame)?;
    for (last, spills) in frame.iter_mut().zip(frames) {
        let operand = spills.accesses.iter().map(|slot| slot.number()).max();
        *last = (*last).max(operand);
    }
    for edge in edge_moves {
        note_moves(&mut frame, code.blocks[edge.from].owner, &edge.moves);
    }
    frame
        .into_iter()
        .map(|last| {
            last.map_or(Ok(0), |slot| {
                slot.checked_add(1)
                    .ok_or_else(|| "spill frame exceeds 4G slots".to_owned())
            })
        })
        .collect()
}

/// A value is written to its slot even if nothing reads that slot back. The
/// value must not land on whatever lies past the spills.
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

fn function_count<R>(code: &Code<R>) -> usize {
    code.functions
        .iter()
        .map(|function| function.source.index())
        .max()
        .map_or(0, |last| last + 1)
}

fn owner_at<R>(code: &Code<R>, liveness: &Liveness, point: Point) -> Option<FunctionId> {
    let block = *liveness.point_blocks.get(point.index())?;
    Some(code.blocks[block].owner)
}

/// Every transition uses its endpoints. The only extra slot a plan can
/// need is slot zero to break a cycle. Any spill already covers that slot,
/// and register-only cycles can use the target's scratch register.
fn note_transitions<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    transitions: &[Transition<R>],
    frame: &mut [Option<u32>],
) -> Result<(), String> {
    for group in transitions.chunk_by(|a, b| a.at == b.at) {
        let owner = owner_at(code, liveness, group[0].at)
            .ok_or_else(|| "transition has no owning function".to_owned())?;
        for transition in group {
            frame_note(frame, owner, place(transition.from));
            frame_note(frame, owner, place(transition.to));
        }
        if code.copy_scratch.is_none() && frame[owner.index()].is_none() && group.len() > 1 {
            let copies: Vec<_> = group
                .iter()
                .map(|t| ParallelCopy::between(place(t.from), place(t.to)))
                .collect();
            let plan = parallel_copy::plan(&copies, Some(code.temporary(&copies)))?;
            note_moves(frame, owner, plan.moves());
        }
    }
    Ok(())
}

fn note_points<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    states: &States<R>,
    frame: &mut [Option<u32>],
) {
    // Every spill after entry starts with a transition or a store.
    for layout in &liveness.blocks {
        let owner = code.blocks[layout.block].owner;
        let entry = states
            .at(liveness, layout.entry.index())
            .expect("allocated entry");
        for &location in entry.locations {
            frame_note(frame, owner, place(location));
        }
    }
}

fn note_moves<R: Register>(frame: &mut [Option<u32>], owner: FunctionId, moves: &[CopyMove<R>]) {
    for movement in moves {
        let CopySource::Place(source) = movement.source();
        frame_note(frame, owner, source);
        frame_note(frame, owner, movement.destination());
    }
}

fn frame_note<R: Copy>(frame: &mut [Option<u32>], owner: FunctionId, place: Place<R>) {
    if let Place::Frame(slot) = place {
        let last = &mut frame[owner.index()];
        *last = (*last).max(Some(slot.number()));
    }
}

fn verify_constraint<R: Register>(
    location: Location<R>,
    constraint: Constraint<R>,
    tied: Option<Location<R>>,
) -> Result<(), String> {
    let valid = match constraint {
        Constraint::Any | Constraint::Commutes => matches!(location, Location::Register(_)),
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

/// A block allocated before all its predecessors makes each of them move
/// values to match it. One allocated after only heavy predecessors makes the
/// light edge move back what they moved out around their calls.
fn allocation_order(liveness: &Liveness, flow: &Flow, heavy: &[bool]) -> Vec<usize> {
    let count = liveness.blocks.len();
    let mut position = vec![usize::MAX; flow.incoming.len()];
    for (at, layout) in liveness.blocks.iter().enumerate() {
        position[layout.block.index()] = at;
    }
    let mut order = Ordering {
        liveness,
        predecessors: &flow.incoming,
        successors: &flow.forward,
        heavy,
        position,
        done: vec![false; count],
        deferred: vec![Vec::new(); count],
        deferred_for_light: vec![false; count],
        released: vec![false; count],
        marks: Marks::new(flow.forward.len()),
        order: Vec::with_capacity(count),
    };
    for next in 0..count {
        order.take(next);
    }
    while let Some(at) = order.release_next() {
        order.take(at);
    }
    let Ordering {
        done, mut order, ..
    } = order;
    order.extend((0..count).filter(|&at| !done[at]));
    order
}

/// Blocks are indexed by position.
struct Ordering<'a> {
    liveness: &'a Liveness,
    predecessors: &'a [Vec<Predecessor>],
    successors: &'a [[Option<BlockId>; 2]],
    heavy: &'a [bool],
    /// Indexed by block.
    position: Vec<usize>,
    done: Vec<bool>,
    deferred: Vec<Vec<usize>>,
    deferred_for_light: Vec<bool>,
    released: Vec<bool>,
    marks: Marks,
    order: Vec<usize>,
}

/// The blocks one search has found, cleared for the next without a walk of
/// every block.
#[derive(Debug)]
struct Marks {
    seen: Vec<u32>,
    search: u32,
}

impl Marks {
    fn new(blocks: usize) -> Self {
        Self {
            seen: vec![0; blocks],
            search: 0,
        }
    }

    const fn clear(&mut self) {
        self.search += 1;
    }

    fn has(&self, block: BlockId) -> bool {
        self.seen[block.index()] == self.search
    }

    /// Whether `block` was not marked yet.
    fn add(&mut self, block: BlockId) -> bool {
        std::mem::replace(&mut self.seen[block.index()], self.search) != self.search
    }
}

impl Ordering<'_> {
    fn take(&mut self, start: usize) {
        let mut ready = std::collections::BinaryHeap::from([std::cmp::Reverse(start)]);
        while let Some(std::cmp::Reverse(at)) = ready.pop() {
            if self.done[at] {
                continue;
            }
            let pending = self.pending_predecessors(at);
            if !pending.is_empty() {
                self.deferred_for_light[at] |= self.has_done_predecessor(at);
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

    fn is_heavy(&self, block: BlockId) -> bool {
        self.heavy.get(block.index()).copied().unwrap_or(false)
    }

    fn has_done_predecessor(&self, at: usize) -> bool {
        self.predecessors_of(at)
            .iter()
            .any(|predecessor| self.is_done(predecessor.from))
    }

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
                self.is_done(predecessor.from) && !self.is_heavy(predecessor.from)
            })
        {
            return Vec::new();
        }
        let often: Vec<_> = predecessors
            .iter()
            .filter(|predecessor| {
                !self.is_heavy(predecessor.from) && !self.is_done(predecessor.from)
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
        often
            .into_iter()
            .filter(|&from| !self.marks.has(from))
            .map(|from| self.position[from.index()])
            .collect()
    }

    fn release_next(&mut self) -> Option<usize> {
        let at = (0..self.done.len()).find(|&at| {
            !self.done[at]
                && self.deferred_for_light[at]
                && !self.released[at]
                && self.has_done_predecessor(at)
        })?;
        self.released[at] = true;
        Some(at)
    }
}

fn reach_from(block: BlockId, successors: &[[Option<BlockId>; 2]], marks: &mut Marks) {
    marks.clear();
    let mut stack: Vec<_> = successors[block.index()].into_iter().flatten().collect();
    while let Some(next) = stack.pop() {
        if marks.add(next) {
            stack.extend(successors[next.index()].into_iter().flatten());
        }
    }
}

/// Liveness, distance solving, allocation order and spill placement share this graph.
struct Flow {
    definitions: Vec<Option<BlockId>>,
    traversal: distance::DepthFirst,
    incoming: Vec<Vec<Predecessor>>,
    /// Successors excluding edges that close a loop.
    forward: Vec<[Option<BlockId>; 2]>,
}

impl Flow {
    fn new<R: Register>(code: &Code<R>) -> Self {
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
    fn live_out<R: Register>(&self, code: &Code<R>) -> Vec<Vec<VReg>> {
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

fn definition_blocks<R: Register>(code: &Code<R>) -> Vec<Option<BlockId>> {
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

fn predecessors<R: Register>(code: &Code<R>) -> Vec<Vec<Predecessor>> {
    let mut found = vec![Vec::new(); code.blocks.len()];
    for (from, block) in code.blocks.iter_enumerated() {
        for (target, args) in edges(block.terminator) {
            found[target.index()].push(Predecessor { from, args });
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
    /// Returns the values created at `point` that are written to memory there.
    pub fn stores_at(&self, point: Point) -> impl Iterator<Item = (R, SpillSlot)> + '_ {
        let at = point.index();
        self.stores[run_of(&self.index.stores, at)]
            .iter()
            .map(|store| (store.register, store.slot))
    }

    /// Where `owner`'s slots go in its frame, and the `saved` registers it
    /// keeps for its caller, each written and read `uses` times in all.
    #[must_use]
    pub fn frame_order(&self, owner: FunctionId, saved: u32, uses: u32) -> FrameOrder {
        let slots = self.spill_slots.get(owner.index()).copied().unwrap_or(0);
        let ordered = self
            .slot_uses
            .get(owner.index())
            .map_or(&[][..], Vec::as_slice);
        let hotter = (0..slots.saturating_sub(1))
            .zip(ordered)
            .take_while(|&(_, &slot)| slot > uses)
            .count();
        FrameOrder::new(slots, saved, u32::try_from(hotter).unwrap_or(slots))
    }

    #[must_use]
    pub fn transitions_at(&self, point: Point) -> &[Transition<R>] {
        let at = point.index();
        &self.transitions[run_of(&self.index.transitions, at)]
    }

    #[must_use]
    pub fn occupied(&self, point: Point) -> RegSet {
        self.occupancy[point.index()].occupied
    }

    /// The registers that hold a value at any point of a block.
    #[must_use]
    pub fn occupied_in(&self, block: &BlockPoints) -> RegSet {
        (self.occupancy[block.points()].iter())
            .fold(RegSet::EMPTY, |all, point| all.union(point.occupied))
    }

    /// Whether a value is in memory, or is written there, in a block.
    pub(crate) fn has_spill_in(&self, block: &BlockPoints) -> bool {
        let points = block.points();
        self.index.stores[points.end] > self.index.stores[points.start]
            || self.occupancy[points].iter().any(|point| point.spilled)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "the allocation boundary verifies ranges, transitions, moves, and costs"
    )]
    fn verify(&self, code: &Code<R>, liveness: &Liveness) -> Result<(), String> {
        if [self.operands.len(), self.sources.len()] != [code.operands.len(); 2]
            || self.results.len() != code.instructions.len()
            || self.params.len() != code.block_params.len()
            || self.conditions.len() != code.blocks.len()
            || self.occupancy.len() != liveness.points()
        {
            return Err("allocation omitted a placement".to_owned());
        }
        // Any slot referred to was referred to at a point, and each frame is
        // sized by the slots its points refer to.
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

    #[test]
    fn only_simultaneous_moves_form_a_cycle() {
        let code = defines_then_reads(2, &[0, 1]);
        let live = Liveness::build(&code, &Flow::new(&code)).unwrap();
        let movement = |at, value, from, to| Transition {
            at: Point(at),
            value: VReg::at(value),
            from: Location::Register(from),
            to: Location::Register(to),
        };
        let first = movement(4, 0, Two::A, Two::B);
        let reverse = |at| movement(at, 1, Two::B, Two::A);
        let mut frame = [None];
        note_transitions(&code, &live, &[first, reverse(5)], &mut frame).unwrap();
        assert_eq!(frame, [None]);
        note_transitions(&code, &live, &[first, reverse(4)], &mut frame).unwrap();
        assert_eq!(frame, [Some(0)]);
    }

    #[test]
    fn moves_at_one_point_use_only_the_first_source_and_final_destination() {
        let mut placement = Placement::new(2);
        let a = Location::Register(Two::A);
        let b = Location::Register(Two::B);
        let x = VReg::at(0);
        let y = VReg::at(1);
        let slot = Location::Spill(SpillSlot(1));
        placement.set(x, a);
        placement.set(y, b);
        placement.set(y, slot);
        placement.set(x, b);
        placement.set(y, a);
        let mut moves = Vec::new();
        let at = Point(1);
        placement.transitions(at, &mut moves);
        assert_eq!(
            moves,
            [
                Transition {
                    value: x,
                    at,
                    from: a,
                    to: b
                },
                Transition {
                    value: y,
                    at,
                    from: b,
                    to: a
                },
            ]
        );
        placement.set(x, slot);
        placement.set(x, b);
        moves.clear();
        placement.transitions(Point(2), &mut moves);
        assert!(moves.is_empty());
    }

    #[test]
    fn last_use_of_repeated_operand_frees_register_for_result() {
        let mut code = defines_then_reads(0, &[]);
        code.blocks = Pool::default();
        code.values = 3;
        code.registers = vec![Two::A];
        let x = VReg::at(0);
        append(&mut code, &[], Some(x));
        append(&mut code, &[x, x], Some(VReg::at(1)));
        append(&mut code, &[], Some(VReg::at(2)));
        close(&mut code, 0, Terminator::Halt);
        let (_, allocation) = allocate(&code).unwrap();
        assert!(allocation.transitions.is_empty());
        assert_eq!(
            allocation.results,
            vec![Some(Location::Register(Two::A)); 3]
        );
    }

    #[test]
    fn unchanged_live_values_share_storage_until_a_definition_or_last_use() {
        let code = defines_then_reads(1, &[0, 0]);
        let live = Liveness::build(&code, &Flow::new(&code)).unwrap();
        let points = &live.blocks[0].instructions;
        let span = |point: Point| live.at[point.index()];
        let defined = span(points[0].late);
        assert_eq!(defined.start, span(points[1].early).start);
        assert_eq!(defined.start, span(points[2].early).start);
        assert_eq!(live.live(points[2].late).len(), 0);
        assert_eq!(live.live, [VReg::at(0)]);
    }

    #[test]
    fn values_defined_in_order_share_one_slice() {
        let code = under_pressure(8);
        let live = Liveness::build(&code, &Flow::new(&code)).unwrap();
        // Each of the eight reads ends one value. The definitions add none.
        assert_eq!(live.live.len(), (1..=8).sum());
        for (at, points) in live.blocks[0].instructions[..8].iter().enumerate() {
            let defined: Vec<_> = live.live(points.late).iter().collect();
            assert_eq!(defined, (0..=at).map(VReg::at).collect::<Vec<_>>());
        }
    }

    fn under_pressure(count: usize) -> Code<Two> {
        let reads: Vec<_> = (0..count).rev().collect();
        defines_then_reads(count, &reads)
    }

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
            deferred: Vec::new(),
            rounds: Vec::new(),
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
                calls: None,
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

    #[test]
    fn every_instruction_needs_a_block() {
        let mut code = defines_then_reads(1, &[0]);
        code.blocks[BlockId::at(0)].instructions = Range::of(0, 1);
        assert!(
            allocate(&code)
                .unwrap_err()
                .contains("i1 belongs to no block")
        );
    }

    #[test]
    fn only_a_last_read_passes_the_results_clobbers_back() {
        for read_again in [false, true] {
            let mut code = defines_then_reads(1, &[]);
            code.values = 2;
            let x = VReg::at(0);
            let y = VReg::at(1);
            append(&mut code, &[x], Some(y));
            code.specs.last_mut().unwrap().constraint = Constraint::Tied(0);
            if read_again {
                append(&mut code, &[x], None);
            }
            append(&mut code, &[], None);
            code.instructions[*code.order.last().unwrap()].clobbers = RegSet::of(&[Two::A]);
            append(&mut code, &[y], None);
            code.specs.last_mut().unwrap().constraint = Constraint::Fixed(Two::B);
            code.blocks[BlockId::at(0)].instructions = Range::of(0, code.order.len());

            let live = Liveness::build(&code, &Flow::new(&code)).unwrap();
            let hints = preferences::Preferences::new(&code);
            assert_eq!(hints.registers[x.index()], Some(Two::B));
            let mut hazards = [RegSet::EMPTY; 2];
            let owner = FunctionId::at(0);
            preferences::find_hazards(&code, &live, &Called::new(&code), owner, &mut hazards);
            assert_eq!(hazards[x.index()].contains(Two::A), !read_again);
        }
    }

    #[test]
    fn operand_cycle_uses_the_temporary_slot() {
        let code = defines_then_reads(2, &[0, 1]);
        let flow = Flow::new(&code);
        let live = Liveness::build(&code, &flow).unwrap();
        let banks = preferred_banks(&code);
        let mut allocator = Allocator::new(&code, &live, &banks, &flow).unwrap();
        let a = Location::Register(Two::A);
        let b = Location::Register(Two::B);
        allocator.placed.sources.copy_from_slice(&[a, b]);
        allocator.placed.operands.copy_from_slice(&[a, b]);
        allocator.plan_operand_moves(Range::of(0, 2)).unwrap();
        assert!(allocator.frames[0].accesses.is_empty());
        allocator.placed.operands.swap(0, 1);
        allocator.plan_operand_moves(Range::of(0, 2)).unwrap();
        assert_eq!(allocator.frames[0].accesses, [FrameSlot::at(0); 2]);
    }

    #[test]
    fn live_out_stops_at_the_definition() {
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

        let out = Flow::new(&code).live_out(&code);
        assert_eq!(out[define.index()], [VReg::at(0)]);
        assert!(out[read.index()].is_empty());
    }

    #[test]
    fn repeated_reads_propagate_once_in_value_order() {
        let mut code = defines_then_reads(3, &[2, 0, 2, 1]);
        let entry = BlockId::at(0);
        let read = code.blocks.push(Block {
            instructions: Range::of(3, 4),
            ..code.blocks[entry]
        });
        let middle = code.blocks.push(Block {
            instructions: Range::EMPTY,
            terminator: Terminator::Jump {
                target: read,
                args: Range::EMPTY,
            },
            ..code.blocks[entry]
        });
        code.blocks[entry].instructions = Range::of(0, 3);
        code.blocks[entry].terminator = Terminator::Jump {
            target: middle,
            args: Range::EMPTY,
        };

        let out = Flow::new(&code).live_out(&code);
        let expected = [VReg::at(0), VReg::at(1), VReg::at(2)];
        assert_eq!(out[entry.index()], expected);
        assert_eq!(out[middle.index()], expected);
        assert!(out[read.index()].is_empty());
    }

    #[test]
    fn unreachable_self_loop_propagates_liveness() {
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

        let out = Flow::new(&code).live_out(&code);
        assert!(out[entry.index()].is_empty());
        assert_eq!(out[define.index()], [VReg::at(0)]);
        assert_eq!(out[read.index()], [VReg::at(0)]);
    }

    fn spilled(liveness: &Liveness, states: &States<Two>, value: usize) -> bool {
        (0..liveness.points()).any(|at| {
            matches!(
                states.location(liveness, Point(u32::try_from(at).unwrap()), VReg::at(value)),
                Some(Location::Spill(_))
            )
        })
    }

    #[test]
    fn spills_only_under_register_pressure() {
        let Recorded {
            liveness, states, ..
        } = allocate_recording(&under_pressure(5)).unwrap();
        assert!((0..5).any(|value| spilled(&liveness, &states, value)));
        let Recorded {
            liveness, states, ..
        } = allocate_recording(&under_pressure(2)).unwrap();
        assert!(!(0..2).any(|value| spilled(&liveness, &states, value)));
    }

    #[test]
    fn spills_value_read_furthest_ahead() {
        let Recorded {
            liveness, states, ..
        } = allocate_recording(&defines_then_reads(3, &[1, 2, 0])).unwrap();
        let spilled = |value: usize| spilled(&liveness, &states, value);
        assert!(spilled(0));
        assert!(!spilled(1));
    }

    #[test]
    fn single_spill_stores_at_eviction() {
        let code = defines_then_reads(3, &[1, 2, 0]);
        let Recorded {
            liveness,
            allocation,
            states,
        } = allocate_recording(&code).unwrap();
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
            calls: None,
        });
        code.order.push(id);
    }

    fn close(code: &mut Code<Two>, from: usize, terminator: Terminator<Two>) {
        code.blocks.push(Block {
            owner: FunctionId::at(0),
            params: Range::EMPTY,
            instructions: Range::of(from, code.order.len() - from),
            terminator,
        });
    }

    /// Two rounds each define three values and read them back in turn, so
    /// each spills its first. `again` reads the first round's value at the end.
    fn two_rounds(again: bool) -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 6;
        code.blocks = Pool::default();
        for round in [0, 3] {
            for at in round..round + 3 {
                append(&mut code, &[], Some(VReg::at(at)));
            }
            for at in (round..round + 3).rev() {
                append(&mut code, &[VReg::at(at)], None);
            }
        }
        if again {
            append(&mut code, &[VReg::at(0)], None);
        }
        close(&mut code, 0, Terminator::Halt);
        code
    }

    #[test]
    fn values_spilled_apart_share_a_slot() {
        // One slot breaks cycles of copies.
        for (again, slots) in [(false, 2), (true, 3)] {
            let (_, allocation) = allocate(&two_rounds(again)).unwrap();
            assert_eq!(allocation.spill_slots, [slots], "{again}");
        }
    }

    /// The value defined first is read once at the end, and the one defined
    /// later is read again after each of two rounds of pressure.
    fn read_late_and_often() -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 8;
        code.blocks = Pool::default();
        for at in 0..3 {
            append(&mut code, &[], Some(VReg::at(at)));
        }
        append(&mut code, &[VReg::at(2)], None);
        append(&mut code, &[VReg::at(1)], None);
        append(&mut code, &[], Some(VReg::at(3)));
        for round in [4, 6] {
            append(&mut code, &[], Some(VReg::at(round)));
            append(&mut code, &[], Some(VReg::at(round + 1)));
            append(&mut code, &[VReg::at(round + 1)], None);
            append(&mut code, &[VReg::at(round)], None);
            append(&mut code, &[VReg::at(3)], None);
        }
        append(&mut code, &[VReg::at(0)], None);
        close(&mut code, 0, Terminator::Halt);
        code
    }

    #[test]
    fn slot_used_most_is_numbered_first() {
        let (_, allocation) = allocate(&read_late_and_often()).unwrap();
        let slot = |value: usize| {
            let transitions = allocation.transitions.iter();
            let mut moved = transitions.filter(|transition| transition.value == VReg::at(value));
            moved.find_map(|transition| match (transition.from, transition.to) {
                (Location::Spill(SpillSlot(slot)), _) | (_, Location::Spill(SpillSlot(slot))) => {
                    Some(slot)
                }
                _ => None,
            })
        };
        assert_eq!(
            [slot(3), slot(0)],
            [Some(1), Some(2)],
            "{:?}",
            allocation.transitions
        );
    }

    fn value_live_across_loop() -> Code<Two> {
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

    #[test]
    fn repeated_operands_advance_to_the_next_instruction() {
        let mut code = defines_then_reads(1, &[]);
        let value = VReg::at(0);
        code.blocks = Pool::default();
        append(&mut code, &[value, value], None);
        append(&mut code, &[value], None);
        close(&mut code, 0, Terminator::Halt);

        let flow = Flow::new(&code);
        let live = Liveness::build(&code, &flow).unwrap();
        let mut distances = Distances::new(&code, &live, &flow);
        let block = &live.blocks[0];
        distances.enter(&code, &live, block);
        let first = &block.instructions[1];
        assert_eq!(distances.next(first.early, value), 0);
        distances.consumed(&[value, value]);
        assert_eq!(distances.next(first.late, value), 1);
        assert!(distances.needed(value));
        distances.consumed(&[value]);
        assert_eq!(distances.next(block.terminator, value), distance::NEVER);
        assert!(!distances.needed(value));
    }

    #[test]
    fn next_read_at_loop_end_distinguishes_back_edge_from_exit() {
        let code = value_live_across_loop();
        let flow = Flow::new(&code);
        let liveness = Liveness::build(&code, &flow).unwrap();
        let mut distances = Distances::new(&code, &liveness, &flow);
        let body = &liveness.blocks[1];
        distances.enter(&code, &liveness, body);
        for points in &body.instructions {
            distances
                .consumed(&code.operands[code.instructions[points.instruction].operands.range()]);
        }
        let next = |value| distances.next(body.terminator, value);
        // Both successors read a value in their first instruction.
        assert_eq!(next(VReg::at(1)), 2);
        assert_eq!(next(VReg::at(0)), distance::LOOP_EXIT_COST + 2);
        assert_eq!(next(VReg::at(3)), 0);
    }

    /// Keeping `v0` in memory gives the loop's own values both registers, so
    /// nothing is reloaded on each iteration.
    #[test]
    fn loop_head_spills_values_unread_in_loop() {
        let Recorded {
            liveness, states, ..
        } = allocate_recording(&value_live_across_loop()).unwrap();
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

    /// A call leaves `v0` and `v1` in memory, and `v0` is read again before a
    /// loop that reads only `v1`, with a value of its own.
    fn loop_reading_from_memory() -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 4;
        code.blocks = Pool::default();
        append(&mut code, &[], Some(VReg::at(0)));
        append(&mut code, &[], Some(VReg::at(1)));
        call(&mut code);
        append(&mut code, &[VReg::at(0)], None);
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

    /// `v1` waits in memory but needs a register where the loop reads it, so
    /// `v0` leaves at the head rather than on every iteration.
    #[test]
    fn value_read_in_loop_from_memory_needs_room() {
        let Recorded {
            liveness,
            allocation,
            states,
        } = allocate_recording(&loop_reading_from_memory()).unwrap();
        let head = liveness.blocks[1].entry;
        assert!(matches!(
            states.location(&liveness, head, VReg::at(0)),
            Some(Location::Spill(_))
        ));
        let reloaded_in_loop = allocation.transitions.iter().any(|transition| {
            transition.value == VReg::at(0) && liveness.block_at(transition.at).index() == 1
        });
        assert!(!reloaded_in_loop, "{:?}", allocation.transitions);
    }

    /// `v0` waits in memory past a call, and the loop, block 1, reads it
    /// first every round with a register to spare.
    fn loop_reading_spilled(rounds: Rounds) -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 2;
        code.blocks = Pool::default();
        append(&mut code, &[], Some(VReg::at(0)));
        call(&mut code);
        let jump = Terminator::Jump {
            target: BlockId::at(1),
            args: Range::EMPTY,
        };
        close(&mut code, 0, jump);
        let body = code.order.len();
        append(&mut code, &[VReg::at(0)], Some(VReg::at(1)));
        let loop_back = Terminator::Branch {
            condition: VReg::at(1),
            allowed: RegSet(u64::MAX),
            then_target: BlockId::at(1),
            then_args: Range::EMPTY,
            else_target: BlockId::at(2),
            else_args: Range::EMPTY,
        };
        close(&mut code, body, loop_back);
        let after = code.order.len();
        close(&mut code, after, Terminator::Halt);
        code.rounds = vec![Rounds::Few, rounds, Rounds::Few];
        code
    }

    #[test]
    fn loop_of_many_rounds_loads_on_entry() {
        for (rounds, loaded) in [(Rounds::Many, true), (Rounds::Few, false)] {
            let Recorded {
                liveness, states, ..
            } = allocate_recording(&loop_reading_spilled(rounds)).unwrap();
            let head = liveness.blocks[1].entry;
            let at_head = states.location(&liveness, head, VReg::at(0));
            assert_eq!(
                matches!(at_head, Some(Location::Register(_))),
                loaded,
                "{rounds:?}"
            );
        }
    }

    /// A join, block 2, is reached from block 1 and from block 3, laid out
    /// after it, and passes `v0` to a call that overwrites `B`.
    fn join_before_its_arm(read_again: bool) -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 2;
        code.blocks = Pool::default();
        let jump = |target| Terminator::Jump {
            target: BlockId::at(target),
            args: Range::EMPTY,
        };
        append(&mut code, &[], Some(VReg::at(1)));
        append(&mut code, &[], Some(VReg::at(0)));
        close(&mut code, 0, branch_on_v1(1, 3));
        let start = code.order.len();
        close(&mut code, start, jump(2));
        append(&mut code, &[VReg::at(0)], None);
        let id = *code.order.last().expect("the call");
        code.instructions[id].clobbers = RegSet::of(&[Two::B]);
        if read_again {
            append(&mut code, &[VReg::at(0)], None);
        }
        close(&mut code, start, Terminator::Halt);
        let start = code.order.len();
        close(&mut code, start, jump(2));
        code
    }

    /// The join keeps `v0` where block 1 leaves it, even where the call is
    /// to overwrite a register `v0` is read from again after it.
    #[test]
    fn join_keeps_a_value_read_by_its_call() {
        for read_again in [false, true] {
            let code = join_before_its_arm(read_again);
            let Recorded {
                liveness, states, ..
            } = allocate_recording(&code).unwrap();
            let left = states.location(&liveness, liveness.blocks[1].terminator, VReg::at(0));
            let joined = states.location(&liveness, liveness.blocks[2].entry, VReg::at(0));
            assert_eq!(joined, left, "read again {read_again}");
        }
    }

    /// The entry's parameter `v0` is returned in `B`, or, when `returned` is
    /// false, read by an instruction that takes any register.
    fn parameter_returned(returned: bool) -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 1;
        code.blocks = Pool::default();
        code.block_params.push(VReg::at(0));
        code.block_param_specs.push(ANY);
        let terminator = if returned {
            code.operands.push(VReg::at(0));
            Terminator::Return {
                values: Range::of(code.operands.len() - 1, 1),
                registers: &[Two::B],
                becomes: None,
            }
        } else {
            append(&mut code, &[VReg::at(0)], None);
            Terminator::Halt
        };
        close(&mut code, 0, terminator);
        code.blocks[BlockId::at(0)].params = Range::of(0, 1);
        code
    }

    #[test]
    fn parameter_starts_in_the_register_it_is_returned_in() {
        for (returned, expected) in [(true, Two::B), (false, Two::A)] {
            let Recorded {
                liveness, states, ..
            } = allocate_recording(&parameter_returned(returned)).unwrap();
            let entry = liveness.blocks[0].entry;
            let location = states.location(&liveness, entry, VReg::at(0));
            assert_eq!(location, Some(Location::Register(expected)), "{returned}");
        }
    }

    /// `v0` is defined before a loop and read after it, where two more values
    /// leave it no register. `exit` says where the block after the loop is
    /// laid out.
    fn spilled_after_loop(exit: Exit) -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 4;
        code.blocks = Pool::default();
        let (after, end) = match exit {
            Exit::WithinLoop => (2, 3),
            Exit::PastLoop => (3, 2),
        };
        append(&mut code, &[], Some(VReg::at(0)));
        append(&mut code, &[], Some(VReg::at(1)));
        let jump = |target| Terminator::Jump {
            target: BlockId::at(target),
            args: Range::EMPTY,
        };
        close(&mut code, 0, jump(1));
        let head = code.order.len();
        close(&mut code, head, branch_on_v1(after, end));
        for block in [2, 3] {
            let start = code.order.len();
            if block == after {
                append(&mut code, &[], Some(VReg::at(2)));
                append(&mut code, &[], Some(VReg::at(3)));
                append(&mut code, &[VReg::at(2)], None);
                append(&mut code, &[VReg::at(3)], None);
                append(&mut code, &[VReg::at(0)], None);
                close(&mut code, start, Terminator::Halt);
            } else {
                append(&mut code, &[VReg::at(1)], None);
                close(&mut code, start, jump(1));
            }
        }
        code
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Exit {
        WithinLoop,
        PastLoop,
    }

    #[test]
    fn value_spilled_after_a_loop_is_stored_where_spilled() {
        for exit in [Exit::WithinLoop, Exit::PastLoop] {
            let Recorded {
                liveness,
                allocation,
                states,
            } = allocate_recording(&spilled_after_loop(exit)).unwrap();
            assert!(spilled(&liveness, &states, 0), "{exit:?}");
            assert!(allocation.stores.is_empty(), "{exit:?}");
        }
    }

    /// `v0` is read in a loop that has no register for it, and after.
    #[test]
    fn value_spilled_in_a_loop_is_stored_where_defined() {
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
        append(&mut code, &[VReg::at(0)], None);
        append(&mut code, &[], Some(VReg::at(2)));
        append(&mut code, &[], Some(VReg::at(3)));
        append(&mut code, &[VReg::at(2)], None);
        append(&mut code, &[VReg::at(3)], None);
        close(&mut code, body, branch_on_v1(1, 2));
        let after = code.order.len();
        append(&mut code, &[VReg::at(0)], None);
        close(&mut code, after, Terminator::Halt);
        let Recorded {
            liveness,
            allocation,
            ..
        } = allocate_recording(&code).unwrap();
        let defined = liveness.blocks[0].instructions[0].late;
        assert!(allocation.stores.iter().any(|store| store.at == defined));
    }

    fn call(code: &mut Code<Two>) {
        append(code, &[], None);
        let id = *code.order.last().expect("the call");
        code.instructions[id].clobbers = RegSet::of(&[Two::A, Two::B]);
    }

    /// `v0` lives across a call of a second function, which defines and
    /// reads `values` more at once and, where `calls_back`, calls the first.
    fn call_of_another(values: usize, calls_back: bool) -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 1 + values;
        code.blocks = Pool::default();
        append(&mut code, &[], Some(VReg::at(0)));
        call(&mut code);
        let id = *code.order.last().unwrap();
        code.instructions[id].calls = Some(FunctionId::at(1));
        append(&mut code, &[VReg::at(0)], None);
        close(&mut code, 0, Terminator::Halt);
        let start = code.order.len();
        for at in 1..=values {
            append(&mut code, &[], Some(VReg::at(at)));
        }
        for at in 1..=values {
            append(&mut code, &[VReg::at(at)], None);
        }
        if calls_back {
            call(&mut code);
            let id = *code.order.last().unwrap();
            code.instructions[id].calls = Some(FunctionId::at(0));
        }
        close(&mut code, start, Terminator::Halt);
        code.blocks[BlockId::at(1)].owner = FunctionId::at(1);
        code.functions.push(Function {
            source: FunctionId::at(1),
            entry: BlockId::at(1),
        });
        code
    }

    #[test]
    fn value_waits_in_a_register_its_callee_never_writes() {
        for (values, calls_back, waits) in [(1, false, true), (2, false, false), (1, true, false)] {
            let code = call_of_another(values, calls_back);
            let (_, allocation) = allocate(&code).unwrap();
            assert_eq!(
                allocation.spill_slots[0] == 0,
                waits,
                "{values} {calls_back}"
            );
        }
    }

    /// `v0` and `v1` live across a call on one arm of each of two branches,
    /// in blocks 1 and 4. With `crowded`, block 4 defines and reads `v2`
    /// instead of calling.
    fn two_calls_on_arms(rare: &[usize], crowded: bool) -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 3;
        code.blocks = Pool::default();
        let jump = |target| Terminator::Jump {
            target: BlockId::at(target),
            args: Range::EMPTY,
        };
        append(&mut code, &[], Some(VReg::at(0)));
        append(&mut code, &[], Some(VReg::at(1)));
        close(&mut code, 0, branch_on_v1(1, 2));
        for (calling, join) in [(1, 3), (4, 5)] {
            let start = code.order.len();
            if crowded && calling == 4 {
                append(&mut code, &[], Some(VReg::at(2)));
                append(&mut code, &[VReg::at(2)], None);
            } else {
                call(&mut code);
            }
            close(&mut code, start, jump(join));
            if calling == 1 {
                let start = code.order.len();
                close(&mut code, start, jump(join));
                close(&mut code, start, branch_on_v1(4, 5));
            }
        }
        let end = code.order.len();
        append(&mut code, &[VReg::at(0), VReg::at(1)], None);
        close(&mut code, end, Terminator::Halt);
        code.deferred = (0..code.blocks.len())
            .map(|block| rare.contains(&block))
            .collect();
        code
    }

    /// The blocks that store `value` ahead of its spills.
    fn blocks_storing(recorded: &Recorded<Two>, value: usize) -> Vec<usize> {
        (recorded.allocation.stores.iter())
            .filter(|store| store.value == VReg::at(value))
            .map(|store| recorded.liveness.block_at(store.at).index())
            .collect()
    }

    #[test]
    fn value_spilled_on_some_paths_is_stored_on_those() {
        for (rare, crowded) in [
            (&[][..], false),
            (&[1, 4], false),
            (&[][..], true),
            (&[1], true),
        ] {
            let recorded = allocate_recording(&two_calls_on_arms(rare, crowded)).unwrap();
            let stored = (0..2).map(|value| blocks_storing(&recorded, value));
            assert!(
                stored.clone().any(|blocks| blocks == [1, 4]),
                "{rare:?} {crowded}"
            );
            assert!(
                stored.clone().all(|blocks| !blocks.contains(&0)),
                "{rare:?} {crowded}"
            );
        }
    }

    /// A branch around block 1, which enters a loop that has no register for
    /// `v0`.
    #[test]
    fn value_spilled_in_a_loop_on_one_arm_is_stored_before_the_loop() {
        let mut code = defines_then_reads(0, &[]);
        code.values = 4;
        code.blocks = Pool::default();
        let jump = |target| Terminator::Jump {
            target: BlockId::at(target),
            args: Range::EMPTY,
        };
        append(&mut code, &[], Some(VReg::at(0)));
        append(&mut code, &[], Some(VReg::at(1)));
        close(&mut code, 0, branch_on_v1(1, 3));
        let before = code.order.len();
        append(&mut code, &[VReg::at(0)], None);
        close(&mut code, before, jump(2));
        let body = code.order.len();
        append(&mut code, &[VReg::at(0)], None);
        append(&mut code, &[], Some(VReg::at(2)));
        append(&mut code, &[], Some(VReg::at(3)));
        append(&mut code, &[VReg::at(2)], None);
        append(&mut code, &[VReg::at(3)], None);
        close(&mut code, body, branch_on_v1(2, 3));
        let after = code.order.len();
        append(&mut code, &[VReg::at(0)], None);
        close(&mut code, after, Terminator::Halt);
        let recorded = allocate_recording(&code).unwrap();
        assert_eq!(blocks_storing(&recorded, 0), [1]);
    }

    /// `v0` and `v1` live across a call on each arm of a branch.
    fn calls_on_both_arms() -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 2;
        code.blocks = Pool::default();
        let jump = Terminator::Jump {
            target: BlockId::at(3),
            args: Range::EMPTY,
        };
        append(&mut code, &[], Some(VReg::at(0)));
        append(&mut code, &[], Some(VReg::at(1)));
        close(&mut code, 0, branch_on_v1(1, 2));
        for _ in 0..2 {
            let start = code.order.len();
            call(&mut code);
            close(&mut code, start, jump);
        }
        let end = code.order.len();
        append(&mut code, &[VReg::at(0), VReg::at(1)], None);
        close(&mut code, end, Terminator::Halt);
        code
    }

    #[test]
    fn value_spilled_on_every_path_is_stored_where_defined() {
        let recorded = allocate_recording(&calls_on_both_arms()).unwrap();
        for value in 0..2 {
            assert_eq!(blocks_storing(&recorded, value), [0]);
        }
    }

    #[test]
    fn slot_read_without_its_store_is_rejected() {
        let code = two_calls_on_arms(&[], true);
        let flow = Flow::new(&code);
        let liveness = Liveness::build(&code, &flow).unwrap();
        let banks = preferred_banks(&code);
        let mut allocator = Allocator::new(&code, &liveness, &banks, &flow).unwrap();
        allocator.allocate_blocks(&flow).unwrap();
        let spills = allocator.place_spills(&flow);
        allocator.plan_edges(&spills).unwrap();
        allocator.stores(&spills).unwrap();
        let error = allocator.verify_slots_written(&[]).unwrap_err();
        assert!(error.contains("did not leave it in"), "{error}");
    }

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

    /// The exit starts with each value where the block that leads to it ends
    /// with it, so exiting the loop moves nothing.
    #[test]
    fn exit_before_loop_allocated_after_predecessor() {
        let code = exit_laid_out_first();
        let flow = Flow::new(&code);
        let liveness = Liveness::build(&code, &flow).unwrap();
        let order = allocation_order(&liveness, &flow, &code.deferred);
        assert_eq!(order, [0, 2, 3, 1]);
        let Recorded { allocation, .. } = allocate_recording(&code).unwrap();
        let out = allocation
            .edge_moves
            .iter()
            .find(|edge| edge.target == BlockId::at(1))
            .expect("the exit");
        assert!(out.moves.is_empty(), "{:?}", out.moves);
    }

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
        let head = code.order.len();
        close(&mut code, head, branch_on_v1(2, 4));
        let rare = code.order.len();
        close(&mut code, rare, jump(3));
        let join = code.order.len();
        append(&mut code, &[VReg::at(0)], None);
        let exit = if shape == Shape::Loop {
            branch_on_v1(1, 5)
        } else {
            jump(5)
        };
        close(&mut code, join, exit);
        let often = code.order.len();
        close(&mut code, often, jump(3));
        let end = code.order.len();
        append(&mut code, &[VReg::at(0), VReg::at(1)], None);
        close(&mut code, end, Terminator::Halt);
        code.deferred = vec![false, false, true, false, false, false];
        code
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Shape {
        Straight,
        Loop,
    }

    fn branch_on_v1(then_target: usize, else_target: usize) -> Terminator<Two> {
        Terminator::Branch {
            condition: VReg::at(1),
            allowed: RegSet(u64::MAX),
            then_target: BlockId::at(then_target),
            then_args: Range::EMPTY,
            else_target: BlockId::at(else_target),
            else_args: Range::EMPTY,
        }
    }

    /// A join whose only predecessor allocated so far runs rarely waits for
    /// its frequently taken predecessor, which is laid out after it.
    #[test]
    fn join_allocated_after_frequent_predecessor() {
        for shape in [Shape::Straight, Shape::Loop] {
            let code = rare_arm_first(shape);
            let flow = Flow::new(&code);
            let liveness = Liveness::build(&code, &flow).unwrap();
            let order = allocation_order(&liveness, &flow, &code.deferred);
            assert_eq!(order, [0, 1, 2, 4, 3, 5], "{shape:?}");
            let mut common = code.clone();
            common.deferred = Vec::new();
            let flow = Flow::new(&common);
            let liveness = Liveness::build(&common, &flow).unwrap();
            let order = allocation_order(&liveness, &flow, &common.deferred);
            assert_eq!(order, [0, 1, 2, 3, 4, 5], "{shape:?}");
            allocate_recording(&code).unwrap();
        }
    }

    fn loop_with_two_back_edges() -> Code<Two> {
        let mut code = defines_then_reads(0, &[]);
        code.values = 2;
        code.blocks = Pool::default();
        append(&mut code, &[], Some(VReg::at(0)));
        append(&mut code, &[], Some(VReg::at(1)));
        let jump = |target| Terminator::Jump {
            target: BlockId::at(target),
            args: Range::EMPTY,
        };
        close(&mut code, 0, jump(1));
        let head = code.order.len();
        close(&mut code, head, branch_on_v1(2, 3));
        let arm = code.order.len();
        append(&mut code, &[VReg::at(0)], None);
        close(&mut code, arm, jump(1));
        let other = code.order.len();
        close(&mut code, other, branch_on_v1(1, 4));
        let after = code.order.len();
        append(&mut code, &[VReg::at(0)], None);
        close(&mut code, after, Terminator::Halt);
        code
    }

    /// An arm that goes back is not an exit from the loop that the other arm
    /// closes, so what it reads is read within the loop.
    #[test]
    fn back_edges_sharing_head_form_one_loop() {
        let code = loop_with_two_back_edges();
        let flow = Flow::new(&code);
        let liveness = Liveness::build(&code, &flow).unwrap();
        let mut distances = Distances::new(&code, &liveness, &flow);
        let head = liveness.blocks[1].entry;
        distances.enter(&code, &liveness, &liveness.blocks[1]);
        let next = distances.next(head, VReg::at(0));
        assert!(next < distance::LOOP_EXIT_COST, "{next}");
    }

    /// B is free, but an instruction overwrites B before `v0` is read. So `v0`
    /// moves to memory once, rather than to B and then on again.
    #[test]
    fn evicted_value_avoids_clobbered_register() {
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
        let Recorded {
            liveness, states, ..
        } = allocate_recording(&code).unwrap();
        // After the instruction that overwrites B, `v0` is read in B.
        let overwritten = liveness.blocks[0].instructions[2].late.index();
        let in_b = (0..=overwritten).any(|at| {
            states.location(&liveness, Point(u32::try_from(at).unwrap()), VReg::at(0))
                == Some(Location::Register(Two::B))
        });
        assert!(!in_b);
    }

    /// `v2 = v0 op v1`, commutative, then reads of `v0`, `v2` and, where
    /// `read_right_again`, `v1`; where the allocator placed the result, and
    /// where `v1` was.
    fn commuted(read_right_again: bool) -> (Allocation<Two>, Location<Two>, Location<Two>) {
        let mut code = defines_then_reads(2, &[]);
        code.values = 3;
        code.blocks = Pool::default();
        let [left, right, result] = [VReg::at(0), VReg::at(1), VReg::at(2)];
        append(&mut code, &[left, right], Some(result));
        let tied = code.specs.len() - 2;
        code.specs[tied].constraint = Constraint::Tied(0);
        code.specs[tied + 1].constraint = Constraint::Commutes;
        let operation = code.order.len() - 1;
        append(&mut code, &[left], None);
        if read_right_again {
            append(&mut code, &[right], None);
        }
        append(&mut code, &[result], None);
        close(&mut code, 0, Terminator::Halt);
        let (_, allocation) = allocate(&code).unwrap();
        let id = code.order[operation];
        let written = allocation.results[id.index()].unwrap();
        let read = allocation.operands[code.instructions[id].operands.range()][1];
        (allocation, written, read)
    }

    /// Where the left operand is read again and the right is not, the
    /// result is written over the right, and nothing moves. Where both are
    /// read again, the result is written over neither.
    #[test]
    fn commutative_result_overwrites_the_operand_that_dies() {
        let (allocation, written, read) = commuted(false);
        assert_eq!(written, read);
        assert!(
            allocation.transitions.is_empty(),
            "{:?}",
            allocation.transitions
        );
        let (_, written, read) = commuted(true);
        assert_ne!(written, read);
    }

    /// The instruction overwrites a copy of `v0` in the register that was
    /// left free.
    #[test]
    fn tied_operand_leaves_live_value_in_place() {
        let mut code = defines_then_reads(1, &[]);
        code.values = 2;
        code.blocks = Pool::default();
        append(&mut code, &[VReg::at(0)], Some(VReg::at(1)));
        let tied = code.specs.len() - 1;
        code.specs[tied].constraint = Constraint::Tied(0);
        append(&mut code, &[VReg::at(0)], None);
        append(&mut code, &[VReg::at(1)], None);
        close(&mut code, 0, Terminator::Halt);
        let Recorded { allocation, .. } = allocate_recording(&code).unwrap();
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
