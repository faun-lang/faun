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

mod allocation;
#[cfg(test)]
mod banks_tests;
mod called;
mod code;
mod distance;
mod edges;
mod entry;
mod evict;
mod flow;
mod frames;
mod instruction;
mod liveness;
mod loops;
mod order;
mod placement;
mod preferences;
#[cfg(test)]
mod random_tests;
mod slots;
mod spills;
mod states;
#[cfg(test)]
mod tests;
mod verify;
mod written;

pub use allocation::*;
pub use code::*;
use entry::*;
use evict::*;
use flow::*;
use frames::*;
use instruction::*;
pub use liveness::*;
use order::*;
use placement::*;
use states::*;

use called::Called;
use distance::Distances;
use preferences::{Banks, preferred_banks};

use super::parallel_copy::{self, Move, Place};
use super::{FrameOrder, FrameSlot, FunctionId, RegSet, Register};
use barb::index::{Pool, Range, index};

index!(pub VReg, BlockId, InstId);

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

struct Placed<R> {
    operands: Vec<Location<R>>,
    sources: Vec<Location<R>>,
    results: Vec<Option<Location<R>>>,
    conditions: Vec<Option<Location<R>>>,
}

impl<R: Register> Placed<R> {
    fn new(code: &Code<R>) -> Self {
        let unset = Location::Spill(SpillSlot(0));
        Self {
            operands: vec![unset; code.operands.len()],
            sources: vec![unset; code.operands.len()],
            results: vec![None; code.instructions.len()],
            conditions: vec![None; code.blocks.len()],
        }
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

fn narrowest(homes: &[RegSet], registers: RegSet) -> usize {
    let room = |home: &RegSet| home.intersection(registers).len();
    homes.iter().map(room).min().unwrap_or(0)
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
            conditions: self.placed.conditions,
            transitions: self.transitions,
            occupancy: self.occupancy,
            edge_moves: self.edge_moves,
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
                self.put_in_some_register(condition, &protected, allowed)?;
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

    fn expire(&mut self, values: &[VReg]) {
        for &value in values {
            if !self.distances.needed(value) {
                self.placement.remove(value);
            }
        }
    }

    fn record(&mut self, point: Point) {
        let live = self.liveness.live(point);
        let occupied = self.placement.occupied;
        let spilled = live.len() > occupied.len();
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

    fn location(&self, point: Point, value: VReg) -> Result<Location<R>, String> {
        self.state(point)
            .and_then(|state| state.location(value))
            .ok_or_else(|| format!("v{} has no location at p{}", value.index(), point.index()))
    }
}

fn pressures(liveness: &Liveness) -> Vec<usize> {
    let most_live = |points: &BlockPoints| {
        let (start, end) = (points.entry.index(), points.terminator.index());
        (start..=end)
            .map(|at| liveness.live_at(at).len())
            .max()
            .unwrap_or(0)
    };
    liveness.blocks.iter().map(most_live).collect()
}

impl<R: Register> From<parallel_copy::PlanError<R>> for String {
    fn from(error: parallel_copy::PlanError<R>) -> Self {
        format!("edge copy cannot be planned: {error:?}")
    }
}
