//! Chooses a register or memory for each live value at every point.
//!
//! The scan allocates one block at a time, in [`allocation_order`]. [`entry`]
//! starts a block with its values where a predecessor left them, and
//! [`loops`] adjusts this for a block that starts a loop. [`instruction`]
//! then goes through the block. It puts each instruction's operands in
//! registers that the instruction allows, and picks a register for its
//! result. When none is free, [`choose`] spills the value whose next read is
//! furthest away.

mod choose;
mod entry;
mod instruction;
mod loops;
mod placement;

#[cfg(test)]
pub(super) use entry::SOON;

use barb::index::Range;

use super::called::{Called, Clobbers};
use super::distance::Distances;
use super::order::allocation_order;
use super::preferences::{Banks, Preferences, find_hazards, preferred_banks};
use super::states::{Spot, States};
use super::{BlockId, BlockPoints, Code, Constraint, Input, InstId, Point, Terminator, VReg};
use crate::{FunctionId, RegSet, Register};
use choose::Avoid;
use entry::Entry;
use instruction::Reading;
use placement::Placement;

/// The result of the scan.
pub(super) struct Scanned<R> {
    pub(super) states: States<R>,
    /// The place that each operand is read from, indexed like
    /// [`Code::operands`].
    pub(super) operands: Vec<Option<Spot<R>>>,
    /// The place of each operand just before its instruction.
    pub(super) sources: Vec<Option<Spot<R>>>,
    pub(super) results: Vec<Option<Spot<R>>>,
    pub(super) conditions: Vec<Option<Spot<R>>>,
    /// Each block writes one run of moves, sorted by point then value.
    /// The scan visits blocks in allocation order. Spill placement reads
    /// the runs in program order.
    shifts: Vec<Shift<R>>,
    runs: Vec<Range>,
    pub(super) occupied: Vec<RegSet>,
    /// The values of each function that are ever spilled, in the order they
    /// are first spilled. This includes a value that was back in a register
    /// by the next point.
    pub(super) spilled: Vec<Vec<VReg>>,
    /// The registers that each instruction overwrites, apart from its scratch
    /// registers. A call's set leaves out registers that its callee is known
    /// not to use.
    pub(super) clobbers: Clobbers,
}

impl<R> Scanned<R> {
    pub(super) fn shifts_in(&self, block: BlockId) -> &[Shift<R>] {
        &self.shifts[self.runs[block.index()].range()]
    }

    pub(super) const fn shift_count(&self) -> usize {
        self.shifts.len()
    }
}

/// A move of a value between instructions.
#[derive(Clone, Copy, Debug)]
pub(super) struct Shift<R> {
    pub(super) value: VReg,
    pub(super) at: Point,
    pub(super) from: Spot<R>,
    pub(super) to: Spot<R>,
}

impl<R> Shift<R> {
    pub(super) const fn is_to_memory(&self) -> bool {
        matches!((&self.from, &self.to), (Spot::Register(_), Spot::Memory))
    }
}

/// # Errors
///
/// Returns an error when an instruction needs more registers than there are.
pub(super) fn scan<R: Register>(input: Input<'_, R>) -> Result<Scanned<R>, String> {
    let mut walk = Walk::new(input);
    let mut reading = Reading::default();
    let mut entry = Entry::new();
    let order = allocation_order(input.code, input.flow, &walk.wishes.heavy);
    for &function in input.flow.groups.iter().flatten() {
        let written = walk.enter_function(function);
        for &block in &order[function.index()] {
            walk.allocate_block(
                &input.liveness.blocks[block.index()],
                &mut entry,
                &mut reading,
            )?;
        }
        walk.called
            .finish(function, written.union(walk.placement.written()));
    }
    Ok(walk.finish())
}

struct Walk<'a, R: 'static> {
    input: Input<'a, R>,
    wishes: Wishes<R>,
    distances: Distances,
    called: Called,
    /// The registers that are overwritten while each value is live, filled in
    /// when its function is entered. A value can stay in any other register
    /// for its whole life.
    hazards: Vec<RegSet>,
    /// The function being allocated.
    function: FunctionId,
    now: Point,
    placement: Placement<R>,
    scanned: Scanned<R>,
    /// Whether each value is in `scanned.spilled` already.
    has_spilled: Vec<bool>,
}

/// Facts about the code that are computed before the scan starts, and the
/// allocatable registers.
struct Wishes<R> {
    /// The allocatable registers.
    file: RegSet,
    preferences: Preferences<R>,
    banks: Banks,
    /// The number of registers in the smallest set of `banks.homes`.
    narrowest: usize,
    /// The greatest number of values that are live at once in each block.
    pressure: Vec<usize>,
    /// Whether each block rarely runs or contains a call that overwrites most
    /// registers.
    heavy: Vec<bool>,
}

impl<R: Register> Wishes<R> {
    fn new(input: Input<'_, R>) -> Self {
        let code = input.code;
        let banks = preferred_banks(code);
        let file = RegSet::of(&code.registers);
        let room = |home: &RegSet| home.intersection(file).len();
        let most_live = |points: &BlockPoints| {
            (points.entry.index()..=points.terminator.index())
                .map(|at| input.liveness.live_at(at).len())
                .max()
                .unwrap_or(0)
        };
        Self {
            file,
            preferences: Preferences::new(code),
            narrowest: banks.homes.iter().map(room).min().unwrap_or(0),
            banks,
            pressure: input.liveness.blocks.iter().map(most_live).collect(),
            heavy: heavy_blocks(code, file),
        }
    }
}

fn heavy_blocks<R: Register>(code: &Code<R>, file: RegSet) -> Vec<bool> {
    let overwrites_most =
        |&id: &InstId| code.instructions[id].clobbers.intersection(file).len() > file.len() / 2;
    (code.blocks.ids())
        .map(|id| {
            code.deferred.get(id.index()).copied().unwrap_or(false)
                || code.instructions_in(id).iter().any(overwrites_most)
        })
        .collect()
}

impl<'a, R: Register> Walk<'a, R> {
    fn new(input: Input<'a, R>) -> Self {
        let Input {
            code,
            flow,
            liveness,
        } = input;
        Self {
            input,
            wishes: Wishes::new(input),
            distances: Distances::new(code, liveness, flow),
            called: Called::new(code),
            hazards: vec![RegSet::EMPTY; code.values],
            // `enter_function` sets this.
            function: FunctionId::at(0),
            now: Point(0),
            placement: Placement::new(code.values),
            scanned: Scanned {
                states: States::new(liveness),
                operands: vec![None; code.operands.len()],
                sources: vec![None; code.operands.len()],
                results: vec![None; code.instructions.len()],
                conditions: vec![None; code.blocks.len()],
                shifts: Vec::new(),
                runs: vec![Range::EMPTY; code.blocks.len()],
                occupied: vec![RegSet::EMPTY; liveness.points()],
                spilled: vec![Vec::new(); flow.functions.len()],
                clobbers: Clobbers::default(),
            },
            has_spilled: vec![false; code.values],
        }
    }

    fn finish(self) -> Scanned<R> {
        let mut scanned = self.scanned;
        scanned.clobbers = self.called.into_clobbers();
        scanned
    }

    fn enter_function(&mut self, function: FunctionId) -> RegSet {
        let Input { code, flow, .. } = self.input;
        self.function = function;
        let written = find_hazards(self.input, &mut self.called, function, &mut self.hazards);
        let arriving = (flow.entries[function.index()].iter()).flat_map(|&entry| {
            (code.params(entry).iter().zip(code.param_specs(entry))).filter_map(|(&param, spec)| {
                match spec.constraint {
                    Constraint::Fixed(reg) => Some((reg, param)),
                    _ => None,
                }
            })
        });
        self.placement.enter_function(arriving);
        written
    }

    fn allocate_block(
        &mut self,
        layout: &'a BlockPoints,
        entry: &mut Entry<R>,
        reading: &mut Reading<R>,
    ) -> Result<(), String> {
        let Input { code, liveness, .. } = self.input;
        let start = self.scanned.shifts.len();
        self.distances.enter(code, liveness, layout);
        self.now = layout.entry;
        self.inherit(layout, entry);
        self.prepare_loop(layout);
        self.place_entry(layout, entry)?;
        self.expire(code.params(layout.block));
        for points in &layout.instructions {
            self.allocate_instruction(points, reading)?;
        }
        self.allocate_terminator(layout)?;
        self.scanned.runs[layout.block.index()] =
            Range::of(start, self.scanned.shifts.len() - start);
        self.distances.clear(liveness, layout.terminator);
        for value in liveness.live(layout.terminator).iter() {
            self.placement.remove(value);
        }
        Ok(())
    }

    fn allocate_terminator(&mut self, layout: &BlockPoints) -> Result<(), String> {
        let code = self.input.code;
        let terminator = code.blocks[layout.block].terminator;
        self.now = layout.terminator;
        match terminator {
            Terminator::Branch {
                condition, allowed, ..
            } => {
                let reg = self.put_in_some_register(condition, allowed, Avoid::default())?;
                self.scanned.conditions[layout.block.index()] = Some(Spot::Register(reg));
            }
            Terminator::Return {
                values, registers, ..
            } => {
                let mut avoid = Avoid::default();
                for (&value, &reg) in code.args(values).iter().zip(registers) {
                    self.put_in_register(value, reg, avoid)?;
                    avoid.kept.insert(reg);
                }
            }
            Terminator::Jump { .. } | Terminator::Halt => {}
        }
        for at in terminator.operands() {
            let spot = self.spot(code.operands[at])?;
            self.scanned.operands[at] = Some(spot);
            self.scanned.sources[at] = Some(spot);
        }
        self.record_boundary(layout.terminator);
        Ok(())
    }

    /// The current place of `value`, which must be live.
    fn spot(&self, value: VReg) -> Result<Spot<R>, String> {
        (self.placement.get(value))
            .ok_or_else(|| format!("v{} is read before it is written", value.index()))
    }

    /// Frees the registers of the given values that aren't read again.
    fn expire(&mut self, values: &[VReg]) {
        for &value in values {
            if !self.distances.needed(value) {
                self.placement.remove(value);
            }
        }
    }

    /// Records the state at the start or end of a block, which
    /// [`edges`](super::edges) reads.
    fn record_boundary(&mut self, point: Point) {
        self.record_moves(point);
        self.record_state(point);
    }

    /// Records the moves at a point of an instruction. The state there is
    /// only recorded for the verifier and the tests.
    fn record_within(&mut self, point: Point) {
        self.record_moves(point);
        if cfg!(any(debug_assertions, test)) {
            self.record_state(point);
        }
    }

    fn record_moves(&mut self, point: Point) {
        self.scanned.occupied[point.index()] = self.placement.occupied();
        self.placement.take_shifts(point, &mut self.scanned.shifts);
    }

    fn record_state(&mut self, point: Point) {
        let live = self.input.liveness.live(point);
        let spots = live
            .iter()
            .map(|value| (self.placement.get(value)).expect("every live value has a place"));
        self.scanned.states.record(point, spots);
    }

    fn is_allocated(&self, block: BlockId) -> bool {
        let Input { liveness, .. } = self.input;
        let end = liveness.blocks[block.index()].terminator;
        self.scanned.states.at(liveness, end).is_some()
    }
}
