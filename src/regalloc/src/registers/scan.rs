//! The walk that keeps each value in a register or in memory at every point.
//!
//! It takes one block at a time, in [`allocation_order`]. A block starts with
//! its values where the blocks before it left them ([`entry`]), adjusted
//! where it heads a loop ([`loops`]). Then each instruction brings its
//! operands into registers it accepts and puts its result in another
//! ([`instruction`]), displacing the values that are read furthest ahead
//! ([`choose`]).

mod choose;
mod entry;
mod instruction;
mod loops;
mod placement;

#[cfg(test)]
pub(super) use entry::SOON;

use super::called::{Called, Clobbers};
use super::distance::Distances;
use super::order::allocation_order;
use super::preferences::{Banks, Preferences, find_hazards, preferred_banks};
use super::states::{Spot, States};
use super::{BlockId, BlockPoints, Code, Constraint, Input, InstId, Point, Terminator, VReg};
use crate::{FunctionId, RegSet, Register};
use instruction::Reading;
use placement::Placement;

/// What the walk decided.
pub(super) struct Scanned<R> {
    pub(super) states: States<R>,
    /// Where each operand is read, indexed as in [`Code::operands`].
    pub(super) operands: Vec<Option<Spot<R>>>,
    /// Where each operand is just before that.
    pub(super) sources: Vec<Option<Spot<R>>>,
    pub(super) results: Vec<Option<Spot<R>>>,
    pub(super) conditions: Vec<Option<Spot<R>>>,
    /// The values moved at each point, by point and then by value.
    pub(super) shifts: Vec<Shift<R>>,
    pub(super) occupied: Vec<RegSet>,
    /// The values each function keeps in memory at some point, in the order
    /// they first went there.
    pub(super) spilled: Vec<Vec<VReg>>,
    /// What each instruction overwrites, where a call overwrites only what
    /// its callee turned out to write.
    pub(super) clobbers: Clobbers,
}

/// A value moves between instructions.
#[derive(Clone, Copy, Debug)]
pub(super) struct Shift<R> {
    pub(super) value: VReg,
    pub(super) at: Point,
    pub(super) from: Spot<R>,
    pub(super) to: Spot<R>,
}

/// # Errors
///
/// Returns an error when an instruction needs more registers than there are.
pub(super) fn scan<R: Register>(input: Input<'_, R>) -> Result<Scanned<R>, String> {
    let mut walk = Walk::new(input);
    let mut reading = Reading::default();
    let mut entered = None;
    for block in allocation_order(input.code, input.flow, &walk.wishes.heavy) {
        let owner = input.code.blocks[block].owner;
        if entered != Some(owner) {
            if let Some(finished) = entered.replace(owner) {
                walk.finish_function(finished);
            }
            walk.enter_function(owner);
        }
        walk.allocate_block(&input.liveness.blocks[block.index()], &mut reading)?;
    }
    Ok(walk.finish())
}

struct Walk<'a, R: 'static> {
    input: Input<'a, R>,
    wishes: Wishes<R>,
    distances: Distances,
    called: Called,
    /// The registers overwritten while each value is live, known once its
    /// function is entered. A register outside them can hold the value
    /// without a move.
    hazards: Vec<RegSet>,
    /// The function being allocated.
    function: FunctionId,
    now: Point,
    placement: Placement<R>,
    /// The registers that a value moved out of the way must not go to. There
    /// are some only while an instruction is allocated.
    busy: RegSet,
    scanned: Scanned<R>,
    /// Whether each value has been in memory.
    has_spilled: Vec<bool>,
}

/// What the code asks for, which the walk grants where it can.
struct Wishes<R> {
    /// The registers to assign.
    file: RegSet,
    preferences: Preferences<R>,
    banks: Banks,
    /// The fewest registers that any value may be kept in.
    narrowest: usize,
    /// The most values live at once in each block.
    pressure: Vec<usize>,
    /// The blocks that run seldom, or make a call that costs more than a few
    /// moves.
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
            // Set as each function is entered.
            function: FunctionId::at(0),
            now: Point(0),
            placement: Placement::new(code.values),
            busy: RegSet::EMPTY,
            scanned: Scanned {
                states: States::new(liveness),
                operands: vec![None; code.operands.len()],
                sources: vec![None; code.operands.len()],
                results: vec![None; code.instructions.len()],
                conditions: vec![None; code.blocks.len()],
                shifts: Vec::new(),
                occupied: vec![RegSet::EMPTY; liveness.points()],
                spilled: vec![Vec::new(); code.function_count()],
                clobbers: Clobbers::default(),
            },
            has_spilled: vec![false; code.values],
        }
    }

    fn finish(self) -> Scanned<R> {
        let mut scanned = self.scanned;
        scanned.clobbers = self.called.into_clobbers();
        // Blocks are not allocated in the order of their points.
        let point = |shift: &Shift<R>| shift.at.0;
        if !scanned.shifts.is_sorted_by_key(point) {
            scanned.shifts.sort_by_key(point);
        }
        scanned
    }

    fn enter_function(&mut self, function: FunctionId) {
        let Input { code, flow, .. } = self.input;
        self.function = function;
        self.called.enter(code, flow, function);
        find_hazards(
            self.input,
            self.called.clobbers(),
            function,
            &mut self.hazards,
        );
        let arriving = (flow.entries[function.index()].iter()).flat_map(|&entry| {
            (code.params(entry).iter().zip(code.param_specs(entry))).filter_map(|(&param, spec)| {
                match spec.constraint {
                    Constraint::Fixed(reg) => Some((reg, param)),
                    _ => None,
                }
            })
        });
        self.placement.enter_function(arriving);
    }

    fn finish_function(&mut self, function: FunctionId) {
        let Input { code, flow, .. } = self.input;
        self.called
            .finish(code, flow, function, self.placement.written());
    }

    fn allocate_block(
        &mut self,
        layout: &'a BlockPoints,
        reading: &mut Reading<R>,
    ) -> Result<(), String> {
        let Input { code, liveness, .. } = self.input;
        self.distances.enter(code, liveness, layout);
        self.now = layout.entry;
        self.inherit(layout);
        self.prepare_loop(layout);
        self.place_entry(layout)?;
        self.expire(code.params(layout.block));
        for points in &layout.instructions {
            self.allocate_instruction(points, reading)?;
        }
        self.allocate_terminator(layout)?;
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
                let reg = self.put_in_some_register(condition, &[], allowed)?;
                self.scanned.conditions[layout.block.index()] = Some(Spot::Register(reg));
            }
            Terminator::Return {
                values, registers, ..
            } => {
                let values = code.args(values);
                for (at, (&value, &reg)) in values.iter().zip(registers).enumerate() {
                    self.put_in_register(value, reg, &values[..at])?;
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

    /// Where `value`, which is live, is now.
    fn spot(&self, value: VReg) -> Result<Spot<R>, String> {
        (self.placement.get(value))
            .ok_or_else(|| format!("v{} is read before it is written", value.index()))
    }

    /// Frees the places of those of `values` that nothing reads again.
    fn expire(&mut self, values: &[VReg]) {
        for &value in values {
            if !self.distances.needed(value) {
                self.placement.remove(value);
            }
        }
    }

    /// Records a point where a block starts or ends, which its edges read.
    fn record_boundary(&mut self, point: Point) {
        self.record_moves(point);
        self.record_state(point);
    }

    /// Records a point of an instruction. Only the verifier and the tests
    /// look at where the values are there.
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
