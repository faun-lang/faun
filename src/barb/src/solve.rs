//! [`solve`] computes value bounds for a [`Numeric`] program.
//!
//! The caller supplies the [`Orders`] used for packs of related values.
//! Recursive call groups stabilize before their callers are revisited.
//! A finite set of widening thresholds ensures convergence.

use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;

use super::domain::{Bound, Constraint, INFINITE, Orders};
use super::numeric::{
    Block, Call, CallRecognition, Evaluation, Field, FieldBinding, Function, Kind, Numeric,
    ParameterTest, SlotBounds, Term, Test,
};
use super::packs::{Layout, LayoutContext, Recursion};
use crate::Bounds;

mod counted_result;
mod extents;
mod radix;
mod schedule;
mod shared;
mod state;
mod steps;
#[cfg(test)]
pub(super) mod tests;
mod walk;

use schedule::{Schedule, Waiting};
use state::{Record, Scope, Shape, State};
use steps::{Loop, Passed};
use walk::{Scratch, walk};

const WIDEN: usize = 8;

/// A solve that only climbs widens sooner: what it is for, a field's width,
/// rounds a bound up to a word anyway. Widening after two growths, not
/// eight, took 1% off png's build and 2% off gzip's, and changed one width
/// in gzip, whose image got smaller.
const CLIMBED_WIDEN: usize = 2;

/// The walks, for each definition and besides, after which every bound
/// that grows is widened. The programs in this repository take under
/// twenty walks a definition.
const WALKS_PER_FUNCTION: usize = 256;
const WALKS: usize = 1024;

/// Widening everything settles in a number of walks the thresholds bound,
/// unless a stored bound is replaced by one that does not contain it.
const WIDENED_WALKS: usize = 4;

/// Each narrowing pass propagates a tighter bound one call further.
const NARROWINGS: usize = 8;

/// Small countdowns are specialized once per step.
/// See `walk::FunctionWalk::try_specialize_call`.
const COUNTED: u64 = 16;

const SPECIALIZATION_BUDGET: usize = 64;

/// Specialized narrowing starts from the bounds found without specialization.
const SPECIALIZATION_PASSES: usize = 3;

/// Passes after those, each holding what the last held and what it found,
/// until one finds nothing more.
const JOINED_PASSES: usize = 8;

/// Joining a known bound replaces this sentinel.
const UNSAID: Bound = -INFINITE;

/// The check that every reaching context proves unnecessary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Check {
    Subtraction,
    Replacement,
    /// The dividend is below the divisor: the remainder is the dividend
    /// and the quotient zero.
    Division,
}

/// Unreachable values are `None` or [`Bounds::NOTHING`].
#[derive(Debug, Default)]
pub(super) struct Solution {
    /// These bounds are indexed by Barb term.
    pub terms: Vec<Bounds>,
    /// Scrutinee bounds are indexed by Barb term.
    pub matched: Vec<Bounds>,
    /// Argument bounds are indexed by Barb call or constructor term.
    pub arguments: Vec<Vec<Bounds>>,
    /// `None` means some inputs are missing or their bounds are infeasible.
    pub parameter_bounds: Vec<Option<Vec<Bounds>>>,
    pub result_bounds: Vec<Option<Bounds>>,
    pub slots: Vec<Option<Bounds>>,
    pub omitted: Vec<Option<Check>>,
    /// Whether a definition moves some count down at every call to itself.
    pub counts_down: Vec<bool>,
    /// Visits are counted during widening.
    #[cfg(test)]
    pub walks: Vec<usize>,
}

#[must_use]
pub(super) fn solve(numeric: &Numeric) -> Solution {
    solve_within(numeric, walk_limit(numeric)).unwrap_or_else(|NotSettled| {
        panic!("bounds did not settle: a stored bound was replaced by one not containing it")
    })
}

const fn walk_limit(numeric: &Numeric) -> usize {
    numeric.functions.len() * WALKS_PER_FUNCTION + WALKS
}

/// Field layout needs only the slots built during climbing. It never reads
/// term bounds or call arguments, so skip recording them and the final walk.
pub(super) fn solve_fields(numeric: &Numeric) -> Vec<Option<Bounds>> {
    let plan = Plan::build(numeric, Purpose::Fields);
    climb_fields(numeric, &plan, 0).fields
}

/// The climb has reached a conservative fixed point. Only revisit
/// callers of interest, without narrowing or recording term proofs.
pub(super) fn solve_calls(numeric: &Numeric, callers: &[usize]) -> Vec<Vec<Bounds>> {
    let plan = Plan::build(numeric, Purpose::Fields);
    let stored = climb_fields(numeric, &plan, 0);
    let mut arguments = vec![Vec::new(); numeric.terms];
    let mut fresh = Vec::new();
    let mut scratch = Scratch::default();
    for &at in callers {
        fresh.clear();
        walk(numeric, &plan, &stored, at, Some(&mut fresh), &mut scratch);
        record_arguments(&mut arguments, &fresh);
    }
    arguments
}

fn climb_fields(numeric: &Numeric, plan: &Plan, terms: usize) -> Propagation {
    let mut stored = Propagation::start(numeric, plan, terms);
    stored.grown.patience = walk_limit(numeric);
    stored.grown.widen = CLIMBED_WIDEN;
    climb(numeric, plan, &mut stored).expect("field bounds did not settle");
    stored
}

#[derive(Debug, PartialEq, Eq)]
struct NotSettled;

/// [`solve`], widening every bound that grows after `walks` walks, and
/// stopping [`WIDENED_WALKS`] times as many after that.
fn solve_within(numeric: &Numeric, walks: usize) -> Result<Solution, NotSettled> {
    let plan = Plan::new(numeric);
    let mut climbed = Propagation::start(numeric, &plan, numeric.terms);
    climbed.grown.patience = walks;
    climb(numeric, &plan, &mut climbed)?;

    // Narrowing can recover bounds lost to widening, such as a divisor's
    // upper bound on the remainder. Keep the climb itself for fallback.
    climbed.phase = Phase::Narrowing;
    let (mut stored, settled) = narrow(numeric, &plan, &climbed, NARROWINGS);
    // A walk apart needs a first call from outside the countdown. Without
    // one, specialization would repeat the pass that just settled.
    let candidates = || {
        let walks = plan.walked.borrow();
        walks
            .iter()
            .flatten()
            .any(|walk| walk.result.found.can_specialize)
    };
    stored.phase = Phase::Specializing;
    if (!settled || candidates())
        && let Some(mut specialized) = specialized(numeric, &plan, &stored)
        && let Some(solution) = finished(numeric, &plan, &mut specialized, LastWalk::Checked)
    {
        return Ok(solution);
    }
    stored.phase = Phase::Narrowing;
    if let Some(solution) = finished(numeric, &plan, &mut stored, LastWalk::Checked) {
        return Ok(solution);
    }
    // Narrowing that has not settled can hold less than a call passes.
    // Climbing on from it holds that again and keeps the rest it narrowed.
    stored.phase = Phase::Widening;
    let resumed = climb(numeric, &plan, &mut stored).map_or(climbed, |()| stored);
    Ok(trusted(numeric, &plan, resumed))
}

fn trusted(numeric: &Numeric, plan: &Plan, mut stored: Propagation) -> Solution {
    finished(numeric, plan, &mut stored, LastWalk::Trusted).expect("a trusted walk is kept")
}

/// Whether [`finished`] checks the last walk against what it read.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LastWalk {
    Checked,
    /// Climbing stops only where a walk finds nothing more.
    Trusted,
}

/// Each pass reads its predecessor and builds fresh bounds. Borrow the
/// initial bounds so the caller still has them if the checks fail.
fn narrow(
    numeric: &Numeric,
    plan: &Plan,
    start: &Propagation,
    passes: usize,
) -> (Propagation, bool) {
    let mut current = None;
    let mut spare = None;
    let mut pass = 0;
    loop {
        pass += 1;
        let previous = current.as_ref().unwrap_or(start);
        let next = narrowed(numeric, plan, previous, spare);
        let settled = next == *previous;
        if settled || pass >= passes {
            return (next, settled);
        }
        spare = current.replace(next);
    }
}

/// `general` made tighter by walking small counted calls apart, where that
/// settles. Unsettled, a call walked apart in one pass and joined in the
/// next is in neither the callee's entry nor its walks apart, so passes go
/// on holding what each found until one finds nothing new.
fn specialized(numeric: &Numeric, plan: &Plan, general: &Propagation) -> Option<Propagation> {
    // Specialization starts from stable bounds because its tighter results
    // can take many passes to propagate.
    let (mut stored, settled) = narrow(numeric, plan, general, SPECIALIZATION_PASSES);
    if settled {
        return Some(stored);
    }
    let mut spare = None;
    for _ in 0..JOINED_PASSES {
        let next = narrowed(numeric, plan, &stored, spare);
        if !stored.join(&next) {
            return Some(stored);
        }
        spare = Some(next);
    }
    None
}

/// Collect the final arguments and differences. A checked solution must
/// still hold everything the walks pass, build and return.
/// Take the solution from the stored bounds only after every check passes.
fn finished(
    numeric: &Numeric,
    plan: &Plan,
    stored: &mut Propagation,
    last: LastWalk,
) -> Option<Solution> {
    // The walks kept so far recorded no arguments. One kept from here on has.
    plan.kept.borrow_mut().fill_with(Vec::new);
    let mut arguments = vec![Vec::new(); numeric.terms];
    let (mut apart, mut fresh, mut scratch) = (Vec::new(), Vec::new(), Scratch::default());
    let mut proofs = vec![Proof::default(); numeric.terms];
    for at in 0..numeric.functions.len() {
        let cached = plan.final_walk(at, stored, last);
        let walked;
        let result = if let Some(cached) = &cached {
            record_arguments(&mut arguments, &cached.arguments);
            &cached.result
        } else {
            fresh.clear();
            let Some(WalkResult { computed, found }) =
                walk(numeric, plan, stored, at, Some(&mut fresh), &mut scratch)
            else {
                continue;
            };
            record_arguments(&mut arguments, &fresh);
            let mut found = flattened(found);
            apart.append(&mut found.apart);
            walked = WalkResult { computed, found };
            &walked
        };
        if last == LastWalk::Checked && !stored.holds(plan, at, result.computed, &result.found) {
            return None;
        }
        record_proofs(&mut proofs, &result.found.written);
    }
    let summaries = summaries(plan, stored, apart);
    Some(Solution {
        terms: std::mem::take(&mut stored.terms),
        matched: std::mem::take(&mut stored.matched),
        arguments,
        slots: std::mem::take(&mut stored.fields),
        omitted: proofs.iter().map(|p| p.omitted).collect(),
        #[cfg(test)]
        walks: plan.walks.take(),
        ..summaries
    })
}

fn record_arguments(arguments: &mut [Vec<Bounds>], passed: &[Argument]) {
    for &Argument {
        expr,
        param,
        bounds,
    } in passed
    {
        let values = &mut arguments[expr];
        if param == values.len() {
            values.push(bounds);
        } else {
            values[param] = values[param].or(bounds);
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Proof {
    omitted: Option<Check>,
    checked: bool,
}

// Keep a proof only when every context reaching the expression agrees.
// A general call counts too.
fn record_proofs(proofs: &mut [Proof], found: &[RecordedBounds]) {
    for &record in found {
        match record {
            RecordedBounds::Check { expr, omitted } => {
                let proof = &mut proofs[expr];
                agree(&mut proof.checked, &mut proof.omitted, omitted);
            }
            RecordedBounds::Term { .. } | RecordedBounds::Scrutinee { .. } => {}
        }
    }
}

fn agree<T: Eq>(seen: &mut bool, value: &mut Option<T>, next: Option<T>) {
    if !*seen {
        *value = next;
        *seen = true;
    } else if *value != next {
        *value = None;
    }
}

fn general_parameters(plan: &Plan, stored: &Propagation) -> Vec<Option<Vec<Bounds>>> {
    let mut starts = plan.started.borrow_mut();
    stored
        .entries
        .iter()
        .enumerate()
        .map(|(at, entry)| {
            let initial = starts[at]
                .take()
                .filter(|cached| cached.entry == *entry)
                .map(|cached| cached.state)
                .or_else(|| started(&plan.layouts[at], entry))?;
            let InitialState::Reachable { state, .. } = initial else {
                return None;
            };
            let mut values = state.values.to_vec();
            plan.bound_ordered_parameters(at, entry, &mut values);
            Some(values)
        })
        .collect()
}

/// What each definition is passed and returns, by its general entry and
/// result and each walk apart, and whether it counts down.
fn summaries(plan: &Plan, stored: &Propagation, apart: Vec<SpecializedCall>) -> Solution {
    let mut parameter_bounds = general_parameters(plan, stored);
    let mut result_bounds = stored.results.clone();
    for SpecializedCall {
        callee: at,
        arguments: taken,
        result: computed,
    } in apart
    {
        parameter_bounds[at] = Some(match parameter_bounds[at].take() {
            Some(stored) => stored.iter().zip(&taken).map(|(a, b)| a.or(*b)).collect(),
            None => taken,
        });
        result_bounds[at] = Some(result_bounds[at].map_or(computed, |stored| stored.or(computed)));
    }
    let counts_down = (plan.loops.iter())
        .map(|stepping| stepping.as_ref().is_some_and(Loop::counts_down))
        .collect();
    Solution {
        parameter_bounds,
        result_bounds,
        counts_down,
        ..Solution::default()
    }
}

/// Walk every definition until nothing it reads grows, recursive call
/// groups first so that callers are not revisited at each step.
fn climb(numeric: &Numeric, plan: &Plan, stored: &mut Propagation) -> Result<(), NotSettled> {
    let schedule = &plan.schedule;
    let count = schedule.order.len();
    let mut scratch = Scratch::default();
    let mut waiting = schedule.start();
    let mut after = 0;
    while let Some(mut slot) = waiting.take(after..count).or_else(|| {
        stored.grown.sweep += 1;
        waiting.take(0..after)
    }) {
        let at = schedule.order[slot];
        let rank = plan.rank[at];
        let Some(group) = &schedule.repeat[rank] else {
            stored.grown.walk()?;
            once(numeric, plan, stored, at, &mut waiting, &mut scratch);
            after = slot + 1;
            continue;
        };
        stored.grown.enter(rank);
        loop {
            stored.grown.walk()?;
            let member = schedule.order[slot];
            once(numeric, plan, stored, member, &mut waiting, &mut scratch);
            let next = waiting.take(slot + 1..group.end).or_else(|| {
                stored.grown.again();
                waiting.take(group.start..slot + 1)
            });
            let Some(next) = next else { break };
            slot = next;
        }
        stored.grown.round = None;
        after = group.end;
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Widening,
    Narrowing,
    Specializing,
}

struct CachedWalk {
    phase: Phase,
    entry: Entry,
    read: Read,
    result: WalkResult,
    arguments: Vec<Argument>,
}

struct Argument {
    expr: usize,
    param: usize,
    bounds: Bounds,
}

struct DependencyGraph<'a> {
    result_dependencies: &'a [Vec<usize>],
    slots_read: &'a [Vec<usize>],
    counts_down: &'a [Vec<usize>],
}

#[derive(Clone, Copy)]
struct Known<'a> {
    results: &'a [Option<Bounds>],
    result_shape: &'a [Shape],
    fields: &'a [Option<Bounds>],
    entries: &'a [Entry],
}

#[derive(Clone)]
enum InitialState {
    Reachable { state: State, scope: Scope },
    Infeasible,
}

#[derive(Clone)]
struct CachedStart {
    entry: Entry,
    state: InitialState,
}

struct WalkResult {
    computed: Bounds,
    found: Found,
}

impl<'a> From<&'a Propagation> for Known<'a> {
    fn from(stored: &'a Propagation) -> Self {
        Self {
            results: &stored.results,
            result_shape: &stored.result_shape,
            fields: &stored.fields,
            entries: &stored.entries,
        }
    }
}

impl WalkResult {
    fn bounds(computed: Bounds) -> Self {
        Self {
            computed,
            found: Found::default(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Purpose {
    Fields,
    Bounds,
}

struct Plan {
    layouts: Vec<Layout>,
    rank: Vec<usize>,
    schedule: Schedule,
    callers: Vec<Vec<usize>>,
    readers: Vec<Vec<usize>>,
    /// Small countdowns can specialize functions with no mutual recursion.
    /// See `walk::FunctionWalk::try_specialize_call`.
    counts_down: Vec<Vec<usize>>,
    reads: Vec<Reads>,
    /// Where a definition steps its parameters, their closed forms.
    loops: Vec<Option<Loop>>,
    counted_results: Vec<Option<counted_result::Length>>,
    digit_builds: Vec<Option<radix::Radix>>,
    extents: extents::Extents,
    /// Cached narrowing results require unchanged dependencies.
    walked: RefCell<Vec<Option<Rc<CachedWalk>>>>,
    specialized_sites: RefCell<Vec<bool>>,
    /// Specialization results require unchanged dependencies.
    kept: RefCell<Vec<Vec<Rc<Kept>>>>,
    thresholds: Thresholds,
    /// Caching the start state avoids repeatedly closing unchanged inputs.
    /// Closure costs cubic time in each pack's size.
    started: RefCell<Vec<Option<CachedStart>>>,
    #[cfg(test)]
    walks: RefCell<Vec<usize>>,
}

impl Plan {
    fn bound_ordered_parameters(&self, at: usize, entry: &Entry, values: &mut [Bounds]) {
        if let Some(stepping) = &self.loops[at] {
            for (pair, starting) in stepping.pairs.iter().zip(&entry.induction) {
                if let Some(starting) = starting {
                    pair.bound_ordered_parameters(starting, values);
                }
            }
        }
    }

    fn new(numeric: &Numeric) -> Self {
        Self::build(numeric, Purpose::Bounds)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "the call graph, its rounds, the readers of each slot and each definition's packs, in one pass"
    )]
    fn build(numeric: &Numeric, purpose: Purpose) -> Self {
        let count = numeric.functions.len();
        let Uses {
            calls,
            mut callers,
            mut readers,
            result_dependencies,
        } = Uses::of(numeric);
        let rounds = super::calls::rounds(&calls);
        let mut rank = vec![0; count];
        let mut recursive = vec![false; count];
        let bounds = purpose == Purpose::Bounds;
        let mut counts_down = vec![Vec::new(); count];
        for (at, members) in rounds.iter().enumerate() {
            for id in members {
                rank[id.index()] = at;
                recursive[id.index()] = members.len() > 1 || calls[id.index()].contains(id);
                if bounds
                    && members.len() == 1
                    && recursive[id.index()]
                    && let Evaluation::Body(body) = &numeric.functions[id.index()].evaluation
                {
                    counts_down[id.index()] =
                        counted(body, id.index(), numeric.functions[id.index()].counts.len());
                }
            }
        }
        for each in &mut readers {
            each.sort_unstable();
            each.dedup();
        }
        let reads = if bounds {
            let mut slots_read = vec![Vec::new(); count];
            for (slot, each) in readers.iter().enumerate() {
                for &reader in each {
                    slots_read[reader].push(slot);
                }
            }
            let dependencies = DependencyGraph {
                result_dependencies: &result_dependencies,
                slots_read: &slots_read,
                counts_down: &counts_down,
            };
            (0..count).map(|at| Reads::of(at, &dependencies)).collect()
        } else {
            Vec::new()
        };
        let caps = steps::Caps {
            pushed: numeric.pushed,
            length: numeric.length,
            counts: numeric.counts,
        };
        // The interval solve only picks field widths. There the closed forms'
        // tighter bounds made callers climb longer than they saved: png took
        // 0.7% longer to build, for images 0.4% smaller.
        let loops: Vec<_> = numeric
            .functions
            .iter()
            .enumerate()
            .map(|(at, function)| match &function.evaluation {
                Evaluation::Body(body) if calls[at].contains(&super::FnId::at(at)) => {
                    steps::stepped(body, at, function.counts.len(), caps, numeric)
                }
                _ => None,
            })
            .collect();
        let counted_results = counted_result::summaries(numeric, &rounds, &recursive, &loops);
        let extents = if walk::has_coordinates(numeric) {
            extents::solve(numeric, &counted_results, &callers, &loops)
        } else {
            extents::Extents::default()
        };
        let result_parameters: Vec<_> = counted_results
            .iter()
            .zip(&numeric.functions)
            .map(|(length, function)| {
                if matches!(function.evaluation, Evaluation::Capped(_)) {
                    Some(0)
                } else {
                    length
                        .as_ref()
                        .and_then(counted_result::Length::related_to)
                        .map(|(param, _)| param)
                }
            })
            .collect();
        let mut layouts: Vec<_> = numeric
            .functions
            .iter()
            .enumerate()
            .map(|(at, function)| match &function.evaluation {
                Evaluation::Body(body) if bounds => super::packs::layout(
                    function,
                    body,
                    LayoutContext {
                        id: at,
                        result_parameters: &result_parameters,
                        rounds: &rank,
                        recursion: if recursive[at] {
                            Recursion::Recursive
                        } else {
                            Recursion::Acyclic
                        },
                    },
                    &numeric.functions,
                ),
                _ => Layout::default(),
            })
            .collect();
        if let Some(length) = numeric.length {
            for &(at, param) in &numeric.sequence_params {
                layouts[at].lists.push((param, length));
            }
        }
        for each in &mut callers {
            each.sort_unstable();
            each.dedup();
        }
        Self {
            layouts,
            rank,
            schedule: Schedule::new(&rounds, &recursive),
            callers,
            readers,
            counts_down,
            reads,
            loops,
            counted_results,
            digit_builds: if numeric.text_lengths {
                radix::Radix::learn(numeric)
            } else {
                Vec::new()
            },
            extents,
            walked: RefCell::new(vec![None; count]),
            specialized_sites: RefCell::new(vec![false; numeric.terms]),
            kept: RefCell::new(vec![Vec::new(); count]),
            thresholds: Thresholds::new(numeric),
            started: RefCell::new(vec![None; count]),
            #[cfg(test)]
            walks: RefCell::new(vec![0; count]),
        }
    }
}

/// A countdown passes the matched remainder back in the same position.
fn counted(body: &Block, at: usize, params: usize) -> Vec<usize> {
    let mut scan = CountScan {
        at,
        is: (0..params).map(Some).collect(),
        rest_of: vec![None; params],
        found: Vec::new(),
    };
    scan.block(body);
    scan.found.sort_unstable();
    scan.found.dedup();
    scan.found
}

struct CountScan {
    at: usize,
    is: Vec<Option<usize>>,
    rest_of: Vec<Option<usize>>,
    found: Vec<usize>,
}

impl CountScan {
    fn block(&mut self, block: &Block) {
        let level = self.is.len();
        for statement in &block.statements {
            self.term(&statement.term);
            let (is, rest_of) = match statement.term.kind {
                Kind::Copy(from) => (self.is[from], self.rest_of[from]),
                _ => (None, None),
            };
            self.is.push(is);
            self.rest_of.push(rest_of);
        }
        self.term(&block.tail);
        self.is.truncate(level);
        self.rest_of.truncate(level);
    }

    fn term(&mut self, term: &Term) {
        match &term.kind {
            Kind::Call(Call {
                callee,
                args,
                recognition:
                    CallRecognition {
                        arithmetic: None,
                        sequence: None,
                    },
                ..
            }) if *callee == self.at => {
                for (param, &arg) in args.iter().enumerate() {
                    if self.rest_of[arg] == Some(param) {
                        self.found.push(param);
                    }
                }
            }
            Kind::Match { on, arms, .. } => {
                let level = self.is.len();
                for arm in arms {
                    for _ in &arm.fields {
                        self.is.push(None);
                        self.rest_of.push(None);
                    }
                    if let Test::Step(rest) = arm.test
                        && let Some(param) = self.is[*on]
                    {
                        self.rest_of[level + rest] = Some(param);
                    }
                    self.block(&arm.body);
                    self.is.truncate(level);
                    self.rest_of.truncate(level);
                }
            }
            _ => {}
        }
    }
}

struct Uses {
    calls: Vec<Vec<super::FnId>>,
    callers: Vec<Vec<usize>>,
    readers: Vec<Vec<usize>>,
    result_dependencies: Vec<Vec<usize>>,
}

impl Uses {
    fn of(numeric: &Numeric) -> Self {
        let count = numeric.functions.len();
        let mut uses = Self {
            calls: vec![Vec::new(); count],
            callers: vec![Vec::new(); count],
            readers: vec![Vec::new(); numeric.slots],
            result_dependencies: vec![Vec::new(); count],
        };
        for (at, function) in numeric.functions.iter().enumerate() {
            if let Evaluation::Body(body) = &function.evaluation {
                visit(body, &mut |term| uses.read(at, &term.kind));
            }
        }
        uses
    }

    fn read(&mut self, at: usize, kind: &Kind) {
        match kind {
            Kind::Call(Call {
                callee,
                recognition,
                ..
            }) => {
                self.calls[at].push(super::FnId::at(*callee));
                // Recognized operations depend on their operands alone.
                if recognition.arithmetic.is_none() && recognition.sequence.is_none() {
                    self.callers[*callee].push(at);
                    self.result_dependencies[at].push(*callee);
                }
            }
            Kind::Match { arms, .. } => {
                for arm in arms {
                    for &FieldBinding { field, .. } in &arm.fields {
                        if let Field::Slot { slot, .. } = field {
                            self.readers[slot].push(at);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

struct Kept {
    callee: usize,
    entry: Entry,
    read: Read,
    computed: Bounds,
    taken: Vec<Bounds>,
    found: Found,
}

/// Dependencies include those of nested specializations.
#[derive(Clone, Default)]
struct Reads {
    result_bounds: Vec<usize>,
    slots: Vec<usize>,
    entries: Vec<usize>,
}

impl Reads {
    fn of(
        at: usize,
        DependencyGraph {
            result_dependencies,
            slots_read,
            counts_down,
        }: &DependencyGraph<'_>,
    ) -> Self {
        // Only a countdown or a direct caller of one needs a transitive
        // snapshot. Ordinary walks record the globals they actually read.
        let ordinary = |&id: &usize| counts_down[id].is_empty();
        if ordinary(&at) && result_dependencies[at].iter().all(ordinary) {
            return Self::default();
        }
        // A recursive call can depend on the function's own result.
        let mut result_bounds = vec![at];
        let mut walked = vec![at];
        let mut next = vec![at];
        while let Some(from) = next.pop() {
            for &id in &result_dependencies[from] {
                if result_bounds.contains(&id) {
                    continue;
                }
                result_bounds.push(id);
                if !counts_down[id].is_empty() {
                    walked.push(id);
                    next.push(id);
                }
            }
        }
        // A call walked apart reads its own fields and those of every
        // countdown it can enter. The climb only needs direct readers.
        let mut slots: Vec<usize> = walked
            .iter()
            .flat_map(|&id| &slots_read[id])
            .copied()
            .collect();
        slots.sort_unstable();
        slots.dedup();
        let entries = walked
            .into_iter()
            .filter(|&id| !counts_down[id].is_empty())
            .collect();
        Self {
            result_bounds,
            slots,
            entries,
        }
    }
}

/// A path through a definition may need only a fraction of its global
/// inputs. A match supplied by a local record never consults the slot.
struct Read {
    result_bounds: Vec<(usize, Option<Bounds>, Shape)>,
    fields: Vec<(usize, Option<Bounds>)>,
    entries: Vec<(usize, Entry)>,
}

impl Read {
    fn unchanged(&self, known: Known<'_>) -> bool {
        self.result_bounds.iter().all(|(id, bounds, shape)| {
            known.results[*id] == *bounds && known.result_shape[*id] == *shape
        }) && self
            .fields
            .iter()
            .all(|&(id, field)| known.fields[id] == field)
            && self
                .entries
                .iter()
                .all(|(id, entry)| known.entries[*id] == *entry)
    }
}

impl Reads {
    fn snapshot(&self, known: Known<'_>) -> Read {
        Read {
            result_bounds: self
                .result_bounds
                .iter()
                .map(|&id| (id, known.results[id], known.result_shape[id].clone()))
                .collect(),
            fields: self
                .slots
                .iter()
                .map(|&slot| (slot, known.fields[slot]))
                .collect(),
            entries: self
                .entries
                .iter()
                .map(|&id| (id, known.entries[id].clone()))
                .collect(),
        }
    }
}

impl Plan {
    fn kept(&self, at: usize, entry: &Entry, known: Known<'_>) -> Option<Rc<Kept>> {
        self.kept.borrow()[at]
            .iter()
            .find(|kept| kept.entry == *entry && kept.read.unchanged(known))
            .cloned()
    }

    fn last_walk(&self, at: usize, stored: &Propagation) -> Option<Rc<CachedWalk>> {
        let walked = self.walked.borrow();
        let cached = walked[at].as_ref()?;
        let reads = &self.reads[at];
        // Widening may relate unreached operands. Never carry narrowing
        // back into a resumed climb, or a widening-only proof out of it.
        let compatible = match stored.phase {
            Phase::Widening => cached.phase == Phase::Widening,
            Phase::Narrowing => {
                !cached.result.found.widening_only
                    && (cached.phase != Phase::Specializing || reads.entries.is_empty())
            }
            Phase::Specializing => {
                !cached.result.found.widening_only
                    && (cached.phase == Phase::Specializing || reads.entries.is_empty())
            }
        };
        (compatible && cached.entry == stored.entries[at] && cached.read.unchanged(stored.into()))
            .then(|| Rc::clone(cached))
    }

    /// A specialization can consume a different budget on the last walk.
    /// A trusted walk follows widening, which can relate unreached operands.
    fn final_walk(
        &self,
        at: usize,
        stored: &Propagation,
        last: LastWalk,
    ) -> Option<Rc<CachedWalk>> {
        if last == LastWalk::Trusted {
            return None;
        }
        let cached = self.last_walk(at, stored)?;
        if !self.reads[at].entries.is_empty()
            && (stored.phase != Phase::Narrowing || cached.result.found.can_specialize)
        {
            return None;
        }
        Some(cached)
    }

    fn keep(&self, at: usize, kept: Rc<Kept>) {
        let mut all = self.kept.borrow_mut();
        let each = &mut all[at];
        if let Some(old) = each.iter_mut().find(|old| old.entry == kept.entry) {
            *old = kept;
        } else {
            each.push(kept);
        }
    }
}

/// Shared specializations contribute once, even if several paths reach them.
fn flattened(mut flat: Found) -> Found {
    let mut seen: HashSet<*const Kept> = HashSet::new();
    let mut next: Vec<Rc<Kept>> = std::mem::take(&mut flat.parts);
    while let Some(kept) = next.pop() {
        if !seen.insert(Rc::as_ptr(&kept)) {
            continue;
        }
        let found = &kept.found;
        flat.calls.append(&found.calls);
        flat.built.extend_from_slice(&found.built);
        flat.resets.extend_from_slice(&found.resets);
        flat.apart.extend(found.apart.iter().cloned());
        flat.written.extend_from_slice(&found.written);
        flat.apart.push(SpecializedCall {
            callee: kept.callee,
            arguments: kept.taken.clone(),
            result: kept.computed,
        });
        next.extend(found.parts.iter().cloned());
    }
    flat
}

fn replay(written: &[RecordedBounds], terms: &mut [Bounds], matched: &mut [Bounds]) {
    for &record in written {
        let (into, stored) = match record {
            RecordedBounds::Scrutinee { expr, bounds } => (&mut matched[expr], bounds),
            RecordedBounds::Term { expr, bounds, .. } => (&mut terms[expr], bounds),
            RecordedBounds::Check { .. } => continue,
        };
        *into = into.or(stored);
    }
}

/// A match precedes the terms in its arms.
fn visit(block: &Block, each: &mut impl FnMut(&Term)) {
    for statement in &block.statements {
        visit_term(&statement.term, each);
    }
    visit_term(&block.tail, each);
}

fn visit_term(term: &Term, each: &mut impl FnMut(&Term)) {
    each(term);
    if let Kind::Match { arms, .. } = &term.kind {
        for arm in arms {
            visit(&arm.body, each);
        }
    }
}

/// Divisor and length thresholds keep permanent bounds through widening.
/// Equality thresholds apply only to the tested parameter.
/// Unrelated equality thresholds would delay convergence.
struct Thresholds {
    /// Whether a word holds a [counted](Bounds::widened) number.
    counts: bool,
    bounds: Vec<Bound>,
    relations: Vec<Bound>,
    /// Tested thresholds are sorted by value within each parameter.
    tested: Vec<Vec<Vec<Bound>>>,
}

impl Thresholds {
    fn new(numeric: &Numeric) -> Self {
        let mut relations: Vec<Bound> = vec![
            0,
            Bound::from(u8::MAX),
            Bound::from(u16::MAX),
            Bound::from(u32::MAX),
            Bound::from(u64::MAX),
        ];
        relations.extend(
            numeric
                .length
                .and_then(|length| length.high)
                .map(Bound::from),
        );
        relations.sort_unstable();
        let mut bounds = relations.clone();
        bounds.extend(numeric.divisors.iter().map(|&below| Bound::from(below)));
        bounds.sort_unstable();
        bounds.dedup();
        let mut tested: Vec<Vec<Vec<Bound>>> = vec![Vec::new(); numeric.functions.len()];
        for &ParameterTest {
            function,
            parameter: param,
            number,
        } in &numeric.tested
        {
            let params = &mut tested[function];
            if params.len() <= param {
                params.resize(param + 1, Vec::new());
            }
            params[param].push(Bound::from(number));
        }
        Self {
            counts: numeric.counts,
            bounds,
            relations,
            tested,
        }
    }

    fn tested(&self, function: usize) -> &[Vec<Bound>] {
        &self.tested[function]
    }

    fn above(&self, bound: Bound) -> Bound {
        Self::next(&self.bounds, bound)
    }

    fn relation(&self, bound: Bound) -> Bound {
        Self::next(&self.relations, bound)
    }

    fn next(thresholds: &[Bound], bound: Bound) -> Bound {
        let at = thresholds.partition_point(|&threshold| threshold < bound);
        thresholds.get(at).copied().unwrap_or(INFINITE)
    }
}

/// [`UNSAID`] marks a relation that no call has constrained.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Entry {
    values: Vec<Option<Bounds>>,
    records: Vec<Shape>,
    /// The most each parameter can exceed each other one by.
    /// Empty when no two parameters share a pack.
    relations: Vec<Bound>,
    induction: Vec<Option<steps::PairBounds>>,
    /// One for each total the definition sums.
    sums: Vec<SumState>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SumState {
    initial: Option<super::ranges::sums::Initial>,
    increment: Option<Bounds>,
    total: usize,
    count: usize,
    count_limit: Bounds,
}

impl SumState {
    const fn start(sum: &super::ranges::sums::Reduction) -> Self {
        Self {
            initial: None,
            increment: None,
            total: sum.total,
            count: sum.count,
            count_limit: sum.count_limit,
        }
    }

    fn join(&mut self, other: &Self) -> bool {
        let grew = other
            .increment
            .is_some_and(|increment| settle(&mut self.increment, increment, None));
        grew | other
            .initial
            .as_ref()
            .is_some_and(|initial| self.include(initial))
    }

    fn include(&mut self, initial: &super::ranges::sums::Initial) -> bool {
        if let Some(stored) = &mut self.initial {
            return stored.join(initial);
        }
        self.initial = Some(*initial);
        true
    }

    fn limit(&self, increment: Bounds) -> Option<Bounds> {
        let increment = self.increment.unwrap_or(Bounds::NOTHING).or(increment);
        self.initial.as_ref()?.limit(increment)
    }
}

impl Entry {
    /// A call carrying only numbers needs no copy of the entry to check it.
    fn holds_values(&self, values: &[Bounds]) -> bool {
        self.sums.is_empty()
            && values.iter().enumerate().all(|(at, &value)| {
                let mut held = self.values[at];
                !settle(&mut held, value, None)
                    && (value.is_nothing() || self.records[at] == Shape::Unknown)
            })
    }

    fn remember_sums(
        &mut self,
        values: &[Bounds],
        inputs: &CallInputs,
        widen: Option<&Thresholds>,
    ) -> bool {
        if inputs.from_itself || values.iter().any(|value| value.is_nothing()) {
            return false;
        }
        let mut grew = false;
        for sum in &mut self.sums {
            let initial = super::ranges::sums::Initial::new(
                values[sum.count].and(sum.count_limit),
                values[sum.total],
            );
            let had_initial = sum.initial.is_some();
            let more = sum.include(&initial);
            if more && had_initial && widen.is_some() {
                sum.initial = Some(super::ranges::sums::Initial::new(
                    sum.count_limit,
                    Bounds::ANY,
                ));
            }
            grew |= more;
        }
        grew
    }

    /// Hold what a walk found each sum to add in a step.
    fn merge_increments(&mut self, increments: &[Bounds], widen: Option<&Thresholds>) -> bool {
        let mut grew = false;
        for (sum, &increment) in self.sums.iter_mut().zip(increments) {
            grew |= !increment.is_nothing() && settle(&mut sum.increment, increment, widen);
        }
        grew
    }

    fn new(params: usize, layout: &Layout) -> Self {
        let size = if layout.relates_parameters {
            params * params
        } else {
            0
        };
        Self {
            values: vec![None; params],
            records: vec![Shape::Unseen; params],
            relations: vec![UNSAID; size],
            induction: Vec::new(),
            sums: Vec::new(),
        }
    }

    /// Widen to hold every call `other` holds. Answers whether anything
    /// grew.
    fn join(&mut self, other: &Self) -> bool {
        let mut grew = false;
        for (stored, found) in self.sums.iter_mut().zip(&other.sums) {
            grew |= stored.join(found);
        }
        for (stored, &found) in self.values.iter_mut().zip(&other.values) {
            if let Some(found) = found {
                grew |= settle(stored, found, None);
            }
        }
        for (stored, found) in self.records.iter_mut().zip(&other.records) {
            grew |= stored.join(found);
        }
        // A larger bound on a difference relates less; an unsaid one
        // is the least.
        for (stored, &found) in self.relations.iter_mut().zip(&other.relations) {
            if found > *stored {
                *stored = found;
                grew = true;
            }
        }
        if !other.induction.is_empty() {
            self.induction.resize(other.induction.len(), None);
            for (stored, found) in self.induction.iter_mut().zip(&other.induction) {
                if let Some(found) = found {
                    grew |= found.clone().merge(stored, None);
                }
            }
        }
        grew
    }

    /// What a definition is passed before any call, where it is the entry.
    fn start(function: &Function, stepping: Option<&Loop>, layout: &Layout) -> Self {
        let mut stored = Self::new(function.counts.len(), layout);
        if let Some(inputs) = &function.entry_inputs {
            let passed = Passed::new(stepping, false, inputs);
            stored.merge_induction(inputs, None, &[], stepping, None);
            for (at, &bounds) in inputs.iter().enumerate() {
                stored.values[at] = Some(passed.value(at, bounds));
            }
        }
        stored
    }

    const fn pair(&self, x: usize, y: usize) -> usize {
        x * self.values.len() + y
    }

    fn merge_inputs(
        &mut self,
        values: &[Bounds],
        inputs: &CallInputs,
        widen: Option<&Thresholds>,
        stepping: Option<&Loop>,
    ) -> bool {
        self.merge_inputs_with_limits(values, inputs, widen, &[], stepping)
    }

    /// Widening uses the smallest threshold that the bound has not passed.
    /// Into a definition that steps its parameters, a call from outside
    /// passes the closed form of what it passes, and a call to itself
    /// passes nothing of what the closed form bounds.
    fn merge_inputs_with_limits(
        &mut self,
        values: &[Bounds],
        inputs: &CallInputs,
        widen: Option<&Thresholds>,
        stops: &[Vec<Bound>],
        stepping: Option<&Loop>,
    ) -> bool {
        let passed = Passed::new(stepping, inputs.from_itself, values);
        let mut grew = self.remember_sums(values, inputs, widen);
        for (at, (stored, &found)) in self.values.iter_mut().zip(values).enumerate() {
            if !passed.skips(at) {
                let stops = stops.get(at).map_or(&[][..], Vec::as_slice);
                grew |= settle_stopping(stored, passed.value(at, found), widen, stops);
            }
            let record = inputs.records.get(at).and_then(Option::as_ref);
            if !found.is_nothing() || record.is_some() {
                grew |= self.records[at].take(record, widen);
            }
        }
        if !inputs.from_itself {
            grew |= self.merge_induction(
                values,
                inputs.relations.as_ref(),
                &inputs.products,
                stepping,
                widen,
            );
        }
        grew | self.merge_relations(inputs, widen, &passed)
    }

    fn merge_induction(
        &mut self,
        values: &[Bounds],
        relations: Option<&Orders>,
        products: &[ProductLimit],
        stepping: Option<&Loop>,
        widen: Option<&Thresholds>,
    ) -> bool {
        let Some(stepping) = stepping.filter(|stepping| !stepping.pairs.is_empty()) else {
            return false;
        };
        self.induction.resize(stepping.pairs.len(), None);
        let mut grew = false;
        for (pair, slot) in stepping.pairs.iter().zip(&mut self.induction) {
            if let Some(span) = pair.entry(values, relations, products) {
                grew |= span.merge(slot, widen);
            }
        }
        grew
    }

    fn merge_relations(
        &mut self,
        inputs: &CallInputs,
        widen: Option<&Thresholds>,
        passed: &Passed<'_>,
    ) -> bool {
        let Some(relations) = &inputs.relations else {
            return false;
        };
        let mut grew = false;
        for x in 0..self.values.len() {
            if inputs.unknown[x] {
                continue;
            }
            for y in 0..self.values.len() {
                if x == y || inputs.unknown[y] || passed.skips(x) && passed.skips(y) {
                    continue;
                }
                let found = passed.relation(x, y, relations.get(x, y));
                let pair = self.pair(x, y);
                let stored = &mut self.relations[pair];
                if *stored == UNSAID {
                    grew |= found != UNSAID;
                    *stored = found;
                } else if found > *stored {
                    *stored = widen.map_or(found, |thresholds| thresholds.relation(found));
                    grew = true;
                }
            }
        }
        grew
    }
}

#[derive(Clone, Debug, Default)]
struct CallInputs {
    products: Vec<ProductLimit>,
    /// Missing positions have no known constructor. A call passing only
    /// numbers needs no record storage.
    records: Vec<Option<Rc<Record>>>,
    relations: Option<Orders>,
    /// For calls carrying relations, which arguments held nothing before
    /// a recursive call discarded unchanged bounds.
    unknown: Vec<bool>,
    /// A call a definition walked from its entry makes to itself.
    from_itself: bool,
}

/// The argument at `product` is `divisor` times a value no greater than
/// `high`. The other factor need not be passed.
#[derive(Clone, Debug)]
struct ProductLimit {
    product: usize,
    divisor: Divisor,
    high: u64,
}

/// The parameter or argument at `param` with `less` taken off it, down to
/// nought, as a walk of the inside of a grid divides by `width - 2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Divisor {
    param: usize,
    less: u64,
}

impl Divisor {
    const fn whole(param: usize) -> Self {
        Self { param, less: 0 }
    }
}

/// What the walk has evaluated so far.
#[derive(Clone, PartialEq, Eq)]
struct Propagation {
    entries: Vec<Entry>,
    results: Vec<Option<Bounds>>,
    /// What each definition's answer was built as.
    result_shape: Vec<Shape>,
    terms: Vec<Bounds>,
    matched: Vec<Bounds>,
    fields: Vec<Option<Bounds>>,
    grown: Growth,
    phase: Phase,
}

/// How each entry, answer and field has grown so far, and where the walk
/// is: which sweep, and which round it is iterating, if any.
#[derive(Clone, PartialEq, Eq)]
struct Growth {
    entries: Vec<Grown>,
    results: Vec<Grown>,
    fields: Vec<Grown>,
    sweep: usize,
    /// How many walks there have been, and how many before every bound
    /// that grows is widened, however rarely it grew.
    walks: usize,
    patience: usize,
    /// How many times a bound grows before it is widened.
    widen: usize,
    /// The round being gone round, if one is.
    round: Option<Round>,
    /// How many times a round has been gone round, all told.
    rounds: usize,
}

/// What can grow, and be widened.
#[derive(Clone, Copy)]
enum GrowthKey {
    Entry(usize),
    Result(usize),
    Field(usize),
}

/// A round being gone round: its rank, which time a round was gone round
/// this is, how many times round it has gone, and whether what its
/// definitions are passed grew the time before or this time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Round {
    rank: usize,
    at: usize,
    times: usize,
    previous_inputs_grew: bool,
    inputs_grew: bool,
}

/// How one value has grown: in how many sweeps and the last, and, within
/// the round last gone round where it grew within one, how many times
/// round and the last.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Grown {
    sweeps: usize,
    sweep: usize,
    round: usize,
    times: usize,
    time: usize,
}

impl Grown {
    const NEVER: Self = Self {
        sweeps: 0,
        sweep: usize::MAX,
        round: usize::MAX,
        times: 0,
        time: usize::MAX,
    };
}

impl Growth {
    /// Count one more walk, where another is allowed.
    const fn walk(&mut self) -> Result<(), NotSettled> {
        self.walks += 1;
        if self.walks > self.patience.saturating_mul(1 + WIDENED_WALKS) {
            Err(NotSettled)
        } else {
            Ok(())
        }
    }

    const fn widens_all(&self) -> bool {
        self.walks > self.patience
    }

    /// Start iterating the round at `rank`.
    const fn enter(&mut self, rank: usize) {
        self.round = Some(Round {
            rank,
            at: self.rounds,
            times: 0,
            // It is gone round because something it reads grew.
            previous_inputs_grew: true,
            inputs_grew: false,
        });
        self.rounds += 1;
    }

    /// Iterate the round once more.
    const fn again(&mut self) {
        if let Some(round) = &mut self.round {
            round.times += 1;
            round.previous_inputs_grew = round.inputs_grew;
            round.inputs_grew = false;
        }
    }

    fn grown(&mut self, stored: GrowthKey) -> &mut Grown {
        match stored {
            GrowthKey::Entry(at) => &mut self.entries[at],
            GrowthKey::Result(at) => &mut self.results[at],
            GrowthKey::Field(slot) => &mut self.fields[slot],
        }
    }

    /// Whether `stored` is something the round iterating reads.
    fn within(&self, plan: &Plan, stored: GrowthKey) -> bool {
        let Some(round) = self.round else {
            return false;
        };
        match stored {
            GrowthKey::Entry(at) | GrowthKey::Result(at) => plan.rank[at] == round.rank,
            GrowthKey::Field(slot) => plan.readers[slot]
                .iter()
                .any(|&reader| plan.rank[reader] == round.rank),
        }
    }

    /// Whether `stored` has grown often enough to be widened: in `widen`
    /// sweeps, or as many times round the round iterating.
    fn wide(&self, stored: GrowthKey) -> bool {
        let grown = match stored {
            GrowthKey::Entry(at) => self.entries[at],
            GrowthKey::Result(at) => self.results[at],
            GrowthKey::Field(slot) => self.fields[slot],
        };
        self.widens_all()
            || grown.sweeps >= self.widen
            || self
                .round
                .is_some_and(|round| round.at == grown.round && grown.times >= self.widen)
    }

    /// Count that `stored` grew: once a sweep, and, where the round going
    /// round reads it, once each time round. What a round answers or
    /// builds grows as what it is passed does, and is counted only once
    /// that has stopped growing, since widening what it is passed bounds
    /// it.
    fn grew(&mut self, plan: &Plan, stored: GrowthKey) {
        let within = self.within(plan, stored);
        let mut counted = self.round.filter(|_| within);
        if within && let Some(round) = &mut self.round {
            if matches!(stored, GrowthKey::Entry(_)) {
                round.inputs_grew = true;
            } else if round.previous_inputs_grew || round.inputs_grew {
                counted = None;
            }
        }
        let sweep = self.sweep;
        count(self.grown(stored), sweep, counted);
    }
}

/// Count a growth of `grown` in `sweep`, and in `round` where given.
const fn count(grown: &mut Grown, sweep: usize, round: Option<Round>) {
    if grown.sweep != sweep {
        grown.sweep = sweep;
        grown.sweeps += 1;
    }
    let Some(round) = round else {
        return;
    };
    if grown.round != round.at {
        grown.round = round.at;
        grown.times = 0;
        grown.time = usize::MAX;
    }
    if grown.time != round.times {
        grown.time = round.times;
        grown.times += 1;
    }
}

impl Propagation {
    fn entry(numeric: &Numeric, plan: &Plan, at: usize) -> Entry {
        let mut entry = Entry::start(
            &numeric.functions[at],
            plan.loops[at].as_ref(),
            &plan.layouts[at],
        );
        if let Some(sums) = numeric.reductions.get(at)
            && plan.counted_results[at].is_none()
        {
            entry.sums = sums.iter().map(SumState::start).collect();
        }
        entry
    }

    fn start(numeric: &Numeric, plan: &Plan, terms: usize) -> Self {
        let count = numeric.functions.len();
        let grown = Growth {
            entries: vec![Grown::NEVER; count],
            results: vec![Grown::NEVER; count],
            fields: vec![Grown::NEVER; numeric.slots],
            sweep: 0,
            walks: 0,
            patience: usize::MAX,
            widen: WIDEN,
            round: None,
            rounds: 0,
        };
        Self::with_growth(numeric, plan, terms, grown)
    }

    fn with_growth(numeric: &Numeric, plan: &Plan, terms: usize, grown: Growth) -> Self {
        let count = numeric.functions.len();
        let entries = (0..count)
            .map(|at| Self::entry(numeric, plan, at))
            .collect();
        let mut fields = vec![None; numeric.slots];
        for &SlotBounds { slot, bounds } in &numeric.outside {
            fields[slot] = Some(bounds);
        }
        Self {
            entries,
            results: vec![None; count],
            result_shape: vec![Shape::Unseen; count],
            terms: vec![Bounds::NOTHING; terms],
            matched: vec![Bounds::NOTHING; terms],
            fields,
            grown,
            phase: Phase::Widening,
        }
    }

    /// Narrowing alternates two buffers. Only entry points and reductions
    /// start with input facts. The rest keep their parameter tables.
    fn reset(&mut self, numeric: &Numeric, plan: &Plan) {
        for (at, entry) in self.entries.iter_mut().enumerate() {
            if numeric.functions[at].entry_inputs.is_some() || !entry.sums.is_empty() {
                *entry = Self::entry(numeric, plan, at);
            } else {
                entry.values.fill(None);
                entry.records.fill(Shape::Unseen);
                entry.relations.fill(UNSAID);
                entry.induction.clear();
            }
        }
        self.results.fill(None);
        self.result_shape.fill(Shape::Unseen);
        self.terms.fill(Bounds::NOTHING);
        self.matched.fill(Bounds::NOTHING);
        self.fields.fill(None);
        for &SlotBounds { slot, bounds } in &numeric.outside {
            self.fields[slot] = Some(bounds);
        }
    }

    /// Widen to hold everything `other` holds. Answers whether anything
    /// grew.
    fn join(&mut self, other: &Self) -> bool {
        let mut grew = false;
        for (stored, found) in self.entries.iter_mut().zip(&other.entries) {
            grew |= stored.join(found);
        }
        let held = self.results.iter_mut().chain(&mut self.fields);
        for (stored, &found) in held.zip(other.results.iter().chain(&other.fields)) {
            if let Some(found) = found {
                grew |= settle(stored, found, None);
            }
        }
        for (stored, found) in self.result_shape.iter_mut().zip(&other.result_shape) {
            grew |= stored.join(found);
        }
        let terms = self.terms.iter_mut().chain(&mut self.matched);
        for (stored, &found) in terms.zip(other.terms.iter().chain(&other.matched)) {
            let joined = stored.or(found);
            grew |= joined != *stored;
            *stored = joined;
        }
        grew
    }

    /// Whether a walk of definition `at` that answered `computed` and found
    /// `found` is held already: its answer, every call it makes and every
    /// slot it builds.
    fn holds(&self, plan: &Plan, at: usize, computed: Bounds, found: &Found) -> bool {
        let mut answered = self.results[at];
        if settle(&mut answered, computed, None) && !computed.is_nothing() {
            return false;
        }
        let held = self.entries[at].sums.iter().zip(&found.increments);
        if !held
            .into_iter()
            .all(|(sum, increment)| increment.within(sum.increment.unwrap_or(Bounds::NOTHING)))
        {
            return false;
        }
        let numbers = CallInputs::default();
        let passed = found.calls.iter().all(|(callee, values, inputs)| {
            let entry = &self.entries[callee];
            let stepping = plan.loops[callee].as_ref();
            if inputs.is_none() && stepping.is_none() && entry.holds_values(values) {
                return true;
            }
            let mut merged = entry.clone();
            !merged.merge_inputs(values, inputs.unwrap_or(&numbers), None, stepping)
                || starts_alike(&plan.layouts[callee], entry, &merged)
        });
        let built = found.built.iter().all(|built| {
            let mut held = self.fields[built.slot];
            !settle(&mut held, built.bounds, None)
        });
        // A join fits exactly when every contribution fits.
        passed
            && built
            && found.written.iter().all(|record| match *record {
                RecordedBounds::Term { expr, bounds, .. } => bounds.within(self.terms[expr]),
                RecordedBounds::Scrutinee { expr, bounds } => bounds.within(self.matched[expr]),
                RecordedBounds::Check { .. } => true,
            })
    }

    /// Only climbing schedules readers and counts growth. Narrowing reads
    /// the previous pass and rebuilds all entries without widening them.
    fn learn(&mut self, plan: &Plan, found: &Found, mut queue: impl FnMut(usize)) {
        let climbing = self.phase == Phase::Widening;
        for &SlotBounds { slot, bounds } in &found.built {
            let wide =
                (climbing && self.grown.wide(GrowthKey::Field(slot))).then_some(&plan.thresholds);
            let grew = settle(&mut self.fields[slot], bounds, wide);
            if climbing && grew {
                self.grown.grew(plan, GrowthKey::Field(slot));
                plan.readers[slot].iter().copied().for_each(&mut queue);
            }
        }
        for &SlotBounds { slot, bounds } in &found.resets {
            // Replacing a wider bound could alternate with what widens it.
            let bounds = if climbing && self.grown.widens_all() {
                self.fields[slot].map_or(bounds, |stored| stored.or(bounds))
            } else {
                bounds
            };
            let previous = self.fields[slot].replace(bounds);
            if climbing && previous != Some(bounds) {
                plan.readers[slot].iter().copied().for_each(&mut queue);
            }
        }
        let numbers = CallInputs::default();
        for (called, values, inputs) in found.calls.iter() {
            let wide =
                (climbing && self.grown.wide(GrowthKey::Entry(called))).then_some(&plan.thresholds);
            let stops = plan.thresholds.tested(called);
            let grew = self.entries[called].merge_inputs_with_limits(
                values,
                inputs.unwrap_or(&numbers),
                wide,
                stops,
                plan.loops[called].as_ref(),
            );
            if climbing && grew {
                self.grown.grew(plan, GrowthKey::Entry(called));
                queue(called);
            }
        }
    }

    fn learn_walk(&mut self, plan: &Plan, at: usize, found: &Found, waiting: &mut Waiting<'_>) {
        if found
            .increments
            .iter()
            .all(|increment| increment.is_nothing())
        {
            self.learn(plan, found, |id| waiting.queue(id));
            return;
        }
        let key = GrowthKey::Entry(at);
        let wide = self.grown.wide(key).then_some(&plan.thresholds);
        let grew = self.entries[at].merge_increments(&found.increments, wide);
        self.learn(plan, found, |id| waiting.queue(id));
        if grew {
            self.grown.grew(plan, key);
            waiting.queue(at);
        }
    }
}

/// Walk one definition and schedule the definitions that read what changed.
fn once(
    numeric: &Numeric,
    plan: &Plan,
    stored: &mut Propagation,
    at: usize,
    waiting: &mut Waiting<'_>,
    scratch: &mut Scratch,
) {
    #[cfg(test)]
    {
        plan.walks.borrow_mut()[at] += 1;
    }
    let mut arguments = Vec::new();
    let keep = !stored.terms.is_empty() && !plan.reads.is_empty();
    // Replay every effect in schedule order, even on a hit. Growth and
    // widening thresholds count scheduled visits, not interpretations.
    if keep && let Some(last) = plan.last_walk(at, stored) {
        apply_walk(plan, stored, at, &last.result, waiting);
        return;
    }
    let record = keep.then_some(&mut arguments);
    let Some(walked) = walk(numeric, plan, stored, at, record, scratch) else {
        return;
    };
    // Only specialization walks a call apart.
    debug_assert!(walked.found.parts.is_empty());
    apply_walk(plan, stored, at, &walked, waiting);
    // The queue sends a definition back to itself if it changed anything
    // it reads. Otherwise its inputs still describe the completed walk.
    if keep && !waiting.contains(at) {
        plan.walked.borrow_mut()[at] = Some(Rc::new(CachedWalk {
            phase: Phase::Widening,
            entry: stored.entries[at].clone(),
            read: scratch.reads.snapshot((&*stored).into()),
            result: walked,
            arguments,
        }));
    }
}

fn apply_walk(
    plan: &Plan,
    stored: &mut Propagation,
    at: usize,
    walked: &WalkResult,
    waiting: &mut Waiting<'_>,
) {
    let computed = walked.computed;
    let found = &walked.found;
    replay(&found.written, &mut stored.terms, &mut stored.matched);
    stored.learn_walk(plan, at, found, waiting);
    let wide = stored
        .grown
        .wide(GrowthKey::Result(at))
        .then_some(&plan.thresholds);
    let shaped =
        !computed.is_nothing() && stored.result_shape[at].take(found.result_shape.as_ref(), wide);
    if settle(&mut stored.results[at], computed, wide) | shaped {
        stored.grown.grew(plan, GrowthKey::Result(at));
        for &caller in &plan.callers[at] {
            waiting.queue(caller);
        }
    }
}

/// Every definition once more, reading only what `stored` knows and building
/// what that says afresh.
fn narrowed(
    numeric: &Numeric,
    plan: &Plan,
    stored: &Propagation,
    spare: Option<Propagation>,
) -> Propagation {
    let mut next = spare.map_or_else(
        || Propagation::with_growth(numeric, plan, numeric.terms, stored.grown.clone()),
        |mut spare| {
            spare.reset(numeric, plan);
            spare
        },
    );
    let mut scratch = Scratch::default();
    next.phase = stored.phase;
    for at in 0..numeric.functions.len() {
        let Some(last) = walk_narrowing(numeric, plan, stored, at, &mut scratch) else {
            continue;
        };
        let computed = last.result.computed;
        let found = &last.result.found;
        replay(&found.written, &mut next.terms, &mut next.matched);
        next.results[at] = Some(computed);
        if !computed.is_nothing() {
            next.result_shape[at].take(found.result_shape.as_ref(), None);
        }
        next.entries[at].merge_increments(&found.increments, None);
        next.learn(plan, found, |_| {});
    }
    next
}

/// Reuse the last walk if its inputs and everything it read still agree.
fn walk_narrowing(
    numeric: &Numeric,
    plan: &Plan,
    stored: &Propagation,
    at: usize,
    scratch: &mut Scratch,
) -> Option<Rc<CachedWalk>> {
    if let Some(last) = plan.last_walk(at, stored) {
        return Some(last);
    }
    let mut arguments = Vec::new();
    let record = (stored.phase == Phase::Narrowing || plan.reads[at].entries.is_empty())
        .then_some(&mut arguments);
    let WalkResult { computed, found } = walk(numeric, plan, stored, at, record, scratch)?;
    let kept = Rc::new(CachedWalk {
        phase: stored.phase,
        entry: stored.entries[at].clone(),
        // Calls walked apart can consult transitive inputs, including
        // countdown entries. Retain the full dependency closure for them.
        read: if stored.phase == Phase::Specializing && !plan.reads[at].entries.is_empty() {
            plan.reads[at].snapshot(stored.into())
        } else {
            scratch.reads.snapshot(stored.into())
        },
        result: WalkResult {
            computed,
            found: flattened(found),
        },
        arguments,
    });
    plan.walked.borrow_mut()[at] = Some(Rc::clone(&kept));
    Some(kept)
}

/// Whether a walk started from `first` starts as one from `second` does: a
/// call can pass a value past an entry's bound that the entry's relations
/// rule out, which leaves the walk where it was.
fn starts_alike(layout: &Layout, first: &Entry, second: &Entry) -> bool {
    if first.induction != second.induction || first.sums != second.sums {
        return false;
    }
    match (started(layout, first), started(layout, second)) {
        (None, None) | (Some(InitialState::Infeasible), Some(InitialState::Infeasible)) => true,
        (
            Some(InitialState::Reachable { state: first, .. }),
            Some(InitialState::Reachable { state: second, .. }),
        ) => {
            first.values.to_vec() == second.values.to_vec()
                && first
                    .packs
                    .iter()
                    .map(AsRef::as_ref)
                    .eq(second.packs.iter().map(AsRef::as_ref))
        }
        _ => false,
    }
}

/// What holds where a definition's walk starts, given what it is passed,
/// closed, and whether it can all hold at once. Nothing, while some
/// parameter has been passed nothing.
#[expect(
    clippy::too_many_lines,
    reason = "each pack built from what a definition is handed, and closed"
)]
fn started(layout: &Layout, entry: &Entry) -> Option<InitialState> {
    let mut values: Vec<Bounds> = entry.values.iter().copied().collect::<Option<_>>()?;
    for sum in &entry.sums {
        if let Some(limit) = sum.limit(Bounds::NOTHING) {
            values[sum.total] = values[sum.total].and(limit);
        }
    }
    for &(param, length) in &layout.lists {
        if !values[param].is_nothing() {
            values[param] = values[param].and(length);
        }
    }
    let params = values.len();
    let scope = Scope::new(layout, params);
    let mut packs = Vec::with_capacity(layout.sizes.len());
    let mut empty = false;
    for (pack, &size) in layout.sizes.iter().enumerate() {
        let mut domain = Orders::top(size);
        let known = |level: usize| !values[level].is_nothing();
        for (at, &level) in scope.members(pack).iter().enumerate() {
            if known(level) {
                domain.introduce(at, values[level]);
            }
        }
        // What the bounds alone say of two values, `introduce` has found.
        let mut related = false;
        if !entry.relations.is_empty() {
            for (at, &x) in scope.members(pack).iter().enumerate() {
                for (other, &y) in scope.members(pack).iter().enumerate() {
                    let bound = entry.relations[entry.pair(x, y)];
                    if x != y && known(x) && known(y) && bound != UNSAID {
                        domain.assume(Constraint::difference(at, other, bound));
                        related = true;
                    }
                }
            }
        }
        empty |= related && !domain.close(scope.members(pack).len());
        packs.push(Rc::new(domain));
    }
    let mut state = State {
        fresh: if packs.is_empty() {
            Vec::new()
        } else {
            vec![false; params]
        },
        values: values.into_iter().collect(),
        packs,
        narrowed: Vec::new(),
        shifts: Vec::new(),
        cases: Rc::default(),
    };
    let holds = !empty && (0..layout.sizes.len()).all(|pack| state.sync(pack, &scope));
    Some(if holds {
        InitialState::Reachable { state, scope }
    } else {
        InitialState::Infeasible
    })
}

/// Widen `stored` by `found`, answering whether that changed it. Where
/// `widen` says, a bound that grows is widened in the direction it grew.
fn settle(stored: &mut Option<Bounds>, found: Bounds, widen: Option<&Thresholds>) -> bool {
    settle_stopping(stored, found, widen, &[])
}

/// [`settle`], a bound that is widened stopping at the least of `stops` it
/// has not passed, where that is before the next threshold.
fn settle_stopping(
    stored: &mut Option<Bounds>,
    found: Bounds,
    widen: Option<&Thresholds>,
    stops: &[Bound],
) -> bool {
    // Nothing yet, held or found, is no bound to have moved: the first
    // thing found is what is held, however late it is found.
    let before = match *stored {
        Some(before) if !before.is_nothing() => before,
        // Nothing has many spellings, and one replacing another is no change.
        Some(_) if found.is_nothing() => return false,
        _ => {
            *stored = Some(found);
            return true;
        }
    };
    if found.within(before) {
        return false;
    }
    let after = before.or(found);
    *stored = Some(widen.map_or(after, |thresholds| {
        let low = if after.low < before.low {
            0
        } else {
            before.low
        };
        let high = if after.high == before.high {
            before.high
        } else {
            after
                .high
                .and_then(|high| widened(thresholds, Bound::from(high), stops))
        };
        if thresholds.counts {
            after.widened(low, high)
        } else {
            Bounds::new(low, high)
        }
    }));
    *stored != Some(before)
}

/// Where a greatest that grew to `high` is widened to: the next threshold,
/// or the least of `stops` it has not passed where that comes first; none
/// past the widest.
fn widened(thresholds: &Thresholds, high: Bound, stops: &[Bound]) -> Option<u64> {
    let next = thresholds.above(high);
    let stop = stops.iter().copied().filter(|&stop| stop >= high).min();
    let wide = stop.map_or(next, |stop| stop.min(next));
    (wide < INFINITE).then(|| u64::try_from(wide).unwrap_or(u64::MAX))
}

/// One walk owns its calls. Store all arguments together, and only keep
/// extra facts for calls that pass records, relations or induction bounds.
#[derive(Clone, Default)]
struct Calls {
    order: Vec<PendingCall>,
    values: Vec<Bounds>,
    extra: Vec<CallInputs>,
}

#[derive(Clone, Copy)]
struct PendingCall {
    callee: usize,
    arity: usize,
    extra: bool,
}

impl Calls {
    fn push(&mut self, callee: usize, arity: usize, inputs: CallInputs) {
        let extra = inputs.from_itself
            || !inputs.products.is_empty()
            || !inputs.records.is_empty()
            || inputs.relations.is_some();
        if extra {
            self.extra.push(inputs);
        }
        self.order.push(PendingCall {
            callee,
            arity,
            extra,
        });
    }

    fn iter(&self) -> impl Iterator<Item = (usize, &[Bounds], Option<&CallInputs>)> {
        let mut values = self.values.as_slice();
        let mut extra = self.extra.iter();
        self.order.iter().map(move |call| {
            let (args, rest) = values.split_at(call.arity);
            values = rest;
            let inputs = call
                .extra
                .then(|| extra.next().expect("a call with extra facts"));
            (call.callee, args, inputs)
        })
    }

    fn append(&mut self, other: &Self) {
        self.order.extend_from_slice(&other.order);
        self.values.extend_from_slice(&other.values);
        self.extra.extend_from_slice(&other.extra);
    }
}

#[derive(Clone)]
struct SpecializedCall {
    callee: usize,
    arguments: Vec<Bounds>,
    result: Bounds,
}

#[derive(Clone, Copy)]
enum RecordedBounds {
    Term { expr: usize, bounds: Bounds },
    Scrutinee { expr: usize, bounds: Bounds },
    Check { expr: usize, omitted: Option<Check> },
}

/// What one walk forwards.
#[derive(Clone, Default)]
struct Found {
    /// An unreached operand made this walk depend on widening rules.
    widening_only: bool,
    /// A call could start a separate walk in the specialization pass.
    can_specialize: bool,
    /// What the definition's answer was built as, where every way it is
    /// made is seen.
    result_shape: Option<Rc<Record>>,
    calls: Calls,
    built: Vec<SlotBounds>,
    resets: Vec<SlotBounds>,
    /// Each definition walked apart: what it was passed and answered.
    apart: Vec<SpecializedCall>,
    /// What each term recorded held, and each value matched where it says
    /// so, in order.
    written: Vec<RecordedBounds>,
    /// Walks apart, each with what it found besides.
    parts: Vec<Rc<Kept>>,
    /// What each of the definition's sums adds in a step, in their order.
    /// Empty where no step was walked.
    increments: Vec<Bounds>,
}
