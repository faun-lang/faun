//! [`solve`] computes value bounds for a [`Numeric`] program.
//!
//! The caller supplies the [`Domain`] used for packs of related values.
//! Recursive call groups stabilize before their callers are revisited.
//! A finite set of widening thresholds ensures convergence.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashSet};
use std::rc::Rc;

use super::numeric::{
    Block, Call, CallRecognition, Evaluation, Field, FieldBinding, Function, Kind, Numeric,
    ParameterTest, SlotBounds, Term, Test,
};
use super::octagon::{Bound, Constraint, Domain, INFINITE, node};
use super::packs::{Layout, LayoutContext, Recursion};
use crate::Bounds;

mod counted_result;
mod extents;
mod join;
mod radix;
mod state;
mod steps;
#[cfg(test)]
pub(super) mod tests;
mod walk;

use state::{Record, Scope, Shape, State};
use steps::{Loop, Passed};
use walk::walk;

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
    pub forwarded: Vec<Option<u16>>,
    /// Visits are counted during widening.
    #[cfg(test)]
    pub walks: Vec<usize>,
}

#[must_use]
pub(super) fn solve<D: Domain>(numeric: &Numeric) -> Solution {
    solve_within::<D>(numeric, walk_limit(numeric)).unwrap_or_else(|NotSettled| {
        panic!("bounds did not settle: a stored bound was replaced by one not containing it")
    })
}

const fn walk_limit(numeric: &Numeric) -> usize {
    numeric.functions.len() * WALKS_PER_FUNCTION + WALKS
}

/// Field layout needs only the slots built during climbing. It never reads
/// term bounds or call arguments, so skip recording them and the final walk.
pub(super) fn solve_fields<D: Domain>(numeric: &Numeric) -> Vec<Option<Bounds>> {
    let plan = Plan::<D>::build(numeric, Purpose::Fields);
    climb_fields(numeric, &plan, 0).fields
}

/// The climb has reached a conservative fixed point. Only revisit
/// callers of interest, without narrowing or recording term proofs.
pub(super) fn solve_calls<D: Domain>(numeric: &Numeric, callers: &[usize]) -> Vec<Vec<Bounds>> {
    let plan = Plan::<D>::build(numeric, Purpose::Fields);
    let stored = climb_fields(numeric, &plan, 0);
    let mut arguments = vec![Vec::new(); numeric.terms];
    let mut fresh = Vec::new();
    for &at in callers {
        fresh.clear();
        walk(numeric, &plan, &stored, at, Some(&mut fresh));
        record_arguments(&mut arguments, &fresh);
    }
    arguments
}

fn climb_fields<D: Domain>(numeric: &Numeric, plan: &Plan<D>, terms: usize) -> Propagation<D> {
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
fn solve_within<D: Domain>(numeric: &Numeric, walks: usize) -> Result<Solution, NotSettled> {
    let plan = Plan::<D>::new(numeric);
    let mut climbed = Propagation::<D>::start(numeric, &plan, numeric.terms);
    climbed.grown.patience = walks;
    climb(numeric, &plan, &mut climbed)?;

    // Narrowing can recover bounds lost to widening, such as a divisor's
    // upper bound on the remainder. Keep the climb itself for fallback.
    climbed.phase = Phase::Narrowing;
    let (mut stored, _) = narrow(numeric, &plan, &climbed, NARROWINGS);
    stored.phase = Phase::Specializing;
    if let Some(mut specialized) = specialized(numeric, &plan, &stored)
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

fn trusted<D: Domain>(numeric: &Numeric, plan: &Plan<D>, mut stored: Propagation<D>) -> Solution {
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
fn narrow<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    start: &Propagation<D>,
    passes: usize,
) -> (Propagation<D>, bool) {
    let mut previous = start;
    let mut current;
    let mut pass = 0;
    loop {
        pass += 1;
        let next = narrowed(numeric, plan, previous);
        let settled = next == *previous;
        if settled || pass >= passes {
            return (next, settled);
        }
        current = next;
        previous = &current;
    }
}

/// `general` made tighter by walking small counted calls apart, where that
/// settles. Unsettled, a call walked apart in one pass and joined in the
/// next is in neither the callee's entry nor its walks apart, so passes go
/// on holding what each found until one finds nothing new.
fn specialized<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    general: &Propagation<D>,
) -> Option<Propagation<D>> {
    // Specialization starts from stable bounds because its tighter results
    // can take many passes to propagate.
    let (mut stored, settled) = narrow(numeric, plan, general, SPECIALIZATION_PASSES);
    if settled {
        return Some(stored);
    }
    for _ in 0..JOINED_PASSES {
        let next = narrowed(numeric, plan, &stored);
        if !stored.join(&next) {
            return Some(stored);
        }
    }
    None
}

/// Collect the final arguments and differences. A checked solution must
/// still hold everything the walks pass, build and return.
/// Take the solution from the stored bounds only after every check passes.
fn finished<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    stored: &mut Propagation<D>,
    last: LastWalk,
) -> Option<Solution> {
    let mut arguments = vec![Vec::new(); numeric.terms];
    let (mut apart, mut fresh) = (Vec::new(), Vec::new());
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
                walk(numeric, plan, stored, at, Some(&mut fresh))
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
    let (parameter_bounds, result_bounds) = summaries(plan, stored, apart);
    Some(Solution {
        terms: std::mem::take(&mut stored.terms),
        matched: std::mem::take(&mut stored.matched),
        arguments,
        parameter_bounds,
        result_bounds,
        slots: std::mem::take(&mut stored.fields),
        omitted: proofs.iter().map(|p| p.omitted).collect(),
        forwarded: proofs.iter().map(|p| p.from).collect(),
        #[cfg(test)]
        walks: plan.walks.take(),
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
    seen: bool,
    from: Option<u16>,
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
            RecordedBounds::Term { expr, from, .. } => {
                let proof = &mut proofs[expr];
                agree(&mut proof.seen, &mut proof.from, from);
            }
            RecordedBounds::Scrutinee { .. } => {}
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

/// What each definition is passed and answers: its general entry and
/// result, and each walk apart.
fn summaries<D: Domain>(
    plan: &Plan<D>,
    stored: &Propagation<D>,
    apart: Vec<SpecializedCall>,
) -> (Vec<Option<Vec<Bounds>>>, Vec<Option<Bounds>>) {
    let mut parameter_bounds: Vec<Option<Vec<Bounds>>> = stored
        .entries
        .iter()
        .enumerate()
        .map(|(at, entry)| {
            let InitialState::Reachable { mut state, .. } = started::<D>(&plan.layouts[at], entry)?
            else {
                return None;
            };
            plan.bound_ordered_parameters(at, entry, &mut state.values);
            Some(state.values)
        })
        .collect();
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
    (parameter_bounds, result_bounds)
}

/// Walk every definition until nothing it reads grows, recursive call
/// groups first so that callers are not revisited at each step.
fn climb<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    stored: &mut Propagation<D>,
) -> Result<(), NotSettled> {
    let count = numeric.functions.len();
    let mut waiting: BTreeSet<(usize, usize)> = (0..count).map(|at| (plan.rank[at], at)).collect();
    let mut after = (0, 0);
    loop {
        let next = waiting.range(after..).next().copied();
        let Some(next) = next.or_else(|| {
            stored.grown.sweep += 1;
            waiting.first().copied()
        }) else {
            return Ok(());
        };
        waiting.remove(&next);
        let round = next.0;
        if plan.goes_round[round] {
            go_round(numeric, plan, stored, &mut waiting, next)?;
            after = (round + 1, 0);
        } else {
            after = (round, next.1 + 1);
            stored.grown.walk()?;
            let grown = once(numeric, plan, stored, next.1);
            waiting.extend(grown.into_iter().map(|at| (plan.rank[at], at)));
        }
    }
}

/// Walk the recursive call group of `first`, starting there, until nothing
/// in it is waiting.
fn go_round<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    stored: &mut Propagation<D>,
    waiting: &mut BTreeSet<(usize, usize)>,
    first: (usize, usize),
) -> Result<(), NotSettled> {
    let (round, mut at) = first;
    stored.grown.enter(round);
    loop {
        stored.grown.walk()?;
        let grown = once(numeric, plan, stored, at);
        waiting.extend(grown.into_iter().map(|at| (plan.rank[at], at)));
        let mut next = waiting.range((round, at + 1)..(round + 1, 0)).next();
        if next.is_none() {
            stored.grown.again();
            next = waiting.range((round, 0)..(round + 1, 0)).next();
        }
        let Some(&next) = next else {
            break;
        };
        waiting.remove(&next);
        at = next.1;
    }
    stored.grown.round = None;
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Widening,
    Narrowing,
    Specializing,
}

struct CachedWalk<D> {
    phase: Phase,
    entry: Entry,
    read: Read,
    result: WalkResult<D>,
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
enum InitialState<D> {
    Reachable { state: State<D>, scope: Scope },
    Infeasible,
}

#[derive(Clone)]
struct CachedStart<D> {
    entry: Entry,
    state: InitialState<D>,
}

struct WalkResult<D> {
    computed: Bounds,
    found: Found<D>,
}

impl<'a, D> From<&'a Propagation<D>> for Known<'a> {
    fn from(stored: &'a Propagation<D>) -> Self {
        Self {
            results: &stored.results,
            result_shape: &stored.result_shape,
            fields: &stored.fields,
            entries: &stored.entries,
        }
    }
}

impl<D> WalkResult<D> {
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

struct Plan<D> {
    layouts: Vec<Layout>,
    rank: Vec<usize>,
    /// A singleton group counts as recursive only if it calls itself.
    goes_round: Vec<bool>,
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
    joins: Vec<Option<join::Join>>,
    extent_lengths: Vec<Option<counted_result::Length>>,
    extents: extents::Extents,
    /// Cached narrowing results require unchanged dependencies.
    walked: RefCell<Vec<Option<Rc<CachedWalk<D>>>>>,
    specialized_sites: RefCell<Vec<bool>>,
    /// Specialization results require unchanged dependencies.
    kept: RefCell<Vec<Vec<Rc<Kept<D>>>>>,
    thresholds: Thresholds,
    /// Caching the start state avoids repeatedly closing unchanged inputs.
    /// Closure costs cubic time in each pack's size.
    started: RefCell<Vec<Option<CachedStart<D>>>>,
    #[cfg(test)]
    walks: RefCell<Vec<usize>>,
}

impl<D: Domain> Plan<D> {
    fn bound_ordered_parameters(&self, at: usize, entry: &Entry, values: &mut [Bounds]) {
        if D::DIRECT_FACTS
            && let Some(stepping) = &self.loops[at]
        {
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
        let relates = D::RELATES;
        let count = numeric.functions.len();
        let joins = if D::DIRECT_FACTS && numeric.text_lengths {
            join::Join::learn(numeric)
        } else {
            Vec::new()
        };
        let Uses {
            calls,
            mut callers,
            mut readers,
            result_dependencies,
        } = Uses::of(numeric, &joins);
        let rounds = super::calls::rounds(&calls);
        let mut rank = vec![0; count];
        let mut recursive = vec![false; count];
        let mut counts_down = vec![Vec::new(); count];
        for (at, members) in rounds.iter().enumerate() {
            for id in members {
                rank[id.index()] = at;
                recursive[id.index()] = members.len() > 1 || calls[id.index()].contains(id);
                if members.len() == 1
                    && calls[id.index()].contains(id)
                    && let Evaluation::Body(body) = &numeric.functions[id.index()].evaluation
                {
                    counts_down[id.index()] =
                        counted(body, id.index(), numeric.functions[id.index()].counts.len());
                }
            }
        }
        // Widening never specializes a call. With a direct queue, field
        // layout needs neither inherited edges nor cache keys.
        let bounds = purpose == Purpose::Bounds;
        let direct = (bounds && D::DIRECT_QUEUE).then(|| (callers.clone(), readers.clone()));
        if bounds || !D::DIRECT_QUEUE {
            inherit(&calls, &counts_down, &mut callers, &mut readers);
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
            (0..count)
                .map(|at| Reads::of(numeric, at, &dependencies))
                .collect()
        } else {
            Vec::new()
        };
        if let Some((direct_callers, direct_readers)) = direct {
            callers = direct_callers;
            readers = direct_readers;
            for each in &mut readers {
                each.sort_unstable();
                each.dedup();
            }
        }
        let caps = steps::Caps {
            pushed: numeric.pushed,
            length: numeric.length,
        };
        // The interval solve only picks field widths. There the closed forms'
        // tighter bounds made callers climb longer than they saved: png took
        // 0.7% longer to build, for images 0.4% smaller.
        let loops: Vec<_> = numeric
            .functions
            .iter()
            .enumerate()
            .map(|(at, function)| match &function.evaluation {
                Evaluation::Body(body) if relates || D::DIRECT_FACTS => steps::stepped(
                    body,
                    at,
                    function.counts.len(),
                    caps,
                    D::DIRECT_FACTS.then_some(numeric),
                ),
                _ => None,
            })
            .collect();
        let counted_results = if D::DIRECT_FACTS {
            counted_result::summaries(
                numeric,
                &rounds,
                &recursive,
                &loops,
                counted_result::Counts::Ranges,
            )
        } else {
            Vec::new()
        };
        let extent_lengths = if D::DIRECT_FACTS && walk::has_coordinates(numeric) {
            counted_result::summaries(
                numeric,
                &rounds,
                &recursive,
                &loops,
                counted_result::Counts::Extents,
            )
        } else {
            Vec::new()
        };
        let extents = if extent_lengths.is_empty() {
            extents::Extents::default()
        } else {
            extents::solve(numeric, &extent_lengths, &callers, &loops)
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
        let layouts = numeric
            .functions
            .iter()
            .enumerate()
            .map(|(at, function)| match &function.evaluation {
                Evaluation::Body(body) if relates => super::packs::layout(
                    function,
                    body,
                    LayoutContext {
                        id: at,
                        direct_facts: D::DIRECT_FACTS,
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
        for each in &mut callers {
            each.sort_unstable();
            each.dedup();
        }
        let goes_round = rounds
            .iter()
            .map(|members| members.iter().any(|id| recursive[id.index()]))
            .collect();
        Self {
            layouts,
            rank,
            goes_round,
            callers,
            readers,
            counts_down,
            reads,
            loops,
            counted_results,
            digit_builds: if D::DIRECT_FACTS && numeric.text_lengths {
                radix::Radix::learn(numeric)
            } else {
                Vec::new()
            },
            joins,
            extent_lengths,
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

/// A specialized call can depend on everything its callee reads.
fn inherit(
    calls: &[Vec<super::FnId>],
    counts_down: &[Vec<usize>],
    callers: &mut [Vec<usize>],
    readers: &mut [Vec<usize>],
) {
    for at in 0..calls.len() {
        if counts_down[at].is_empty() {
            continue;
        }
        let mut apart: Vec<usize> = Vec::new();
        let mut next: Vec<usize> = vec![at];
        while let Some(walked) = next.pop() {
            for &caller in &callers[walked] {
                if caller != at && !apart.contains(&caller) {
                    apart.push(caller);
                    if !counts_down[caller].is_empty() {
                        next.push(caller);
                    }
                }
            }
        }
        for id in &calls[at] {
            if id.index() != at {
                callers[id.index()].extend_from_slice(&apart);
            }
        }
        for each in &mut *readers {
            if each.contains(&at) {
                each.extend_from_slice(&apart);
            }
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
    fn of(numeric: &Numeric, joins: &[Option<join::Join>]) -> Self {
        let count = numeric.functions.len();
        let mut uses = Self {
            calls: vec![Vec::new(); count],
            callers: vec![Vec::new(); count],
            readers: vec![Vec::new(); numeric.slots],
            result_dependencies: vec![Vec::new(); count],
        };
        for (at, function) in numeric.functions.iter().enumerate() {
            if let Evaluation::Body(body) = &function.evaluation {
                visit(body, &mut |term| uses.read(at, &term.kind, joins));
            }
        }
        uses
    }

    fn read(&mut self, at: usize, kind: &Kind, joins: &[Option<join::Join>]) {
        match kind {
            Kind::Call(Call {
                callee,
                recognition,
                ..
            }) => {
                self.calls[at].push(super::FnId::at(*callee));
                if let Some(Some(join)) = joins.get(*callee) {
                    self.readers[join.slot()].push(at);
                }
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

struct Kept<D> {
    forwarded: Option<u16>,
    callee: usize,
    entry: Entry,
    read: Read,
    computed: Bounds,
    taken: Vec<Bounds>,
    found: Found<D>,
}

/// Dependencies include those of nested specializations.
#[derive(Clone, Default)]
struct Reads {
    result_bounds: Vec<usize>,
    slots: Vec<usize>,
    entries: Vec<usize>,
}

impl Reads {
    /// Compare in place. Only a new walk needs an owned copy of its inputs.
    fn unchanged(&self, read: &Read, known: Known<'_>) -> bool {
        self.result_bounds
            .iter()
            .zip(&read.result_bounds)
            .all(|(&id, (bounds, shape))| {
                known.results[id] == *bounds && known.result_shape[id] == *shape
            })
            && self
                .slots
                .iter()
                .zip(&read.fields)
                .all(|(&id, field)| known.fields[id] == *field)
            && self
                .entries
                .iter()
                .zip(&read.entries)
                .all(|(&id, entry)| known.entries[id] == *entry)
    }

    fn of(
        numeric: &Numeric,
        at: usize,
        DependencyGraph {
            result_dependencies,
            slots_read,
            counts_down,
        }: &DependencyGraph<'_>,
    ) -> Self {
        if !matches!(numeric.functions[at].evaluation, Evaluation::Body(_)) {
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

#[derive(PartialEq, Eq)]
struct Read {
    result_bounds: Vec<(Option<Bounds>, Shape)>,
    fields: Vec<Option<Bounds>>,
    entries: Vec<Entry>,
}

impl<D: Domain> Plan<D> {
    fn read(
        &self,
        at: usize,
        Known {
            results,
            result_shape,
            fields,
            entries,
        }: Known<'_>,
    ) -> Read {
        let reads = &self.reads[at];
        Read {
            result_bounds: reads
                .result_bounds
                .iter()
                .map(|&id| (results[id], result_shape[id].clone()))
                .collect(),
            fields: reads.slots.iter().map(|&slot| fields[slot]).collect(),
            entries: reads
                .entries
                .iter()
                .map(|&id| entries[id].clone())
                .collect(),
        }
    }

    fn kept(&self, at: usize, entry: &Entry, read: &Read) -> Option<Rc<Kept<D>>> {
        self.kept.borrow()[at]
            .iter()
            .find(|kept| kept.entry == *entry && kept.read == *read)
            .cloned()
    }

    fn last_walk(&self, at: usize, stored: &Propagation<D>) -> Option<Rc<CachedWalk<D>>> {
        let walked = self.walked.borrow();
        let cached = walked[at].as_ref()?;
        let reads = &self.reads[at];
        // Narrowing and specialization agree when no call can specialize.
        ((cached.phase == stored.phase || reads.entries.is_empty())
            && cached.entry == stored.entries[at]
            && reads.unchanged(&cached.read, stored.into()))
        .then(|| Rc::clone(cached))
    }

    /// A specialization can consume a different budget on the last walk.
    /// A trusted walk follows widening, which can relate unreached operands.
    fn final_walk(
        &self,
        at: usize,
        stored: &Propagation<D>,
        last: LastWalk,
    ) -> Option<Rc<CachedWalk<D>>> {
        if last == LastWalk::Trusted || !self.reads[at].entries.is_empty() {
            return None;
        }
        self.last_walk(at, stored)
    }

    fn keep(&self, at: usize, kept: Rc<Kept<D>>) {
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
fn flattened<D: Clone>(mut flat: Found<D>) -> Found<D> {
    let mut seen: HashSet<*const Kept<D>> = HashSet::new();
    let mut next: Vec<Rc<Kept<D>>> = std::mem::take(&mut flat.parts);
    while let Some(kept) = next.pop() {
        if !seen.insert(Rc::as_ptr(&kept)) {
            continue;
        }
        let found = &kept.found;
        flat.calls.extend(found.calls.iter().cloned());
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
    /// The signs the domain needs for each ordered pair of parameters.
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
    fn remember_sums<D>(&mut self, inputs: &CallInputs<D>, widen: Option<&Thresholds>) -> bool {
        if inputs.from_itself || inputs.values.iter().any(|value| value.is_nothing()) {
            return false;
        }
        let mut grew = false;
        for sum in &mut self.sums {
            let initial = super::ranges::sums::Initial::new(
                inputs.values[sum.count].and(sum.count_limit),
                inputs.values[sum.total],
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

    fn new<D: Domain>(params: usize, layout: &Layout) -> Self {
        let size = if layout.relates_parameters {
            params * params * D::PARAMETER_SIGNS.len()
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
        // A larger bound on a difference or sum relates less; an unsaid one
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
    fn start<D: Domain>(function: &Function, stepping: Option<&Loop>, layout: &Layout) -> Self {
        let mut stored = Self::new::<D>(function.counts.len(), layout);
        if let Some(inputs) = &function.entry_inputs {
            let passed = Passed::new(stepping, false, inputs);
            stored.merge_induction::<crate::octagon::Intervals>(inputs, None, &[], stepping, None);
            for (at, &bounds) in inputs.iter().enumerate() {
                stored.values[at] = Some(passed.value(at, bounds));
            }
        }
        stored
    }

    const fn pair<D: Domain>(&self, x: usize, y: usize) -> std::ops::Range<usize> {
        let width = D::PARAMETER_SIGNS.len();
        let start = (x * self.values.len() + y) * width;
        start..start + width
    }

    fn merge_inputs<D: Domain>(
        &mut self,
        inputs: &CallInputs<D>,
        widen: Option<&Thresholds>,
        stepping: Option<&Loop>,
    ) -> bool {
        self.merge_inputs_with_limits(inputs, widen, &[], stepping)
    }

    /// Widening uses the smallest threshold that the bound has not passed.
    /// Into a definition that steps its parameters, a call from outside
    /// passes the closed form of what it passes, and a call to itself
    /// passes nothing of what the closed form bounds.
    fn merge_inputs_with_limits<D: Domain>(
        &mut self,
        inputs: &CallInputs<D>,
        widen: Option<&Thresholds>,
        stops: &[Vec<Bound>],
        stepping: Option<&Loop>,
    ) -> bool {
        let passed = Passed::new(stepping, inputs.from_itself, &inputs.values);
        let mut grew = self.remember_sums(inputs, widen);
        for (at, (stored, &found)) in self.values.iter_mut().zip(&inputs.values).enumerate() {
            if !passed.skips(at) {
                let stops = stops.get(at).map_or(&[][..], Vec::as_slice);
                grew |= settle_stopping(stored, passed.value(at, found), widen, stops);
            }
            let record = inputs.records.get(at).and_then(Option::as_ref);
            if !found.is_nothing() || record.is_some() {
                grew |= self.records[at].take(record, widen);
            }
        }
        if D::DIRECT_FACTS && !inputs.from_itself {
            grew |= self.merge_induction(
                &inputs.values,
                inputs.relations.as_ref(),
                &inputs.products,
                stepping,
                widen,
            );
        }
        grew | self.merge_relations(inputs, widen, &passed)
    }

    fn merge_induction<D: Domain>(
        &mut self,
        values: &[Bounds],
        relations: Option<&D>,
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

    fn merge_relations<D: Domain>(
        &mut self,
        inputs: &CallInputs<D>,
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
                let pair = self.pair::<D>(x, y);
                for (&(a, b), stored) in D::PARAMETER_SIGNS.iter().zip(&mut self.relations[pair]) {
                    let (from, to) = (node(x, a), node(y, b));
                    let found = passed.relation(from, to, relations.get(from, to));
                    if *stored == UNSAID {
                        grew |= found != UNSAID;
                        *stored = found;
                    } else if found > *stored {
                        *stored = widen.map_or(found, |thresholds| thresholds.relation(found));
                        grew = true;
                    }
                }
            }
        }
        grew
    }
}

#[derive(Clone, Debug)]
struct CallInputs<D> {
    products: Vec<ProductLimit>,
    values: Vec<Bounds>,
    /// Missing positions have no known constructor. A call passing only
    /// numbers needs no record storage.
    records: Vec<Option<Rc<Record>>>,
    relations: Option<D>,
    /// For calls carrying relations, which arguments held nothing before
    /// a recursive call discarded unchanged bounds.
    unknown: Vec<bool>,
    /// A call a definition walked from its entry makes to itself.
    from_itself: bool,
}

/// The argument at `product` is the argument at `divisor` times a value
/// no greater than `high`. The other factor need not be passed.
#[derive(Clone, Debug)]
struct ProductLimit {
    product: usize,
    divisor: usize,
    high: u64,
}

/// What the walk has evaluated so far.
#[derive(Clone, PartialEq, Eq)]
struct Propagation<D> {
    entries: Vec<Entry>,
    results: Vec<Option<Bounds>>,
    /// What each definition's answer was built as.
    result_shape: Vec<Shape>,
    terms: Vec<Bounds>,
    matched: Vec<Bounds>,
    fields: Vec<Option<Bounds>>,
    grown: Growth,
    phase: Phase,
    marker: std::marker::PhantomData<D>,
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
    fn within<D>(&self, plan: &Plan<D>, stored: GrowthKey) -> bool {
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
    fn grew<D>(&mut self, plan: &Plan<D>, stored: GrowthKey) {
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

impl<D: Domain> Propagation<D> {
    fn entry(numeric: &Numeric, plan: &Plan<D>, at: usize) -> Entry {
        let mut entry = Entry::start::<D>(
            &numeric.functions[at],
            plan.loops[at].as_ref(),
            &plan.layouts[at],
        );
        if D::DIRECT_FACTS
            && let Some(sums) = numeric.reductions.get(at)
            && plan.counted_results[at].is_none()
        {
            entry.sums = sums.iter().map(SumState::start).collect();
        }
        entry
    }

    fn start(numeric: &Numeric, plan: &Plan<D>, terms: usize) -> Self {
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

    fn with_growth(numeric: &Numeric, plan: &Plan<D>, terms: usize, grown: Growth) -> Self {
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
            marker: std::marker::PhantomData,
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
    fn holds(&self, plan: &Plan<D>, at: usize, computed: Bounds, found: &Found<D>) -> bool {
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
        let passed = found.calls.iter().all(|call| {
            let entry = &self.entries[call.callee];
            let mut merged = entry.clone();
            !merged.merge_inputs(&call.inputs, None, plan.loops[call.callee].as_ref())
                || starts_alike::<D>(&plan.layouts[call.callee], entry, &merged)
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
    fn learn(&mut self, plan: &Plan<D>, found: &Found<D>) -> Vec<usize> {
        let climbing = self.phase == Phase::Widening;
        let mut again = Vec::new();
        for &SlotBounds { slot, bounds } in &found.built {
            let wide =
                (climbing && self.grown.wide(GrowthKey::Field(slot))).then_some(&plan.thresholds);
            let grew = settle(&mut self.fields[slot], bounds, wide);
            if climbing && grew {
                self.grown.grew(plan, GrowthKey::Field(slot));
                again.extend_from_slice(&plan.readers[slot]);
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
                again.extend_from_slice(&plan.readers[slot]);
            }
        }
        for call in &found.calls {
            let called = call.callee;
            let wide =
                (climbing && self.grown.wide(GrowthKey::Entry(called))).then_some(&plan.thresholds);
            let stops = plan.thresholds.tested(called);
            let grew = self.entries[called].merge_inputs_with_limits(
                &call.inputs,
                wide,
                stops,
                plan.loops[called].as_ref(),
            );
            if climbing && grew {
                self.grown.grew(plan, GrowthKey::Entry(called));
                again.push(called);
            }
        }
        again
    }

    fn learn_walk(&mut self, plan: &Plan<D>, at: usize, found: &Found<D>) -> Vec<usize> {
        if found
            .increments
            .iter()
            .all(|increment| increment.is_nothing())
        {
            return self.learn(plan, found);
        }
        let key = GrowthKey::Entry(at);
        let wide = self.grown.wide(key).then_some(&plan.thresholds);
        let grew = self.entries[at].merge_increments(&found.increments, wide);
        let mut again = self.learn(plan, found);
        if grew {
            self.grown.grew(plan, key);
            again.push(at);
        }
        again
    }
}

/// One definition, once. Answers which definitions to walk again.
fn once<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    stored: &mut Propagation<D>,
    at: usize,
) -> Vec<usize> {
    #[cfg(test)]
    {
        plan.walks.borrow_mut()[at] += 1;
    }
    let mut arguments = Vec::new();
    let keep = !stored.terms.is_empty() && !plan.reads.is_empty();
    let record = (keep && plan.reads[at].entries.is_empty()).then_some(&mut arguments);
    let Some(walked) = walk(numeric, plan, stored, at, record) else {
        return Vec::new();
    };
    // Only specialization walks a call apart.
    debug_assert!(walked.found.parts.is_empty());
    replay(
        &walked.found.written,
        &mut stored.terms,
        &mut stored.matched,
    );
    let again = apply_walk(plan, stored, at, &walked);
    // The queue sends a definition back to itself if it changed anything
    // it reads. Otherwise its inputs still describe the completed walk.
    if keep && !walked.found.widening_only && !again.contains(&at) {
        plan.walked.borrow_mut()[at] = Some(Rc::new(CachedWalk {
            phase: Phase::Narrowing,
            entry: stored.entries[at].clone(),
            read: plan.read(at, (&*stored).into()),
            result: walked,
            arguments,
        }));
    }
    again
}

fn apply_walk<D: Domain>(
    plan: &Plan<D>,
    stored: &mut Propagation<D>,
    at: usize,
    walked: &WalkResult<D>,
) -> Vec<usize> {
    let computed = walked.computed;
    let found = &walked.found;
    let mut again = stored.learn_walk(plan, at, found);
    let wide = stored
        .grown
        .wide(GrowthKey::Result(at))
        .then_some(&plan.thresholds);
    let shaped =
        !computed.is_nothing() && stored.result_shape[at].take(found.result_shape.as_ref(), wide);
    if settle(&mut stored.results[at], computed, wide) | shaped {
        stored.grown.grew(plan, GrowthKey::Result(at));
        again.extend_from_slice(&plan.callers[at]);
    }
    again
}

/// Every definition once more, reading only what `stored` knows and building
/// what that says afresh.
fn narrowed<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    stored: &Propagation<D>,
) -> Propagation<D> {
    let mut next = Propagation::with_growth(numeric, plan, numeric.terms, stored.grown.clone());
    next.phase = stored.phase;
    for at in 0..numeric.functions.len() {
        let Some(last) = walk_narrowing(numeric, plan, stored, at) else {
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
        next.learn(plan, found);
    }
    next
}

/// Reuse the last walk if its inputs and everything it read still agree.
fn walk_narrowing<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    stored: &Propagation<D>,
    at: usize,
) -> Option<Rc<CachedWalk<D>>> {
    if let Some(last) = plan.last_walk(at, stored) {
        return Some(last);
    }
    let mut arguments = Vec::new();
    let record = plan.reads[at].entries.is_empty().then_some(&mut arguments);
    let WalkResult { computed, found } = walk(numeric, plan, stored, at, record)?;
    let kept = Rc::new(CachedWalk {
        phase: stored.phase,
        entry: stored.entries[at].clone(),
        read: plan.read(at, stored.into()),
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
fn starts_alike<D: Domain>(layout: &Layout, first: &Entry, second: &Entry) -> bool {
    if D::DIRECT_FACTS && (first.induction != second.induction || first.sums != second.sums) {
        return false;
    }
    match (started::<D>(layout, first), started::<D>(layout, second)) {
        (None, None) | (Some(InitialState::Infeasible), Some(InitialState::Infeasible)) => true,
        (
            Some(InitialState::Reachable { state: first, .. }),
            Some(InitialState::Reachable { state: second, .. }),
        ) => {
            first.values == second.values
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
fn started<D: Domain>(layout: &Layout, entry: &Entry) -> Option<InitialState<D>> {
    let mut values: Vec<Bounds> = entry.values.iter().copied().collect::<Option<_>>()?;
    for sum in &entry.sums {
        if let Some(limit) = sum.limit(Bounds::NOTHING) {
            values[sum.total] = values[sum.total].and(limit);
        }
    }
    let params = values.len();
    let scope = Scope::new(layout, params);
    let mut packs = Vec::with_capacity(layout.sizes.len());
    let mut empty = false;
    for (pack, &size) in layout.sizes.iter().enumerate() {
        let mut domain = D::top(size);
        for (at, &level) in scope.members(pack).iter().enumerate() {
            if values[level].is_nothing() {
                continue;
            }
            domain.assume(Constraint::least(at, Bound::from(values[level].low)));
            if let Some(high) = values[level].high {
                domain.assume(Constraint::most(at, Bound::from(high)));
            }
            if entry.relations.is_empty() {
                continue;
            }
            for (other, &with) in scope.members(pack).iter().enumerate() {
                if with == level || values[with].is_nothing() {
                    continue;
                }
                let pair = entry.pair::<D>(level, with);
                for (&(from, to), &bound) in D::PARAMETER_SIGNS.iter().zip(&entry.relations[pair]) {
                    if bound != UNSAID && bound < INFINITE {
                        domain.assume(Constraint {
                            from: node(at, from),
                            to: node(other, to),
                            bound,
                        });
                    }
                }
            }
        }
        empty |= !domain.close();
        packs.push(Rc::new(domain));
    }
    let fresh = vec![false; values.len()];
    let mut state = State {
        values,
        packs,
        fresh,
        narrowed: Vec::new(),
        shifts: Vec::new(),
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
    *stored = Some(widen.map_or(after, |thresholds| Bounds {
        low: if after.low < before.low {
            0
        } else {
            before.low
        },
        high: if after.high == before.high {
            before.high
        } else {
            after
                .high
                .and_then(|high| widened(thresholds, Bound::from(high), stops))
        },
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

#[derive(Clone)]
struct PendingCall<D> {
    callee: usize,
    inputs: CallInputs<D>,
}

#[derive(Clone)]
struct SpecializedCall {
    callee: usize,
    arguments: Vec<Bounds>,
    result: Bounds,
}

#[derive(Clone, Copy)]
enum RecordedBounds {
    Term {
        expr: usize,
        bounds: Bounds,
        from: Option<u16>,
    },
    Scrutinee {
        expr: usize,
        bounds: Bounds,
    },
    Check {
        expr: usize,
        omitted: Option<Check>,
    },
}

/// What one walk forwards.
#[derive(Clone)]
struct Found<D> {
    /// An unreached operand made this walk depend on widening rules.
    widening_only: bool,
    /// What the definition's answer was built as, where every way it is
    /// made is seen.
    result_shape: Option<Rc<Record>>,
    calls: Vec<PendingCall<D>>,
    built: Vec<SlotBounds>,
    resets: Vec<SlotBounds>,
    /// Each definition walked apart: what it was passed and answered.
    apart: Vec<SpecializedCall>,
    /// What each term recorded held, and each value matched where it says
    /// so, in order.
    written: Vec<RecordedBounds>,
    /// Walks apart, each with what it found besides.
    parts: Vec<Rc<Kept<D>>>,
    /// What each of the definition's sums adds in a step, in their order.
    /// Empty where no step was walked.
    increments: Vec<Bounds>,
}

impl<D> Default for Found<D> {
    fn default() -> Self {
        Self {
            result_shape: None,
            calls: Vec::new(),
            built: Vec::new(),
            resets: Vec::new(),
            apart: Vec::new(),
            written: Vec::new(),
            parts: Vec::new(),
            increments: Vec::new(),
            widening_only: false,
        }
    }
}
