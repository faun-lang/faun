//! What every value of a numeric program can be.
//!
//! The solver takes a [`Numeric`] program and answers, for every term it
//! records, what the term answers, what each match matched, what each call
//! and constructor was handed, what each definition is handed and answers,
//! and what each slot was built with ([`Solution`]). It knows nothing of
//! Barb: a numeric program says all it reads.
//!
//! Every value has an interval. Values a definition relates -- compares,
//! sums, steps, hands round a recursion ([`super::packs`]) -- also have a
//! relational domain `D`, an octagon or a zone, kept closed. The domain is
//! a type parameter, so the solver is written once over [`Domain`] and the
//! caller chooses; with [`Intervals`] it keeps intervals alone.
//!
//! Definitions are walked from a worklist in sweeps over the call graph's
//! rounds, callees first, and again when what they are handed, what they
//! call answers or a slot they read grows. A round that goes round, a
//! recursion, is gone round until it settles before the sweep goes on, so
//! what calls it reads where it settled rather than each step of its
//! climb. A value that grows in [`WIDEN`] sweeps, or as many times round
//! the round going round, is widened to a threshold; every value has
//! finitely many to pass, so the walk settles with no round limit.
//! Narrowing then walks every definition again without widening.
//!
//! [`Intervals`]: super::octagon::Intervals

use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashSet};
use std::rc::Rc;

use super::facts::{Operation, SequenceOperation};
use super::numeric::{Arm, Block, Built, Evaluation, Field, Kind, Numeric, Term, Test, Var};
use super::octagon::{Bound, Constraint, Domain, INFINITE, node};
use super::packs::{Layout, Place};
use crate::Bounds;

/// How many sweeps a value may grow in before it is widened.
const WIDEN: usize = 8;

/// How many times the walk goes round afterwards to take back what widening
/// gave up. Each round carries a narrower bound one call further.
const NARROWINGS: usize = 8;

/// The most a parameter a definition counts down may be for a call of it
/// to walk it apart, once for each step of the count: see
/// [`FunctionWalk::try_specialize_call`].
const COUNTED: u64 = 16;

/// The most walks apart one walk of a definition may take.
const SPECIALIZATION_BUDGET: usize = 64;

/// How many times round narrowing goes again walking apart, once it has
/// settled without: see [`FunctionWalk::try_specialize_call`].
const SPECIALIZATION_PASSES: usize = 3;

/// An entry of what a definition is handed that no call has said yet:
/// joining anything to it is that thing.
const UNSAID: Bound = -INFINITE;

/// What the solver found, by the terms, definitions and slots of the
/// numeric program. Nothing, `None` or [`Bounds::NOTHING`], is what no walk
/// reached.
#[derive(Debug, Default)]
pub(super) struct Solution {
    /// What each term answers, by its Barb term.
    pub terms: Vec<Bounds>,
    /// What each match's value was, by its Barb term.
    pub matched: Vec<Bounds>,
    /// What each call's or constructor's arguments were where it was made,
    /// by its Barb term.
    pub arguments: Vec<Vec<Bounds>>,
    /// What each definition is handed, as its walk starts: `None` where
    /// nothing handed it all of them, or what it is handed cannot all hold.
    pub parameter_bounds: Vec<Option<Vec<Bounds>>>,
    pub result_bounds: Vec<Option<Bounds>>,
    pub slots: Vec<Option<Bounds>>,
    /// How many times each definition was walked while the walk climbed.
    #[cfg(test)]
    pub walks: Vec<usize>,
}

/// Solve `numeric` over the relational domain `D`, relating values in every
/// definition.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "the climb, the narrowing and the walk reading what was handed, in order"
)]
pub(super) fn solve<D: Domain>(numeric: &Numeric) -> Solution {
    let plan = Plan::<D>::new(numeric, D::RELATES);
    let mut stored = Propagation::<D>::start(numeric);
    let count = numeric.functions.len();

    // A sweep walks what is waiting in order, going on past each to the
    // next waiting after it, and the next sweep starts from the first. A
    // round that goes round is gone round until none of it waits before
    // the sweep goes on, so what reads it reads what it settled at rather
    // than each step of its climb.
    let mut waiting: BTreeSet<(usize, usize)> = (0..count).map(|at| (plan.rank[at], at)).collect();
    let mut after = (0, 0);
    loop {
        let next = waiting.range(after..).next().copied();
        let Some(next) = next.or_else(|| {
            stored.grown.sweep += 1;
            waiting.first().copied()
        }) else {
            break;
        };
        waiting.remove(&next);
        let round = next.0;
        if !plan.goes_round[round] {
            after = (round, next.1 + 1);
            let grown = once(numeric, &plan, &mut stored, next.1);
            waiting.extend(grown.into_iter().map(|at| (plan.rank[at], at)));
            continue;
        }
        stored.grown.enter(round);
        let mut at = next.1;
        loop {
            let grown = once(numeric, &plan, &mut stored, at);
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
        after = (round + 1, 0);
    }

    // Widening gives up more than recursion needs it to: a remainder of a
    // count that grew is still below its divisor, and what is handed that
    // remainder is too. Going round again from a bound that holds, without
    // widening, only parameter_bounds away what nothing reaches.
    stored.settled = true;
    for _ in 0..NARROWINGS {
        let next = narrowed(numeric, &plan, &stored);
        if next == stored {
            break;
        }
        stored = next;
    }
    // Then a few times round walking definitions apart, each going down
    // from a bound that holds; not from the start, since what each call
    // answering less says can take many times round to settle.
    stored.apart = true;
    for _ in 0..SPECIALIZATION_PASSES {
        let next = narrowed(numeric, &plan, &stored);
        if next == stored {
            break;
        }
        stored = next;
    }

    let mut arguments = vec![Vec::new(); numeric.terms];
    let (mut terms, mut matched) = (
        vec![Bounds::NOTHING; numeric.terms],
        vec![Bounds::NOTHING; numeric.terms],
    );
    let mut apart = Vec::new();
    for at in 0..count {
        if let Some((_, found)) = walk(
            numeric,
            &plan,
            &stored,
            at,
            (&mut terms, &mut matched),
            Some(&mut arguments),
        ) {
            apart.extend(flattened(&found).apart);
        }
    }
    let mut parameter_bounds: Vec<Option<Vec<Bounds>>> = stored
        .entries
        .iter()
        .enumerate()
        .map(|(at, entry)| {
            started::<D>(&plan.layouts[at], entry)
                .filter(|(_, holds)| *holds)
                .map(|(state, _)| state.values)
        })
        .collect();
    let mut result_bounds = stored.results;
    // A definition walked apart for some calls is handed and answers what
    // each of those walks was and did, besides what its entry says.
    for (at, taken, computed) in apart {
        parameter_bounds[at] = Some(match parameter_bounds[at].take() {
            Some(stored) => stored.iter().zip(&taken).map(|(a, b)| a.or(*b)).collect(),
            None => taken,
        });
        result_bounds[at] = Some(result_bounds[at].map_or(computed, |stored| stored.or(computed)));
    }
    Solution {
        terms: stored.terms,
        matched: stored.matched,
        arguments,
        parameter_bounds,
        result_bounds,
        slots: stored.fields,
        #[cfg(test)]
        walks: plan.walks.into_inner(),
    }
}

/// A definition's last walk while narrowing, and whether calls were walked
/// apart then.
type Walked<D> = (bool, Rc<Kept<D>>);

/// Who calls whom for its answer, who reads each slot, and the parameters
/// each definition counts down.
type Graph<'a> = (&'a [Vec<usize>], &'a [Vec<usize>], &'a [Vec<usize>]);

/// What every definition answers, what its answer was built as, what each
/// slot holds and what each definition was handed.
type Known<'a> = (
    &'a [Option<Bounds>],
    &'a [Shape],
    &'a [Option<Bounds>],
    &'a [Entry],
);

/// What a definition was handed, what held where its walk started, and
/// whether it could all hold.
type Start<D> = (Entry, State<D>, bool);

/// What stays the same while the walk goes round.
struct Plan<D> {
    layouts: Vec<Layout>,
    /// Where each definition comes in the order walked.
    rank: Vec<usize>,
    /// Whether each round goes round: a definition calling itself, or
    /// several calling each other.
    goes_round: Vec<bool>,
    /// Who reads what each definition answers.
    callers: Vec<Vec<usize>>,
    /// Who reads each slot.
    readers: Vec<Vec<usize>>,
    /// The parameters each definition counts down: matched as a step, the
    /// rest handed to itself in their place. A definition going round
    /// alone and counting one down is walked apart by each call handing a
    /// count small enough: see [`FunctionWalk::try_specialize_call`].
    counts_down: Vec<Vec<usize>>,
    /// What a walk of each definition reads, through every walk apart
    /// within it.
    reads: Vec<Reads>,
    /// Each definition's last walk while narrowing, kept for as long as
    /// what it read is as it was.
    walked: RefCell<Vec<Option<Walked<D>>>>,
    /// Which calls have been walked apart, by term.
    specialized_sites: RefCell<Vec<bool>>,
    /// Each walk apart taken, by definition, kept for as long as what it
    /// read is as it was: see [`Kept`].
    kept: RefCell<Vec<Vec<Rc<Kept<D>>>>>,
    thresholds: Thresholds,
    /// What held where each definition's walk last started, and what it
    /// was handed then: a definition walked again for what something it
    /// calls answers, handed the same, starts the same, and closing what
    /// it is handed again would cost a cube of its packs each time.
    started: RefCell<Vec<Option<Start<D>>>>,
    #[cfg(test)]
    walks: RefCell<Vec<usize>>,
}

impl<D: Domain> Plan<D> {
    #[expect(
        clippy::too_many_lines,
        reason = "the call graph, its rounds, the readers of each slot and each definition's packs, in one pass"
    )]
    fn new(numeric: &Numeric, relates: bool) -> Self {
        let count = numeric.functions.len();
        let mut calls = vec![Vec::new(); count];
        let mut callers = vec![Vec::new(); count];
        let mut readers = vec![Vec::new(); numeric.slots];
        let mut result_dependencies = vec![Vec::new(); count];
        for (at, function) in numeric.functions.iter().enumerate() {
            if let Evaluation::Body(body) = &function.evaluation {
                visit(body, &mut |term| match &term.kind {
                    Kind::Call {
                        callee,
                        operation,
                        sequence,
                        ..
                    } => {
                        calls[at].push(super::FnId::at(*callee));
                        // A call of an operation works out its answer from
                        // its operands where it is made, and reads nothing
                        // its callee answers.
                        if operation.is_none() && sequence.is_none() {
                            callers[*callee].push(at);
                            result_dependencies[at].push(*callee);
                        }
                    }
                    Kind::Match { arms, .. } => {
                        for arm in arms {
                            for &(_, field) in &arm.fields {
                                if let Field::Slot { slot, .. } = field {
                                    readers[slot].push(at);
                                }
                            }
                        }
                    }
                    _ => {}
                });
            }
        }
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
        // A caller walking a definition apart reads what that definition's
        // body reads, and so does whatever walks that caller apart.
        for at in 0..count {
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
            for each in &mut readers {
                if each.contains(&at) {
                    each.extend_from_slice(&apart);
                }
            }
        }
        for each in &mut readers {
            each.sort_unstable();
            each.dedup();
        }
        let reads = (0..count)
            .map(|at| Reads::of(numeric, at, (&result_dependencies, &readers, &counts_down)))
            .collect();
        let layouts = numeric
            .functions
            .iter()
            .enumerate()
            .map(|(at, function)| match &function.evaluation {
                Evaluation::Body(body) if relates => super::packs::layout(
                    function,
                    body,
                    (at, &rank, recursive[at]),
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

/// The parameters of definition `at`, taking `params`, that `body` counts
/// down: each matched as a step somewhere, the rest that arm binds handed
/// back to `at` in its place.
fn counted(body: &Block, at: usize, params: usize) -> Vec<usize> {
    // Which parameter each value is, as copied, and which each is the
    // rest of, by level.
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

/// A walk over a body for [`counted`].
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
            Kind::Call {
                callee,
                args,
                operation: None,
                sequence: None,
                ..
            } if *callee == self.at => {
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

/// One walk: what it was handed and what everything else it read held;
/// and what it answered and found.
struct Kept<D> {
    callee: usize,
    entry: Entry,
    read: Read,
    computed: Bounds,
    taken: Vec<Bounds>,
    found: Found<D>,
}

/// What a walk of a definition reads besides what it is handed: the
/// answers of what it calls, the slots it reads, and the entries of what
/// it may walk apart, which say whether it does; through every walk apart
/// within it.
#[derive(Clone, Default)]
struct Reads {
    result_bounds: Vec<usize>,
    slots: Vec<usize>,
    entries: Vec<usize>,
}

impl Reads {
    fn of(
        numeric: &Numeric,
        at: usize,
        (result_dependencies, readers, counts_down): Graph<'_>,
    ) -> Self {
        if !matches!(numeric.functions[at].evaluation, Evaluation::Body(_)) {
            return Self::default();
        }
        // Its own answer too, read by a call of itself.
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
        let mut slots: Vec<usize> = (0..readers.len())
            .filter(|&slot| walked.iter().any(|id| readers[slot].contains(id)))
            .collect();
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

/// What everything a walk reads besides what it is handed holds.
#[derive(PartialEq, Eq)]
struct Read {
    result_bounds: Vec<(Option<Bounds>, Shape)>,
    fields: Vec<Option<Bounds>>,
    entries: Vec<Entry>,
}

impl<D: Domain> Plan<D> {
    /// What the answers and fields a walk apart of `at` reads hold, of
    /// `results`, `answered` and `fields`.
    fn read(&self, at: usize, (results, result_shape, fields, entries): Known<'_>) -> Read {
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

    /// The walk apart of `at` handed `entry` that read what is read now,
    /// where one was kept.
    fn kept(&self, at: usize, entry: &Entry, read: &Read) -> Option<Rc<Kept<D>>> {
        self.kept.borrow()[at]
            .iter()
            .find(|kept| kept.entry == *entry && kept.read == *read)
            .cloned()
    }

    /// The last walk of `at` while narrowing, where it was handed what
    /// `stored` says `at` is handed and read what is read now.
    fn last_walk(&self, at: usize, stored: &Propagation<D>, read: &Read) -> Option<Rc<Kept<D>>> {
        self.walked.borrow()[at]
            .clone()
            .filter(|(apart, last)| {
                // Whether calls are walked apart only matters to one that
                // may walk something apart.
                (*apart == stored.apart || self.reads[at].entries.is_empty())
                    && last.entry == stored.entries[at]
                    && last.read == *read
            })
            .map(|(_, last)| last)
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

/// What `found` found with what every walk apart within it found, each
/// walk apart once however many ways it is reached.
fn flattened<D: Clone>(found: &Found<D>) -> Found<D> {
    let mut flat = Found {
        result_shape: found.result_shape.clone(),
        calls: found.calls.clone(),
        built: found.built.clone(),
        resets: found.resets.clone(),
        apart: found.apart.clone(),
        written: found.written.clone(),
        parts: Vec::new(),
    };
    let mut seen: HashSet<*const Kept<D>> = HashSet::new();
    let mut next: Vec<Rc<Kept<D>>> = found.parts.clone();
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
        flat.apart
            .push((kept.callee, kept.taken.clone(), kept.computed));
        next.extend(found.parts.iter().cloned());
    }
    flat
}

/// Record again what a walk recorded.
fn replay(written: &[(usize, Bounds, bool)], terms: &mut [Bounds], matched: &mut [Bounds]) {
    for &(expr, stored, is_matched) in written {
        let into = if is_matched {
            &mut matched[expr]
        } else {
            &mut terms[expr]
        };
        *into = into.or(stored);
    }
}

/// How a term works its value out, where an answer narrowed later says
/// something of its operands: see [`FunctionWalk::backward`].
fn defined_by(term: &Term) -> Option<Defined> {
    match &term.kind {
        Kind::Call {
            operation: Some(op),
            args,
            ..
        } if args.len() == 2 => Some(Defined::Operation(*op, args[0], args[1])),
        // A sequence's number is its length: what is left after
        // dropping some is the length less as many, so a rest
        // found not empty was dropped fewer than the length.
        Kind::Call {
            sequence: Some(SequenceOperation::Drop),
            args,
            ..
        } if args.len() == 2 => Some(Defined::Operation(Operation::Monus, args[0], args[1])),
        Kind::Copy(from) => Some(Defined::Copy(*from)),
        _ => None,
    }
}

/// Every term of `block`, however deep, each before what its arms hold.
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

/// Where a growing bound is widened to: the next width a machine holds a
/// number in, the most any sequence's length can be, or one less than a
/// number the program takes a remainder by, and no bound past the widest.
/// A value kept below a divisor by a remainder settles there rather than at
/// the next width, and so does a length below the most a length can be: a
/// field copied into itself, or an answer read back by the call that
/// answers it, keeps what it was widened to, which narrowing cannot take
/// back. What holds between two values is widened only to the widths.
///
/// What a definition is handed is widened besides to a number the
/// definition tests that parameter for being. A count stepping up to a
/// number and stopping there by that test settles at it: once no more than
/// the number, a count found not to be it is less, so its step is no more
/// than it either, which no bound past it would ever show. Only the
/// parameter tested stops there: every number a program tests anything for
/// being, taken as a stop for every growing bound, made a bound with none
/// climb through all of them.
struct Thresholds {
    bounds: Vec<Bound>,
    relations: Vec<Bound>,
    /// The numbers each definition tests each of its parameters for being,
    /// least first, by definition and parameter; none for most.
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
        for &(function, param, number) in &numeric.tested {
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

    /// The numbers `function` tests each of its parameters for being.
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

/// What every call so far has handed a definition: each parameter's bounds,
/// and what holds between any two of them, as a domain's entries over the
/// parameters. An entry no call has said is [`UNSAID`].
#[derive(Clone, Debug, PartialEq, Eq)]
struct Entry {
    values: Vec<Option<Bounds>>,
    /// What each parameter was built as, by every call so far.
    records: Vec<Shape>,
    /// The side of `relations`: twice the parameters, where there are two
    /// to relate, and nought otherwise.
    side: usize,
    relations: Vec<Bound>,
}

impl Entry {
    fn new(params: usize) -> Self {
        let side = if params > 1 { 2 * params } else { 0 };
        Self {
            values: vec![None; params],
            records: vec![Shape::Unseen; params],
            side,
            relations: vec![UNSAID; side * side],
        }
    }

    fn relation(&self, from: usize, to: usize) -> Bound {
        self.relations[from * self.side + to]
    }

    /// Take in what one call hands, widened where `widen` says. Answers
    /// whether anything grew.
    fn merge_inputs<D: Domain>(
        &mut self,
        inputs: &CallInputs<D>,
        widen: Option<&Thresholds>,
    ) -> bool {
        self.merge_inputs_with_limits(inputs, widen, &[])
    }

    /// [`Self::merge_inputs`], each parameter's bound stopping, where it is
    /// widened, at the least of `stops` for it that it has not passed.
    fn merge_inputs_with_limits<D: Domain>(
        &mut self,
        inputs: &CallInputs<D>,
        widen: Option<&Thresholds>,
        stops: &[Vec<Bound>],
    ) -> bool {
        let mut grew = false;
        for (at, (stored, &found)) in self.values.iter_mut().zip(&inputs.values).enumerate() {
            let stops = stops.get(at).map_or(&[][..], Vec::as_slice);
            grew |= settle_stopping(stored, found, widen, stops);
        }
        for ((stored, found), value) in self
            .records
            .iter_mut()
            .zip(&inputs.records)
            .zip(&inputs.values)
        {
            // An argument that is nothing is not handed at all.
            if !value.is_nothing() || found.is_some() {
                grew |= stored.take(found.as_ref(), widen);
            }
        }
        let Some(relations) = &inputs.relations else {
            return grew;
        };
        if self.side == 0 {
            return grew;
        }
        for from in 0..self.side {
            for to in 0..self.side {
                let (x, y) = (from / 2, to / 2);
                if x == y || inputs.unknown[x] || inputs.unknown[y] {
                    continue;
                }
                let found = relations.get(from, to);
                let stored = &mut self.relations[from * self.side + to];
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

/// What one call hands the definition it calls.
#[derive(Clone, Debug)]
struct CallInputs<D> {
    values: Vec<Bounds>,
    /// What each argument was built as, where every way it was made is
    /// seen.
    records: Vec<Option<Rc<Record>>>,
    relations: Option<D>,
    /// Arguments nothing is known of yet, which say nothing of how they
    /// relate to the rest.
    unknown: Vec<bool>,
}

/// What the walk has worked out so far.
#[derive(PartialEq, Eq)]
struct Propagation<D> {
    entries: Vec<Entry>,
    results: Vec<Option<Bounds>>,
    /// What each definition's answer was built as.
    result_shape: Vec<Shape>,
    terms: Vec<Bounds>,
    matched: Vec<Bounds>,
    fields: Vec<Option<Bounds>>,
    grown: Growth,
    /// Whether the walk has settled, so that a way nothing reaches is one
    /// nothing will: see [`FunctionWalk::sequence`].
    settled: bool,
    /// Whether calls walk what they call apart: see [`FunctionWalk::try_specialize_call`].
    apart: bool,
    marker: std::marker::PhantomData<D>,
}

/// How each entry, answer and field has grown so far, and where the walk
/// is: which sweep, and which round it is going round, if any.
#[derive(Clone, PartialEq, Eq)]
struct Growth {
    entries: Vec<Grown>,
    results: Vec<Grown>,
    fields: Vec<Grown>,
    sweep: usize,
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
/// definitions are handed grew the time before or this time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Round {
    rank: usize,
    at: usize,
    times: usize,
    inputs: (bool, bool),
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
    /// Start going round the round at `rank`.
    const fn enter(&mut self, rank: usize) {
        self.round = Some(Round {
            rank,
            at: self.rounds,
            times: 0,
            // It is gone round because something it reads grew.
            inputs: (true, false),
        });
        self.rounds += 1;
    }

    /// Go round the round once more.
    const fn again(&mut self) {
        if let Some(round) = &mut self.round {
            round.times += 1;
            round.inputs = (round.inputs.1, false);
        }
    }

    fn grown(&mut self, stored: GrowthKey) -> &mut Grown {
        match stored {
            GrowthKey::Entry(at) => &mut self.entries[at],
            GrowthKey::Result(at) => &mut self.results[at],
            GrowthKey::Field(slot) => &mut self.fields[slot],
        }
    }

    /// Whether `stored` is something the round going round reads.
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

    /// Whether `stored` has grown often enough to be widened: in [`WIDEN`]
    /// sweeps, or as many times round the round going round.
    fn wide(&self, stored: GrowthKey) -> bool {
        let grown = match stored {
            GrowthKey::Entry(at) => self.entries[at],
            GrowthKey::Result(at) => self.results[at],
            GrowthKey::Field(slot) => self.fields[slot],
        };
        grown.sweeps >= WIDEN
            || self
                .round
                .is_some_and(|round| round.at == grown.round && grown.times >= WIDEN)
    }

    /// Count that `stored` grew: once a sweep, and, where the round going
    /// round reads it, once each time round. What a round answers or
    /// builds grows as what it is handed does, and is counted only once
    /// that has stopped growing, since widening what it is handed bounds
    /// it.
    fn grew<D>(&mut self, plan: &Plan<D>, stored: GrowthKey) {
        let within = self.within(plan, stored);
        let mut counted = self.round.filter(|_| within);
        if within && let Some(round) = &mut self.round {
            if matches!(stored, GrowthKey::Entry(_)) {
                round.inputs.1 = true;
            } else if round.inputs.0 || round.inputs.1 {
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
    fn start(numeric: &Numeric) -> Self {
        let count = numeric.functions.len();
        let entries = numeric
            .functions
            .iter()
            .map(|function| {
                let mut stored = Entry::new(function.counts.len());
                if let Some(inputs) = &function.entry_inputs {
                    for (at, &bounds) in inputs.iter().enumerate() {
                        stored.values[at] = Some(bounds);
                    }
                }
                stored
            })
            .collect();
        let mut fields = vec![None; numeric.slots];
        for &(slot, bounds) in &numeric.outside {
            fields[slot] = Some(bounds);
        }
        Self {
            entries,
            results: vec![None; count],
            result_shape: vec![Shape::Unseen; count],
            terms: vec![Bounds::NOTHING; numeric.terms],
            matched: vec![Bounds::NOTHING; numeric.terms],
            fields,
            grown: Growth {
                entries: vec![Grown::NEVER; count],
                results: vec![Grown::NEVER; count],
                fields: vec![Grown::NEVER; numeric.slots],
                sweep: 0,
                round: None,
                rounds: 0,
            },
            settled: false,
            apart: false,
            marker: std::marker::PhantomData,
        }
    }

    /// Take in what one walk found, answering which definitions to walk
    /// again for what grew. `widen` says whether a value growing again may
    /// be widened, which narrowing never does.
    fn learn(&mut self, plan: &Plan<D>, found: Found<D>, widen: bool) -> Vec<usize> {
        let mut again = Vec::new();
        for (slot, bounds) in found.built {
            let wide =
                (widen && self.grown.wide(GrowthKey::Field(slot))).then_some(&plan.thresholds);
            if settle(&mut self.fields[slot], bounds, wide) {
                self.grown.grew(plan, GrowthKey::Field(slot));
                again.extend_from_slice(&plan.readers[slot]);
            }
        }
        for (slot, bounds) in found.resets {
            if self.fields[slot] != Some(bounds) {
                self.fields[slot] = Some(bounds);
                again.extend_from_slice(&plan.readers[slot]);
            }
        }
        for (called, inputs) in found.calls {
            let wide =
                (widen && self.grown.wide(GrowthKey::Entry(called))).then_some(&plan.thresholds);
            let stops = plan.thresholds.tested(called);
            if self.entries[called].merge_inputs_with_limits(&inputs, wide, stops) {
                self.grown.grew(plan, GrowthKey::Entry(called));
                again.push(called);
            }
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
    let (mut terms, mut matched) = (
        std::mem::take(&mut stored.terms),
        std::mem::take(&mut stored.matched),
    );
    #[cfg(test)]
    {
        plan.walks.borrow_mut()[at] += 1;
    }
    let walked = walk(numeric, plan, stored, at, (&mut terms, &mut matched), None)
        .map(|(computed, found)| (computed, flattened(&found)));
    if let Some((_, found)) = &walked {
        replay(&found.written, &mut terms, &mut matched);
    }
    stored.terms = terms;
    stored.matched = matched;
    let Some((computed, mut found)) = walked else {
        return Vec::new();
    };
    let result_shape = found.result_shape.take();
    let mut again = stored.learn(plan, found, true);
    let wide = stored
        .grown
        .wide(GrowthKey::Result(at))
        .then_some(&plan.thresholds);
    let shaped =
        !computed.is_nothing() && stored.result_shape[at].take(result_shape.as_ref(), wide);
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
    let mut next = Propagation::start(numeric);
    next.settled = true;
    next.apart = stored.apart;
    for at in 0..numeric.functions.len() {
        let Some((computed, found)) = walk_narrowing(numeric, plan, stored, at, &mut next) else {
            continue;
        };
        next.results[at] = Some(computed);
        if !computed.is_nothing() {
            next.result_shape[at].take(found.result_shape.as_ref(), None);
        }
        next.learn(plan, found, false);
    }
    // Narrowing widens nothing, so how often anything grew is as it was.
    next.grown = stored.grown.clone();
    next
}

/// One definition's walk while narrowing, recording into `next`: as the
/// last was, where it was handed and read what this one would.
fn walk_narrowing<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    stored: &Propagation<D>,
    at: usize,
    next: &mut Propagation<D>,
) -> Option<(Bounds, Found<D>)> {
    let read = plan.read(
        at,
        (
            &stored.results,
            &stored.result_shape,
            &stored.fields,
            &stored.entries,
        ),
    );
    if let Some(last) = plan.last_walk(at, stored, &read) {
        replay(&last.found.written, &mut next.terms, &mut next.matched);
        return Some((last.computed, last.found.clone()));
    }
    let (computed, found) = walk(
        numeric,
        plan,
        stored,
        at,
        (&mut next.terms, &mut next.matched),
        None,
    )?;
    // A walk apart found again recorded nothing this time.
    let found = flattened(&found);
    replay(&found.written, &mut next.terms, &mut next.matched);
    let kept = Kept {
        callee: at,
        entry: stored.entries[at].clone(),
        read,
        computed,
        taken: Vec::new(),
        found: found.clone(),
    };
    plan.walked.borrow_mut()[at] = Some((stored.apart, Rc::new(kept)));
    Some((computed, found))
}

/// What holds where a definition's walk starts, given what it is handed,
/// closed, and whether it can all hold at once. Nothing, while some
/// parameter has been handed nothing.
#[expect(
    clippy::too_many_lines,
    reason = "each pack built from what a definition is handed, and closed"
)]
fn started<D: Domain>(layout: &Layout, entry: &Entry) -> Option<(State<D>, bool)> {
    let values: Vec<Bounds> = entry.values.iter().copied().collect::<Option<_>>()?;
    let params = values.len();
    let places: Vec<Place> = (0..params).map(|at| layout.place(at)).collect();
    let mut members: Vec<Vec<usize>> = layout
        .sizes
        .iter()
        .map(|&size| vec![usize::MAX; size])
        .collect();
    for (level, place) in places.iter().enumerate() {
        if let Some((pack, at)) = *place {
            members[pack][at] = level;
        }
    }
    let mut packs = Vec::with_capacity(layout.sizes.len());
    let mut empty = false;
    for (pack, &size) in layout.sizes.iter().enumerate() {
        let mut domain = D::top(size);
        for (at, &level) in members[pack].iter().enumerate() {
            if level >= params || values[level].is_nothing() {
                continue;
            }
            domain.assume(Constraint::least(at, Bound::from(values[level].low)));
            if let Some(high) = values[level].high {
                domain.assume(Constraint::most(at, Bound::from(high)));
            }
            if entry.side == 0 {
                continue;
            }
            for (other, &with) in members[pack].iter().enumerate() {
                if with >= params || with == level || values[with].is_nothing() {
                    continue;
                }
                for (from, to) in SIGNS {
                    let bound = entry.relation(node(level, from), node(with, to));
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
        places,
        packs,
        members,
        fresh,
        narrowed: Vec::new(),
    };
    let holds = !empty && (0..layout.sizes.len()).all(|pack| state.sync(pack));
    Some((state, holds))
}

/// The four ways two values' nodes pair.
const SIGNS: [(bool, bool); 4] = [(false, false), (false, true), (true, false), (true, true)];

/// What one definition answers and hands on, given what `stored` knows.
/// Nothing, while nothing has handed it anything.
#[expect(
    clippy::too_many_lines,
    reason = "the cached start and the answers a definition gives without its body, each short"
)]
fn walk<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    stored: &Propagation<D>,
    at: usize,
    (terms, matched): (&mut [Bounds], &mut [Bounds]),
    arguments: Option<&mut [Vec<Bounds>]>,
) -> Option<(Bounds, Found<D>)> {
    let layout = &plan.layouts[at];
    let entry = &stored.entries[at];
    let cached = plan.started.borrow()[at]
        .as_ref()
        .filter(|(from, _, _)| from == entry)
        .map(|(_, state, holds)| (state.clone(), *holds));
    let (state, holds) = if let Some(cached) = cached {
        cached
    } else {
        let (state, holds) = started::<D>(layout, entry)?;
        plan.started.borrow_mut()[at] = Some((entry.clone(), state.clone(), holds));
        (state, holds)
    };
    // What it is handed cannot all hold at once: no call reaches it.
    if !holds {
        return Some((Bounds::NOTHING, Found::default()));
    }
    let body = match &numeric.functions[at].evaluation {
        Evaluation::Known(bounds) => return Some((*bounds, Found::default())),
        Evaluation::Capped(cap) => return Some((state.values[0].and(*cap), Found::default())),
        Evaluation::Operation(op, tags) => {
            let computed = operation(*op, *tags, state.values[0], state.values[1]);
            return Some((computed, Found::default()));
        }
        Evaluation::Body(body) => body,
    };
    let count = state.values.len();
    let budget = Cell::new(SPECIALIZATION_BUDGET);
    let walk = FunctionWalk {
        id: at,
        length: numeric.length,
        numeric,
        plan,
        layouts: &plan.layouts,
        counts_down: &plan.counts_down,
        entries: &stored.entries,
        site: 0,
        context: None,
        budget: &budget,
        results: &stored.results,
        fields: &stored.fields,
        found: Found::default(),
        implied: vec![None; count],
        records: entry.records.iter().map(Shape::record).collect(),
        result_record: None,
        destructured: Vec::new(),
        result_bounds: &stored.result_shape,
        defined: vec![None; count],
        result_implications: None,
        exact: vec![None; count],
        state,
        settled: stored.settled,
        specialize_calls: stored.apart,
        terms,
        matched,
        arguments,
    };
    Some(walk.finish(body))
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
        _ => {
            let changed = *stored != Some(found);
            *stored = Some(found);
            return changed;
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

/// What holds of every value in scope: each one's bounds, and each pack's
/// domain, kept closed and agreeing with the bounds of the values in it. A
/// pack is shared until an arm changes it, so taking a state into an arm
/// copies only what the arm says something of.
#[derive(Clone, Debug)]
struct State<D> {
    values: Vec<Bounds>,
    /// Where each value is in a pack, where it is in one.
    places: Vec<Place>,
    packs: Vec<Rc<D>>,
    /// Which value each place of each pack is, where one in scope is.
    members: Vec<Vec<usize>>,
    /// Whether each value is related to nothing yet, but by its bounds.
    fresh: Vec<bool>,
    /// The values narrowed since this was last emptied, which what they
    /// were worked out from may learn from: see [`FunctionWalk::backward`].
    narrowed: Vec<usize>,
}

impl<D: Domain> State<D> {
    /// Narrow each value of `pack` in scope to what its domain says of it.
    /// Answers whether every one can still be something.
    fn sync(&mut self, pack: usize) -> bool {
        for at in 0..self.members[pack].len() {
            let level = self.members[pack][at];
            let Some(&stored) = self.values.get(level) else {
                continue;
            };
            if self.places[level] != Some((pack, at)) || stored.is_nothing() {
                continue;
            }
            let narrowed = stored.and(self.packs[pack].bounds(at));
            if narrowed.is_nothing() {
                return false;
            }
            if narrowed != stored {
                self.values[level] = narrowed;
                self.narrowed.push(level);
            }
        }
        true
    }

    /// What either of two states holds, of the values both have.
    fn join(&mut self, other: &Self) {
        for (stored, other) in self.values.iter_mut().zip(&other.values) {
            *stored = stored.or(*other);
        }
        for (stored, other) in self.packs.iter_mut().zip(&other.packs) {
            if !Rc::ptr_eq(stored, other) {
                Rc::make_mut(stored).join(other);
            }
        }
    }

    fn pack(&mut self, pack: usize) -> &mut D {
        Rc::make_mut(&mut self.packs[pack])
    }
}

/// How a value was worked out, where a bound on it says something of what
/// it was worked out from.
#[derive(Clone, Copy, Debug)]
enum Defined {
    Copy(Var),
    Operation(Operation, Var, Var),
}

/// How many times round a narrowed answer narrows its operands, and theirs.
const BACKWARD: usize = 4;

/// Something one term said of the values before it, held to be said again
/// where the term's answer is matched.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Said {
    Holds(Constraint),
    Within(usize, Bounds),
    Differ(usize, usize),
}

/// What a value being each of some tags says of the values before it.
type Implications = Vec<(Bounds, Vec<Said>)>;

/// What either of two things said holds: each said by both, the looser.
fn join_said(first: &[Said], second: &[Said]) -> Vec<Said> {
    first
        .iter()
        .filter_map(|&said| match said {
            Said::Holds(constraint) => second.iter().find_map(|other| match *other {
                Said::Holds(other)
                    if other.from == constraint.from && other.to == constraint.to =>
                {
                    Some(Said::Holds(Constraint {
                        bound: constraint.bound.max(other.bound),
                        ..constraint
                    }))
                }
                _ => None,
            }),
            Said::Within(level, bounds) => second.iter().find_map(|other| match *other {
                Said::Within(other, stored) if other == level => {
                    Some(Said::Within(level, bounds.or(stored)))
                }
                _ => None,
            }),
            Said::Differ(..) => second.contains(&said).then_some(said),
        })
        .collect()
}

/// What is known of what a definition's answer, or a parameter, was built
/// as: nothing yet, a record, or that some way it is made is not seen.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
enum Shape {
    #[default]
    Unseen,
    Seen(Rc<Record>),
    Unknown,
}

impl Shape {
    /// The record, where every way the value is made was seen.
    fn record(&self) -> Option<Rc<Record>> {
        match self {
            Self::Seen(record) => Some(Rc::clone(record)),
            Self::Unseen | Self::Unknown => None,
        }
    }

    /// Take in one more way the value is made, `found` (nothing where it is
    /// not seen), widening fields that grow where `widen` says. Answers
    /// whether anything grew.
    fn take(&mut self, found: Option<&Rc<Record>>, widen: Option<&Thresholds>) -> bool {
        let next = match (&*self, found) {
            (Self::Unknown, _) => return false,
            (_, None) => Self::Unknown,
            (Self::Unseen, Some(found)) => Self::Seen(Rc::clone(found)),
            (Self::Seen(stored), Some(found)) => Self::Seen(Rc::new(stored.widened(found, widen))),
        };
        let grew = next != *self;
        *self = next;
        grew
    }
}

/// What a value was built as, every way it is made: each constructor, with
/// what each of its fields was built with. A value made some way not seen
/// -- handed in, answered by a call, read out of a field -- has none, and
/// its fields are what was built into their slots anywhere.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Record(Vec<(usize, Vec<Bounds>)>);

impl Record {
    fn of(ctor: usize, fields: Vec<Bounds>) -> Self {
        Self(vec![(ctor, fields)])
    }

    /// What the value's fields were built with where it is `ctor`; nothing
    /// where it never is.
    fn fields(&self, ctor: usize) -> Option<&[Bounds]> {
        self.0
            .iter()
            .find(|&&(constructor, _)| constructor == ctor)
            .map(|(_, fields)| fields.as_slice())
    }

    /// Either this or `other`, each field that grows widened where `widen`
    /// says, as [`settle`] widens a bound.
    fn widened(&self, other: &Self, widen: Option<&Thresholds>) -> Self {
        let mut joined = self.0.clone();
        for (ctor, fields) in &other.0 {
            if let Some((_, stored)) = joined
                .iter_mut()
                .find(|(constructor, _)| constructor == ctor)
            {
                for (stored, &field) in stored.iter_mut().zip(fields) {
                    let mut kept = Some(*stored);
                    settle(&mut kept, field, widen);
                    *stored = kept.unwrap_or(*stored);
                }
            } else {
                joined.push((*ctor, fields.clone()));
            }
        }
        // In order of constructor, so two records of the same are equal.
        joined.sort_unstable_by_key(|&(ctor, _)| ctor);
        Self(joined)
    }

    /// Either this or `other`.
    fn join(&self, other: &Self) -> Self {
        let mut joined = self.0.clone();
        for (ctor, fields) in &other.0 {
            if let Some((_, stored)) = joined
                .iter_mut()
                .find(|(constructor, _)| constructor == ctor)
            {
                for (stored, &field) in stored.iter_mut().zip(fields) {
                    *stored = stored.or(field);
                }
            } else {
                joined.push((*ctor, fields.clone()));
            }
        }
        joined.sort_unstable_by_key(|&(ctor, _)| ctor);
        Self(joined)
    }
}

/// What every arm a match reaches answers was built as, while each says.
struct Joined {
    record: Option<Rc<Record>>,
    seen: bool,
}

impl Default for Joined {
    fn default() -> Self {
        Self {
            record: None,
            seen: true,
        }
    }
}

impl Joined {
    /// One more arm, answering what was built as `record`, where it says.
    fn take(&mut self, record: Option<Rc<Record>>) {
        match (record, &mut self.record) {
            (Some(built), Some(stored)) => *stored = Rc::new(stored.join(&built)),
            (Some(built), None) if self.seen => self.record = Some(built),
            _ => {
                self.seen = false;
                self.record = None;
            }
        }
    }

    /// What the match answers was built as, given what it answers: nothing
    /// built where no arm is reached.
    fn result_shape(self, computed: Option<Bounds>) -> Option<Rc<Record>> {
        if computed.is_none_or(Bounds::is_nothing) {
            Some(Rc::new(Record(Vec::new())))
        } else {
            self.record
        }
    }
}

/// What one walk hands on.
#[derive(Clone)]
struct Found<D> {
    /// What the definition's answer was built as, where every way it is
    /// made is seen.
    result_shape: Option<Rc<Record>>,
    calls: Vec<(usize, CallInputs<D>)>,
    built: Vec<(usize, Bounds)>,
    resets: Vec<(usize, Bounds)>,
    /// Each definition walked apart: what it was handed and answered.
    apart: Vec<(usize, Vec<Bounds>, Bounds)>,
    /// What each term recorded held, and each value matched where it says
    /// so, in order.
    written: Vec<(usize, Bounds, bool)>,
    /// Walks apart, each with what it found besides.
    parts: Vec<Rc<Kept<D>>>,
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
        }
    }
}

/// One walk over one definition.
struct FunctionWalk<'a, D> {
    id: usize,
    length: Option<Bounds>,
    numeric: &'a Numeric,
    plan: &'a Plan<D>,
    layouts: &'a [Layout],
    counts_down: &'a [Vec<usize>],
    /// What each definition's entry was handed.
    entries: &'a [Entry],
    /// The term of the call being walked.
    site: usize,
    /// What this walk was handed, where it walks its definition apart for
    /// one call: see [`FunctionWalk::try_specialize_call`].
    context: Option<Vec<Bounds>>,
    /// How many more walks apart this walk, and every walk apart within
    /// it, may take.
    budget: &'a Cell<usize>,
    results: &'a [Option<Bounds>],
    fields: &'a [Option<Bounds>],
    found: Found<D>,
    state: State<D>,
    settled: bool,
    /// Whether calls walk what they call apart.
    specialize_calls: bool,
    /// What each value being one tag says of the values before it.
    implied: Vec<Option<Rc<Implications>>>,
    /// What each value in scope was built as, where every way it was made
    /// is seen: see [`Record`].
    records: Vec<Option<Rc<Record>>>,
    /// The record of what the term last worked out, where it has one.
    result_record: Option<Rc<Record>>,
    /// Each value an arm in scope took apart: its constructor and the
    /// values its fields were bound to.
    destructured: Vec<(Var, usize, Vec<Var>)>,
    /// What each definition's answer was built as.
    result_bounds: &'a [Shape],
    /// How each value was worked out, where from operands a narrowed
    /// answer says something of: see [`super::backward`].
    defined: Vec<Option<Defined>>,
    /// What the term last worked out says, where it says anything.
    result_implications: Option<Rc<Implications>>,
    /// The natural each value is outright, where past what a bound says.
    exact: Vec<Option<u128>>,
    terms: &'a mut [Bounds],
    matched: &'a mut [Bounds],
    arguments: Option<&'a mut [Vec<Bounds>]>,
}

impl<D: Domain> FunctionWalk<'_, D> {
    fn finish(mut self, body: &Block) -> (Bounds, Found<D>) {
        let computed = self.block(body);
        self.found.result_shape = self.result_record.take();
        (computed, self.found)
    }

    fn layout(&self) -> &Layout {
        &self.layouts[self.id]
    }

    fn block(&mut self, block: &Block) -> Bounds {
        for statement in &block.statements {
            let term = &statement.term;
            let stored = self.term(term);
            if matches!(term.kind, Kind::Call { never: true, .. }) {
                self.record(term.expr, stored);
                return Bounds::NOTHING;
            }
            let implied = self.result_implications.take();
            let record = self.result_record.take();
            let exact = match term.kind {
                Kind::Const { exact, .. } => exact,
                Kind::Copy(from) => self.exact[from],
                _ => None,
            };
            let level = self.state.values.len();
            let place = self.layout().place(statement.site);
            self.push(stored, place);
            self.implied.push(implied);
            self.records.push(record);
            self.defined.push(defined_by(term));
            self.exact.push(exact);
            self.relate(level, term);
            let stored = self.state.values[level];
            self.record(term.expr, stored);
        }
        let stored = self.term(&block.tail);
        self.record(block.tail.expr, stored);
        stored
    }

    /// Bind the next value to `stored`, related to nothing yet.
    fn push(&mut self, stored: Bounds, place: Place) {
        let level = self.state.values.len();
        self.state.values.push(stored);
        self.state.places.push(place);
        self.state.fresh.push(true);
        if let Some((pack, at)) = place {
            self.state.members[pack][at] = level;
            let domain = self.state.pack(pack);
            domain.forget(at);
            if !stored.is_nothing() {
                domain.introduce(at, stored);
            }
        }
    }

    /// Narrow `level` to `bounds`, answering whether it can still be
    /// anything at all.
    fn narrow(&mut self, level: usize, bounds: Bounds) -> bool {
        let stored = self.state.values[level];
        let narrowed = stored.and(bounds);
        if narrowed.is_nothing() {
            return false;
        }
        if narrowed == stored {
            return true;
        }
        self.state.values[level] = narrowed;
        self.state.narrowed.push(level);
        let Some((pack, at)) = self.state.places[level] else {
            return true;
        };
        self.state.pack(pack).narrow(at, narrowed) && self.state.sync(pack)
    }

    /// Say `constraint` of the values it names, answering whether they can
    /// all still be something.
    fn constrain(&mut self, constraint: Constraint) -> bool {
        // A value less itself is nought.
        if constraint.from == constraint.to {
            return constraint.bound >= 0;
        }
        let (x, y) = constraint.variables();
        self.state.fresh[x] = false;
        self.state.fresh[y] = false;
        let (first, second) = (self.state.values[x], self.state.values[y]);
        if first.is_nothing() || second.is_nothing() {
            return false;
        }
        if let (Some((pack, at)), Some((with, other))) =
            (self.state.places[x], self.state.places[y])
            && pack == with
        {
            if !self.state.pack(pack).add(constraint.renamed(at, other)) {
                return false;
            }
            return self.state.sync(pack);
        }
        let (first, second) = by_bounds(constraint, first, second);
        self.narrow(x, first) && self.narrow(y, second)
    }

    /// Say `x - y` lies between `least` and `most`, where each is said.
    fn between(&mut self, x: usize, y: usize, least: Option<Bound>, most: Option<Bound>) {
        if self.state.values[x].is_nothing() || self.state.values[y].is_nothing() {
            return;
        }
        // Between two values not in one pack, a value just worked out from
        // another by intervals says nothing of it intervals do not.
        let (Some((pack, at)), Some((with, other))) = (self.state.places[x], self.state.places[y])
        else {
            return;
        };
        if pack != with {
            return;
        }
        // A value just bound and related to nothing yet holds what the
        // other does, moved: its row is the other's, in time linear in the
        // pack.
        if self.state.fresh.get(x).copied().unwrap_or(false) {
            self.state.fresh[x] = false;
            if self.state.pack(pack).assign(at, other, least, most) {
                self.state.sync(pack);
            }
            return;
        }
        // Both ends at once: they go through the same four nodes.
        self.state.fresh[x] = false;
        self.state.fresh[y] = false;
        let mut said = Vec::with_capacity(2);
        if let Some(most) = most {
            said.push(Constraint::difference(at, other, most));
        }
        if let Some(least) = least {
            said.push(Constraint::difference(other, at, -least));
        }
        if self.state.pack(pack).add_all(&said) {
            self.state.sync(pack);
        }
    }

    /// What a statement says of how it stands to the values it was worked
    /// out from.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each kind of term a statement relates to its operands"
    )]
    fn relate(&mut self, level: usize, term: &Term) {
        if self.state.values[level].is_nothing() {
            return;
        }
        let low = |stored: Bounds| Some(Bound::from(stored.low));
        let high = |stored: Bounds| stored.high.map(Bound::from);
        match &term.kind {
            Kind::Copy(from) => self.between(level, *from, Some(0), Some(0)),
            Kind::Build { args, built, .. } => match built {
                Built::Wrap => self.between(level, args[0], Some(0), Some(0)),
                Built::Step(rest) | Built::Push(rest) => {
                    self.between(level, args[*rest], Some(1), Some(1));
                }
                Built::Empty | Built::Tag(_) => {}
            },
            Kind::Call {
                args,
                operation,
                sequence,
                ..
            } => {
                let stored = |at: usize| self.state.values[args[at]];
                match (operation, sequence) {
                    (Some(Operation::Add), _)
                    | (None, Some(SequenceOperation::Prepend | SequenceOperation::ReverseOnto)) => {
                        let (a, b) = (stored(0), stored(1));
                        self.between(level, args[0], low(b), high(b));
                        self.between(level, args[1], low(a), high(a));
                    }
                    (Some(Operation::Monus), _) | (None, Some(SequenceOperation::Drop)) => {
                        let b = stored(1);
                        self.between(level, args[0], high(b).map(|high| -high), Some(0));
                    }
                    (None, Some(SequenceOperation::Length | SequenceOperation::Replace)) => {
                        self.between(level, args[0], Some(0), Some(0));
                    }
                    (None, Some(SequenceOperation::Append)) => {
                        self.between(level, args[0], Some(1), Some(1));
                    }
                    (None, Some(SequenceOperation::Take)) => {
                        self.between(level, args[0], None, Some(0));
                        self.between(level, args[1], None, Some(0));
                    }
                    _ => {}
                }
            }
            Kind::Const { .. } | Kind::Match { .. } => {}
        }
    }

    /// Say everything in `said`, answering whether the values it names can
    /// all still be something. Constraints within one pack are said
    /// together, and the pack closed once where they are many.
    fn apply(&mut self, said: &[Said]) -> bool {
        let mut packed: Vec<Vec<Constraint>> = vec![Vec::new(); self.state.packs.len()];
        for &said in said {
            let holds = match said {
                Said::Holds(constraint) => {
                    let (x, y) = constraint.variables();
                    if constraint.from != constraint.to
                        && let (Some((pack, at)), Some((with, other))) =
                            (self.state.places[x], self.state.places[y])
                        && pack == with
                        && !self.state.values[x].is_nothing()
                        && !self.state.values[y].is_nothing()
                    {
                        self.state.fresh[x] = false;
                        self.state.fresh[y] = false;
                        packed[pack].push(constraint.renamed(at, other));
                        true
                    } else {
                        self.constrain(constraint)
                    }
                }
                Said::Within(level, bounds) => self.narrow(level, bounds),
                Said::Differ(a, b) => {
                    let (first, second) = (self.state.values[a], self.state.values[b]);
                    self.narrow(a, exclude(first, second)) && self.narrow(b, exclude(second, first))
                }
            };
            if !holds {
                return false;
            }
        }
        for (pack, constraints) in packed.into_iter().enumerate() {
            if constraints.is_empty() {
                continue;
            }
            let holds = self.state.pack(pack).add_all(&constraints);
            if !holds || !self.state.sync(pack) {
                return false;
            }
        }
        true
    }

    /// What holds now of the first `level` values beyond what held in
    /// `outer`: each value narrowed, and each constraint between two of
    /// them tightened.
    fn said_since(&self, outer: &State<D>, level: usize) -> Vec<Said> {
        let mut said: Vec<Said> = (0..level)
            .filter(|&at| self.state.values[at] != outer.values[at])
            .map(|at| Said::Within(at, self.state.values[at]))
            .collect();
        for (pack, members) in outer.members.iter().enumerate() {
            let (now, before) = (&self.state.packs[pack], &outer.packs[pack]);
            if Rc::ptr_eq(now, before) || now == before {
                continue;
            }
            let live: Vec<(usize, usize)> = members
                .iter()
                .enumerate()
                .filter(|&(at, &member)| member < level && outer.places[member] == Some((pack, at)))
                .map(|(at, &level)| (at, level))
                .collect();
            for (index, &(at, first)) in live.iter().enumerate() {
                for &(other, second) in &live[index + 1..] {
                    for (from, to) in SIGNS {
                        let bound = now.get(node(at, from), node(other, to));
                        if bound < before.get(node(at, from), node(other, to)) {
                            said.push(Said::Holds(Constraint {
                                from: node(first, from),
                                to: node(second, to),
                                bound,
                            }));
                        }
                    }
                }
            }
        }
        said
    }

    /// Hold what a term answers against its Barb term.
    fn record(&mut self, expr: usize, stored: Bounds) {
        self.found.written.push((expr, stored, false));
        self.terms[expr] = self.terms[expr].or(stored);
    }

    /// What a term answers, with what each argument it hands holds where it
    /// is handed.
    #[expect(clippy::too_many_lines, reason = "one arm for each kind of term")]
    fn term(&mut self, term: &Term) -> Bounds {
        if let Some(arguments) = &mut self.arguments
            && let Kind::Call { args, .. } | Kind::Build { args, .. } = &term.kind
        {
            let found = &mut arguments[term.expr];
            found.resize(args.len(), Bounds::NOTHING);
            for (bound, &arg) in found.iter_mut().zip(args) {
                *bound = bound.or(self.state.values[arg]);
            }
        }
        self.result_implications = None;
        self.result_record = None;
        match &term.kind {
            Kind::Copy(from) => {
                self.result_implications.clone_from(&self.implied[*from]);
                self.result_record = self.record_of(*from);
                self.state.values[*from]
            }
            Kind::Const {
                value,
                stores,
                resets,
                record,
                ..
            } => {
                self.found.built.extend_from_slice(stores);
                self.found.resets.extend_from_slice(resets);
                self.result_record = record
                    .as_ref()
                    .map(|(ctor, fields)| Rc::new(Record::of(*ctor, fields.clone())));
                *value
            }
            Kind::Build {
                ctor,
                args,
                slots,
                built,
            } => {
                for (at, &arg) in args.iter().enumerate() {
                    self.found.built.push((slots + at, self.state.values[arg]));
                }
                let fields = args.iter().map(|&arg| self.state.values[arg]).collect();
                self.result_record = Some(Rc::new(Record::of(*ctor, fields)));
                match *built {
                    Built::Wrap => args
                        .first()
                        .map_or(Bounds::ANY, |&arg| self.state.values[arg]),
                    Built::Empty => Bounds::at(0),
                    Built::Step(rest) => args
                        .get(rest)
                        .map_or(Bounds::ANY, |&arg| self.state.values[arg].up()),
                    // No sequence is longer than the longest one can be.
                    Built::Push(rest) => args
                        .get(rest)
                        .map_or(Bounds::ANY, |&arg| self.state.values[arg].up())
                        .and(self.numeric.pushed.unwrap_or(Bounds::ANY)),
                    Built::Tag(tag) => Bounds::at(tag),
                }
            }
            Kind::Call {
                callee,
                args,
                operation,
                tags,
                sequence,
                float,
                never,
            } => {
                self.site = term.expr;
                self.call(
                    *callee,
                    args,
                    (*operation, *tags, *sequence),
                    float.as_ref(),
                    *never,
                )
            }
            Kind::Match {
                on,
                arms,
                tracks_implications,
            } => {
                self.found
                    .written
                    .push((term.expr, self.state.values[*on], true));
                self.matched[term.expr] = self.matched[term.expr].or(self.state.values[*on]);
                self.branch(*on, arms, *tracks_implications)
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "an operation, a sequence operation, a call walked apart and one that is not, each short"
    )]
    fn call(
        &mut self,
        callee: usize,
        args: &[Var],
        (operation_of, tags, sequence_of): (
            Option<Operation>,
            (u64, u64),
            Option<SequenceOperation>,
        ),
        float: Option<&(Bounds, Vec<usize>)>,
        never: bool,
    ) -> Bounds {
        let stored: Vec<Bounds> = args.iter().map(|&at| self.state.values[at]).collect();
        let mut computed = match (operation_of, sequence_of) {
            (Some(op), _) => operation(op, tags, stored[0], stored[1]),
            (None, Some(op)) => self.sequence(op, &stored),
            // A number handed on as a list's length is no more than it was,
            // nor than the cap.
            (None, None)
                if let Evaluation::Capped(cap) = &self.numeric.functions[callee].evaluation =>
            {
                stored[0].and(*cap)
            }
            (None, None)
                if float.is_none()
                    && let Some((computed, record)) =
                        self.try_specialize_call(callee, args, &stored) =>
            {
                self.result_record = record;
                return if never { Bounds::NOTHING } else { computed };
            }
            // A call walked apart before and not now: what the definition's
            // entry was handed does not take it in, so what it answered
            // says nothing of it.
            (None, None) if !self.covered(callee, args, &stored) => {
                self.result_record = None;
                Bounds::ANY
            }
            (None, None) => {
                // An answer not yet seen is nothing yet, as its bound is.
                self.result_record = match &self.result_bounds[callee] {
                    Shape::Unseen => Some(Rc::new(Record(Vec::new()))),
                    shape => shape.record(),
                };
                self.results[callee].unwrap_or(Bounds::NOTHING)
            }
        };
        // A remainder is below its divisor, even one past what a bound can
        // say exactly, so `n % 2^64` is a number a word holds.
        if operation_of == Some(Operation::Mod)
            && let Some(divisor) = self.exact[args[1]]
            && let Ok(greatest) = u64::try_from(divisor.saturating_sub(1))
            && divisor > 0
        {
            computed = computed.and(Bounds {
                low: 0,
                high: Some(greatest),
            });
        }
        // A machine's float operation may answer any pattern of the format,
        // built into each wrapper out of sight.
        if let Some((pattern, slots)) = float {
            for &slot in slots {
                self.found.built.push((slot, *pattern));
            }
            computed = computed.or(*pattern);
        }
        if let Some(compare @ (Operation::Equals { .. } | Operation::LessThan { .. })) =
            operation_of
        {
            self.result_implications = Some(Rc::new(compared(compare, tags, args)));
        }
        let inputs = self.build_call_inputs(callee, args, stored);
        self.found.calls.push((callee, inputs));
        if never { Bounds::NOTHING } else { computed }
    }

    /// What a call hands `called`: its arguments' bounds, and what holds
    /// between any two its packs relate. A definition handing itself one
    /// of its own parameters unchanged hands it nothing it was not already
    /// handed, and one handing on no more than a parameter hands only how
    /// low it goes, so a bound widened while callers settled comes back
    /// down when they do; one handing on no less hands only how high it
    /// goes, so a low bound comes up to what its callers hand at once
    /// rather than one step for each time round.
    fn build_call_inputs(
        &self,
        called: usize,
        atoms: &[usize],
        mut values: Vec<Bounds>,
    ) -> CallInputs<D> {
        let unknown: Vec<bool> = values.iter().map(|stored| stored.is_nothing()).collect();
        let relates = D::RELATES && self.layouts[called].relates_parameters(atoms.len());
        let relations = relates.then(|| self.related(atoms, &values));
        // A walk apart was handed what the definition's entry may not have
        // been, so it hands its parameters on as they are.
        if called == self.id && self.context.is_none() {
            for (at, &atom) in atoms.iter().enumerate() {
                if atom == at {
                    values[at] = Bounds::NOTHING;
                } else if self.no_more(atom, at) && !values[at].is_nothing() {
                    values[at] = Bounds::at(values[at].low);
                } else if self.no_more(at, atom) && !values[at].is_nothing() {
                    values[at] = values[at].high.map_or(
                        Bounds {
                            low: self.state.values[at].low,
                            high: None,
                        },
                        Bounds::at,
                    );
                }
            }
        }
        let records = atoms.iter().map(|&atom| self.record_of(atom)).collect();
        CallInputs {
            values,
            records,
            relations,
            unknown,
        }
    }

    /// What a call of `callee` answers, walked apart from every other
    /// call: where `callee` counts a parameter down and this call hands it
    /// one small enough, its body is walked for what this call hands
    /// alone, and each call of itself it makes handing that count smaller
    /// still is walked apart in turn, as deep as the count goes. What one
    /// definition answers for every call joined is widened as it goes
    /// round; this is not, the count only ever going down. `None` where
    /// the call is to be handed to the definition's entry as any other.
    fn try_specialize_call(
        &mut self,
        callee: usize,
        args: &[Var],
        stored: &[Bounds],
    ) -> Option<(Bounds, Option<Rc<Record>>)> {
        // Only once the walk has settled: going down from a bound that
        // holds, a call answering less than every call joined only parameter_bounds
        // away what nothing reaches.
        if !self.specialize_calls {
            return None;
        }
        // A call of one whose answer every call joined says is no wider
        // than a word's half has little to gain.
        let counted = &self.counts_down[callee];
        if counted.is_empty() {
            return None;
        }
        // A call the definition's entry does not take in is walked apart
        // however many walks apart there have been.
        let forced = !self.covered(callee, args, stored);
        if !forced
            && callee != self.id
            && self.results[callee].is_some_and(|computed| {
                computed
                    .high
                    .is_some_and(|high| u32::try_from(high).is_ok())
            })
        {
            return None;
        }
        let small = |at: usize| stored[at].high.is_some_and(|high| high <= COUNTED);
        let goes = if callee == self.id {
            let context = self.context.as_ref()?;
            counted.iter().any(|&at| {
                small(at)
                    && stored[at]
                        .high
                        .zip(context[at].high)
                        .is_some_and(|(x, y)| x < y)
            })
        } else {
            counted.iter().any(|&at| small(at))
        };
        if !goes || (self.budget.get() == 0 && !forced) {
            return None;
        }
        self.plan.specialized_sites.borrow_mut()[self.site] = true;
        // An argument nothing is known of yet is nothing yet, as an
        // answer not yet seen is.
        if stored.iter().any(|value| value.is_nothing()) {
            return Some((Bounds::NOTHING, Some(Rc::new(Record(Vec::new())))));
        }
        self.evaluate_call_context(callee, args, stored)
    }

    /// What a call of `callee` walked apart answers, as [`Self::try_specialize_call`]
    /// says.
    #[expect(
        clippy::too_many_lines,
        reason = "a kept walk, or a fresh one built field by field and kept"
    )]
    fn evaluate_call_context(
        &mut self,
        callee: usize,
        args: &[Var],
        stored: &[Bounds],
    ) -> Option<(Bounds, Option<Rc<Record>>)> {
        let inputs = self.unmodified_inputs(callee, args, stored.to_vec());
        let mut entry = Entry::new(args.len());
        entry.merge_inputs(&inputs, None);
        let read = self.plan.read(
            callee,
            (self.results, self.result_bounds, self.fields, self.entries),
        );
        // The last walk gathers what each call hands, which only walking
        // gathers.
        if self.arguments.is_none()
            && let Some(kept) = self.plan.kept(callee, &entry, &read)
        {
            return Some(self.record_specialization(&kept));
        }
        // Only a walk taken counts against the budget: one kept is cheap.
        self.budget.set(self.budget.get().saturating_sub(1));
        let layout = &self.layouts[callee];
        let (state, holds) = started::<D>(layout, &entry)?;
        let Evaluation::Body(body) = &self.numeric.functions[callee].evaluation else {
            return None;
        };
        if !holds {
            return Some((Bounds::NOTHING, Some(Rc::new(Record(Vec::new())))));
        }
        let count = state.values.len();
        let walk = FunctionWalk {
            id: callee,
            length: self.length,
            numeric: self.numeric,
            plan: self.plan,
            layouts: self.layouts,
            counts_down: self.counts_down,
            entries: self.entries,
            site: 0,
            context: Some(state.values.clone()),
            budget: self.budget,
            results: self.results,
            fields: self.fields,
            found: Found::default(),
            implied: vec![None; count],
            records: entry.records.iter().map(Shape::record).collect(),
            result_record: None,
            destructured: Vec::new(),
            result_bounds: self.result_bounds,
            defined: vec![None; count],
            result_implications: None,
            exact: vec![None; count],
            settled: self.settled,
            specialize_calls: self.specialize_calls,
            terms: &mut *self.terms,
            matched: &mut *self.matched,
            arguments: self.arguments.as_deref_mut(),
            state,
        };
        let taken = walk.state.values.clone();
        let (computed, found) = walk.finish(body);
        let kept = Rc::new(Kept {
            callee,
            entry,
            read,
            computed,
            taken,
            found,
        });
        self.plan.keep(callee, Rc::clone(&kept));
        Some(self.record_specialization(&kept))
    }

    /// Take in what a walk apart found, answering what it did.
    ///
    /// What it found is kept as it is, not copied in: a walk apart reached
    /// again and again, as through a definition calling itself twice,
    /// would otherwise be copied in once for every way it is reached. See
    /// [`flattened`].
    fn record_specialization(&mut self, kept: &Rc<Kept<D>>) -> (Bounds, Option<Rc<Record>>) {
        self.found.parts.push(Rc::clone(kept));
        (kept.computed, kept.found.result_shape.clone())
    }

    /// Whether what `callee`'s entry was handed takes in what this call
    /// hands it, so that what it answered holds of this call: always,
    /// until calls are walked apart, since until then every call hands
    /// its entry what it hands.
    fn covered(&self, callee: usize, args: &[Var], stored: &[Bounds]) -> bool {
        // A call never walked apart has handed the entry what it hands
        // each time round.
        if !self.specialize_calls
            || self.counts_down[callee].is_empty()
            || !self.plan.specialized_sites.borrow()[self.site]
        {
            return true;
        }
        let inputs = self.build_call_inputs(callee, args, stored.to_vec());
        let mut entry = self.entries[callee].clone();
        !entry.merge_inputs(&inputs, None)
    }

    /// What a call hands `called`, each argument as it is.
    fn unmodified_inputs(
        &self,
        called: usize,
        atoms: &[usize],
        values: Vec<Bounds>,
    ) -> CallInputs<D> {
        let unknown: Vec<bool> = values.iter().map(|stored| stored.is_nothing()).collect();
        let relates = D::RELATES && self.layouts[called].relates_parameters(atoms.len());
        let relations = relates.then(|| self.related(atoms, &values));
        let records = atoms.iter().map(|&atom| self.record_of(atom)).collect();
        CallInputs {
            values,
            records,
            relations,
            unknown,
        }
    }

    /// Whether value `first` is known to be no more than value `second`.
    fn no_more(&self, first: usize, second: usize) -> bool {
        match (self.state.places[first], self.state.places[second]) {
            (Some((pack, x)), Some((with, y))) if pack == with => {
                self.state.packs[pack].get(node(x, false), node(y, false)) <= 0
            }
            _ => false,
        }
    }

    /// What holds between any two of `atoms`, held as `values`, over their
    /// places: what their pack says where one holds both, and what their
    /// bounds say in any case.
    fn related(&self, atoms: &[usize], values: &[Bounds]) -> D {
        let most = |stored: Bounds, negated: bool| -> Bound {
            if negated {
                -Bound::from(stored.low)
            } else {
                stored.high.map_or(INFINITE, Bound::from)
            }
        };
        let mut domain = D::top(atoms.len());
        for (at, &first) in atoms.iter().enumerate() {
            for (other, &second) in atoms.iter().enumerate().skip(at + 1) {
                if first == second {
                    domain.assume(Constraint::difference(at, other, 0));
                    domain.assume(Constraint::difference(other, at, 0));
                }
                let packed = match (self.state.places[first], self.state.places[second]) {
                    (Some((pack, x)), Some((with, y))) if pack == with => {
                        Some((&self.state.packs[pack], x, y))
                    }
                    _ => None,
                };
                for (from, to) in SIGNS {
                    let (u, v) = (most(values[at], from), most(values[other], !to));
                    let mut bound = if u >= INFINITE || v >= INFINITE {
                        INFINITE
                    } else {
                        u + v
                    };
                    if let Some((stored, x, y)) = packed {
                        bound = bound.min(stored.get(node(x, from), node(y, to)));
                    }
                    domain.assume(Constraint {
                        from: node(at, from),
                        to: node(other, to),
                        bound,
                    });
                }
            }
        }
        domain
    }

    /// How many elements a sequence operation answers, from its operands.
    fn sequence(&self, op: SequenceOperation, stored: &[Bounds]) -> Bounds {
        let counted = match op {
            SequenceOperation::Length | SequenceOperation::Replace => stored[0],
            SequenceOperation::Append => stored[0].up(),
            SequenceOperation::ReverseOnto | SequenceOperation::Prepend => {
                stored[0].plus(stored[1])
            }
            SequenceOperation::Drop => stored[0].monus(stored[1]),
            SequenceOperation::Take => fewer(stored[0], stored[1]),
        };
        let length = self.length.unwrap_or(Bounds::ANY);
        // On a way nothing reaches, what any length can be: a definition
        // handed only that is still handed a length, which a word holds.
        // Only once the walk has settled: before then, a way not reached
        // yet may be reached with a shorter one, and what is handed only
        // ever grows.
        if counted.is_nothing() {
            return if self.settled { length } else { counted };
        }
        counted.and(length)
    }

    /// Each arm in turn, with what the constructor it matched says of the
    /// value it took apart. What the match holds is what any arm holds, and
    /// what holds after it is what held at the end of any arm that answers.
    fn branch(&mut self, on: Var, arms: &[Arm], tracks_implications: bool) -> Bounds {
        let mut computed = None;
        let mut built = Joined::default();
        let outer = self.state.clone();
        let level = outer.values.len();
        let mut surviving: Option<State<D>> = None;
        let mut implications: Implications = Vec::new();
        for arm in arms {
            // An arm only adds values to these, and parameter_bounds back what it
            // borrows, so what it added is all there is to take away.
            self.state.clone_from(&outer);
            self.truncate(level);
            if !self.enter(on, arm) {
                continue;
            }
            let found = self.block(&arm.body);
            let result_shape = self.result_implications.take();
            let record = self.result_record.take();
            computed = Some(computed.map_or(found, |stored: Bounds| stored.or(found)));
            if found.is_nothing() {
                continue;
            }
            built.take(record);
            if tracks_implications {
                self.gather(&mut implications, found, result_shape, &outer, level);
                // What the arm answers, as the value the match binds at
                // `level`, beside what it said of the values before.
                if let Some((_, said)) = implications.last_mut() {
                    said.extend(self.collect_implications(&arm.body.tail, level));
                }
            }
            self.state.values.truncate(level);
            self.state.places.truncate(level);
            self.state.fresh.truncate(level);
            if let Some(surviving) = &mut surviving {
                surviving.join(&self.state);
            } else {
                surviving = Some(self.state.clone());
            }
        }
        self.state = surviving.unwrap_or(outer);
        self.truncate(level);
        self.result_implications = (!implications.is_empty()).then(|| Rc::new(implications));
        self.result_record = built.result_shape(computed);
        // Where no arm is reached, nothing is.
        computed.unwrap_or(Bounds::NOTHING)
    }

    /// Forget what is said of each value from `level` on.
    fn truncate(&mut self, level: usize) {
        self.implied.truncate(level);
        self.records.truncate(level);
        self.defined.truncate(level);
        self.exact.truncate(level);
        self.destructured
            .retain(|(_, _, fields)| fields.iter().all(|&field| field < level));
    }

    /// What `value` was built as: where an arm in scope took it apart, its
    /// constructor with what each field holds now, which narrowing since
    /// may have learned more of than the record it came with says.
    fn record_of(&self, value: Var) -> Option<Rc<Record>> {
        let Some((_, ctor, fields)) = self.destructured.iter().rev().find(|(on, ..)| *on == value)
        else {
            return self.records[value].clone();
        };
        let stored = fields
            .iter()
            .map(|&field| self.state.values[field])
            .collect();
        Some(Rc::new(Record::of(*ctor, stored)))
    }

    /// Add what the arm just walked, answering `found`, says of the values
    /// before the match to what each tag says.
    fn gather(
        &self,
        implications: &mut Implications,
        found: Bounds,
        result_shape: Option<Rc<Implications>>,
        outer: &State<D>,
        level: usize,
    ) {
        let said = self.said_since(outer, level);
        let Some(result_shape) = result_shape else {
            implications.push((found, said));
            return;
        };
        let before = |said: &Said| match *said {
            Said::Holds(constraint) => {
                let (x, y) = constraint.variables();
                x < level && y < level
            }
            Said::Within(at, _) => at < level,
            Said::Differ(a, b) => a < level && b < level,
        };
        for (tags, inner) in result_shape.iter() {
            let tags = tags.and(found);
            if tags.is_nothing() {
                continue;
            }
            let mut both = said.clone();
            both.extend(inner.iter().filter(|said| before(said)));
            implications.push((tags, both));
        }
    }

    /// How what `tail` answers stands to the values before `level`, as the
    /// value at `level`: the value it copies, or that and a number known
    /// outright.
    fn collect_implications(&self, tail: &Term, level: usize) -> Vec<Said> {
        let equal = |of: Var, more: Bound| {
            vec![
                Said::Holds(Constraint::difference(level, of, more)),
                Said::Holds(Constraint::difference(of, level, -more)),
            ]
        };
        match &tail.kind {
            Kind::Copy(from) if *from < level => equal(*from, 0),
            Kind::Call {
                operation: Some(Operation::Add),
                args,
                ..
            } if args.len() == 2 => {
                let known = |at: Var| self.exact[at].and_then(|exact| Bound::try_from(exact).ok());
                match (args[0], args[1]) {
                    (a, b) if a < level && known(b).is_some() => equal(a, known(b).unwrap_or(0)),
                    (a, b) if b < level && known(a).is_some() => equal(b, known(a).unwrap_or(0)),
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        }
    }

    /// Whether an arm can be reached, and if so what it says on entry: the
    /// value matched narrowed to what the constructor says, the fields
    /// bound, and what the value being that tag says of others.
    fn enter(&mut self, on: Var, arm: &Arm) -> bool {
        self.state.narrowed.clear();
        self.entered(on, arm) && self.backward()
    }

    /// What a narrowed answer says of its operands, and theirs of theirs:
    /// each value narrowed on entering an arm that was worked out by an
    /// operation narrows what it was worked out from, a few times round.
    fn backward(&mut self) -> bool {
        for _ in 0..BACKWARD {
            let mut narrowed = std::mem::take(&mut self.state.narrowed);
            narrowed.retain(|&at| self.defined.get(at).copied().flatten().is_some());
            if narrowed.is_empty() {
                break;
            }
            narrowed.sort_unstable_by(|a, b| b.cmp(a));
            narrowed.dedup();
            for at in narrowed {
                let stored = self.state.values[at];
                let holds = match self.defined[at] {
                    Some(Defined::Copy(from)) => self.narrow(from, stored),
                    Some(Defined::Operation(op, a, b)) => {
                        let operands = (self.state.values[a], self.state.values[b]);
                        super::backward::operands(op, stored, operands).is_none_or(
                            |(first, second)| self.narrow(a, first) && self.narrow(b, second),
                        )
                    }
                    None => true,
                };
                if !holds {
                    return false;
                }
            }
        }
        true
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each test a constructor makes"
    )]
    fn entered(&mut self, on: Var, arm: &Arm) -> bool {
        let stored = self.state.values[on];
        let reached = match arm.test {
            Test::Wrapper => true,
            Test::Empty => stored.low == 0,
            Test::Step(_) => stored.high != Some(0),
            Test::Tag(tag) => stored.low <= tag && stored.high.is_none_or(|high| tag <= high),
        };
        if !reached {
            return false;
        }
        let level = self.state.values.len();
        match arm.test {
            Test::Wrapper => {
                self.bind_fields(on, arm, stored, Bounds::NOTHING);
                // A wrapper is its field.
                self.between(level, on, Some(0), Some(0));
            }
            Test::Empty => {
                if !self.narrow(on, Bounds::at(0)) {
                    return false;
                }
                self.bind_fields(on, arm, Bounds::NOTHING, Bounds::NOTHING);
            }
            Test::Step(rest) => {
                if !self.narrow(on, Bounds { low: 1, high: None }) {
                    return false;
                }
                let less = self.state.values[on].down();
                self.bind_fields(on, arm, Bounds::NOTHING, less);
                // The rest is one less than what it was taken from.
                self.between(level + rest, on, Some(-1), Some(-1));
            }
            Test::Tag(tag) => {
                if !self.narrow(on, Bounds::at(tag)) {
                    return false;
                }
                self.bind_fields(on, arm, Bounds::NOTHING, Bounds::NOTHING);
            }
        }
        self.implied.resize(self.state.values.len(), None);
        self.records.resize(self.state.values.len(), None);
        self.defined.resize(self.state.values.len(), None);
        self.exact.resize(self.state.values.len(), None);
        // Only a value whose bound is its tag is told apart by one.
        match arm.test {
            Test::Tag(tag) => self.take_implied(on, tag),
            _ => true,
        }
    }

    /// Narrow the values before `on` to what held where it was built as
    /// `tag`, answering whether that arm can be reached at all.
    fn take_implied(&mut self, on: Var, tag: u64) -> bool {
        let Some(implications) = self.implied[on].clone() else {
            return true;
        };
        let mut chosen: Option<Vec<Said>> = None;
        for (tags, said) in implications.iter() {
            if tags.low <= tag && tags.high.is_none_or(|high| tag <= high) {
                chosen =
                    Some(chosen.map_or_else(|| said.clone(), |chosen| join_said(&chosen, said)));
            }
        }
        if !chosen.is_some_and(|said| self.apply(&said)) {
            return false;
        }
        // What a comparison found says of what it compared: of a value
        // some arms of a match answered, only the arms it leaves.
        if let Some(Defined::Operation(
            Operation::LessThan { .. } | Operation::Equals { .. },
            a,
            b,
        )) = self.defined[on]
        {
            return self.left_by(a) && self.left_by(b);
        }
        true
    }

    /// Hold of `value` what the arms of the match it was answered by say,
    /// of only the arms whose saying can hold with what holds now: where
    /// what one says cannot hold, it was not the arm taken. Answers whether
    /// any arm can have been.
    fn left_by(&mut self, value: Var) -> bool {
        let Some(arms) = self.implied[value].clone() else {
            return true;
        };
        // Only arms saying how their answer stands to what came before
        // tell arms apart by a comparison.
        if !arms
            .iter()
            .any(|(_, said)| said.iter().any(|said| matches!(said, Said::Holds(c) if c.variables().0 == value || c.variables().1 == value)))
        {
            return true;
        }
        let saved = self.state.clone();
        let mut chosen: Option<Vec<Said>> = None;
        for (result_shape, said) in arms.iter() {
            self.state.clone_from(&saved);
            if self.narrow(value, *result_shape) && self.apply(said) {
                chosen =
                    Some(chosen.map_or_else(|| said.clone(), |chosen| join_said(&chosen, said)));
            }
        }
        self.state = saved;
        chosen.is_some_and(|said| self.apply(&said))
    }

    /// Bind an arm's fields: a whole field is `whole`, a rest `rest`, and
    /// any other what was built into its slot, below its tag count where
    /// its type is a run of bare tags.
    fn bind_fields(&mut self, on: Var, arm: &Arm, whole: Bounds, rest: Bounds) {
        let record = self.record_of(on);
        let first = self.state.values.len();
        let built = record.as_ref().and_then(|record| record.fields(arm.ctor));
        for (at, &(site, field)) in arm.fields.iter().enumerate() {
            let stored = match field {
                Field::Slot { tags, .. }
                    if let Some(built) = built.and_then(|built| built.get(at)) =>
                {
                    tags.map_or(*built, |count| {
                        built.and(Bounds {
                            low: 0,
                            high: Some(count - 1),
                        })
                    })
                }
                Field::Whole => whole,
                Field::Rest => rest,
                Field::Slot { slot, tags, within } => {
                    let built =
                        within.unwrap_or_else(|| self.fields[slot].unwrap_or(Bounds::NOTHING));
                    tags.map_or(built, |count| {
                        built.and(Bounds {
                            low: 0,
                            high: Some(count - 1),
                        })
                    })
                }
            };
            let place = self.layout().place(site);
            self.push(stored, place);
        }
        // A record's fields, taken apart here, say what it is while the arm
        // is in scope.
        let slots = arm
            .fields
            .iter()
            .all(|(_, field)| matches!(field, Field::Slot { .. }));
        if slots && !arm.fields.is_empty() {
            let fields = (first..first + arm.fields.len()).collect();
            self.destructured.push((on, arm.ctor, fields));
        }
    }
}

/// What a comparison of two values says of them where it answers each of
/// its tags.
fn compared(operation: Operation, (yes, no): (u64, u64), atoms: &[usize]) -> Implications {
    let (a, b) = (atoms[0], atoms[1]);
    let (holds, fails) = if matches!(operation, Operation::LessThan { .. }) {
        (
            vec![Said::Holds(Constraint::difference(a, b, -1))],
            vec![Said::Holds(Constraint::difference(b, a, 0))],
        )
    } else {
        (
            vec![
                Said::Holds(Constraint::difference(a, b, 0)),
                Said::Holds(Constraint::difference(b, a, 0)),
            ],
            vec![Said::Differ(a, b)],
        )
    };
    vec![(Bounds::at(yes), holds), (Bounds::at(no), fails)]
}

/// What `constraint` says of the bounds of its two values, by those bounds
/// alone.
fn by_bounds(constraint: Constraint, first: Bounds, second: Bounds) -> (Bounds, Bounds) {
    let span = |stored: Bounds, negated: bool| -> (Option<Bound>, Option<Bound>) {
        let (low, high) = (Bound::from(stored.low), stored.high.map(Bound::from));
        if negated {
            (high.map(|high| -high), Some(-low))
        } else {
            (Some(low), high)
        }
    };
    let at_most = |most: Option<Bound>, negated: bool| -> Bounds {
        match (most, negated) {
            (None, _) => Bounds::ANY,
            (Some(most), false) => bounds_of(None, Some(most)),
            (Some(most), true) => bounds_of(Some(-most), None),
        }
    };
    let (from_negated, to_negated) = (constraint.from % 2 == 1, constraint.to % 2 == 1);
    if constraint.own() {
        let half = constraint.bound.div_euclid(2);
        return if from_negated {
            let least = bounds_of(Some(-half), None);
            (first.and(least), second.and(least))
        } else {
            let most = bounds_of(None, Some(half));
            (first.and(most), second.and(most))
        };
    }
    let (from, to) = (span(first, from_negated), span(second, to_negated));
    let u_most = to.1.map(|most| constraint.bound + most);
    let minus_v_most = from.0.map(|least| constraint.bound - least);
    (
        first.and(at_most(u_most, from_negated)),
        second.and(at_most(minus_v_most, !to_negated)),
    )
}

/// The naturals from `least` to `most`, each where said.
fn bounds_of(least: Option<Bound>, most: Option<Bound>) -> Bounds {
    let low = least.map_or(0, |least| u64::try_from(least.max(0)).unwrap_or(u64::MAX));
    let high = match most {
        None => None,
        Some(most) if most < 0 => return Bounds::NOTHING,
        Some(most) => u64::try_from(most).ok(),
    };
    Bounds { low, high }
}

/// The fewer of two counts, each anywhere in its bounds.
fn fewer(a: Bounds, b: Bounds) -> Bounds {
    if a.is_nothing() || b.is_nothing() {
        return Bounds::NOTHING;
    }
    let high = match (a.high, b.high) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (Some(high), None) | (None, Some(high)) => Some(high),
        (None, None) => None,
    };
    Bounds {
        low: a.low.min(b.low),
        high,
    }
}

/// What a recognized operation answers of operands within `a` and `b`.
fn operation(op: Operation, (yes, no): (u64, u64), a: Bounds, b: Bounds) -> Bounds {
    if a.is_nothing() || b.is_nothing() {
        return Bounds::NOTHING;
    }
    let decided = match op {
        Operation::Add => return a.plus(b),
        Operation::Monus => return a.monus(b),
        Operation::Mul => return a.times(b),
        Operation::Div => return a.quotient(b),
        Operation::Mod => return a.remainder(b),
        Operation::And => return a.masked(b),
        Operation::Or => return a.merged(b, super::BitwiseMerge::Or),
        Operation::Xor => return a.merged(b, super::BitwiseMerge::Xor),
        Operation::Pow => return a.power(b),
        Operation::Equals { .. } => {
            if a.high == Some(a.low) && b.high == Some(b.low) {
                Some(a.low == b.low)
            } else if a.high.is_some_and(|a| a < b.low) || b.high.is_some_and(|b| b < a.low) {
                Some(false)
            } else {
                None
            }
        }
        Operation::LessThan { .. } => {
            if a.high.is_some_and(|a| a < b.low) {
                Some(true)
            } else if b.high.is_some_and(|b| a.low >= b) {
                Some(false)
            } else {
                None
            }
        }
    };
    let (yes, no) = (Bounds::at(yes), Bounds::at(no));
    decided.map_or_else(|| yes.or(no), |stored| if stored { yes } else { no })
}

fn exclude(stored: Bounds, other: Bounds) -> Bounds {
    if other.high != Some(other.low) {
        return stored;
    }
    if stored.low == other.low {
        return stored.and(Bounds {
            low: stored.low.saturating_add(1),
            high: None,
        });
    }
    if stored.high == Some(other.low) {
        return stored.and(Bounds {
            low: 0,
            high: other.low.checked_sub(1),
        });
    }
    stored
}

#[cfg(test)]
pub(super) mod tests {
    use super::super::CtorId;
    use super::super::numeric::{Function, Site, Statement};
    use super::super::octagon::{Intervals, Octagon, Zone};
    use super::*;

    /// Whether `tight` proves at least what `loose` does: every bound it
    /// gives within the other's, nothing reached counting as no bound.
    pub(in super::super) fn proves_at_least(tight: &Solution, loose: &Solution) -> bool {
        let within = |tight: Bounds, loose: Bounds| {
            let known = |stored: Bounds| {
                if stored.is_nothing() {
                    Bounds::ANY
                } else {
                    stored
                }
            };
            known(tight).within(known(loose))
        };
        let each = |tight: &[Bounds], loose: &[Bounds]| {
            tight
                .iter()
                .zip(loose)
                .all(|(&tight, &loose)| within(tight, loose))
        };
        let some = |tight: &[Option<Bounds>], loose: &[Option<Bounds>]| {
            tight.iter().zip(loose).all(|(tight, loose)| {
                within(tight.unwrap_or(Bounds::ANY), loose.unwrap_or(Bounds::ANY))
            })
        };
        each(&tight.terms, &loose.terms)
            && each(&tight.matched, &loose.matched)
            && tight
                .arguments
                .iter()
                .zip(&loose.arguments)
                .all(|(tight, loose)| each(tight, loose))
            && tight
                .parameter_bounds
                .iter()
                .zip(&loose.parameter_bounds)
                .all(|pair| match pair {
                    (Some(tight), Some(loose)) => each(tight, loose),
                    (_, None) => true,
                    (None, Some(loose)) => loose.iter().all(|&stored| within(Bounds::ANY, stored)),
                })
            && some(&tight.result_bounds, &loose.result_bounds)
            && some(&tight.slots, &loose.slots)
    }

    /// Terms numbered as they are written, so each is recorded apart.
    struct Terms(usize);

    impl Terms {
        fn term(&mut self, kind: Kind) -> Term {
            self.0 += 1;
            Term {
                expr: self.0 - 1,
                kind,
            }
        }

        fn call(&mut self, callee: usize, args: Vec<Var>, operation: Option<Operation>) -> Term {
            self.term(Kind::Call {
                callee,
                args,
                operation,
                tags: (1, 0),
                sequence: None,
                float: None,
                never: false,
            })
        }

        fn constant(&mut self, value: u64) -> Term {
            self.term(Kind::Const {
                value: Bounds::at(value),
                exact: Some(u128::from(value)),
                stores: Vec::new(),
                resets: Vec::new(),
                record: None,
            })
        }
    }

    fn statements(terms: Vec<Term>, first: Site) -> Vec<Statement> {
        terms
            .into_iter()
            .enumerate()
            .map(|(at, term)| Statement {
                site: first + at,
                term,
            })
            .collect()
    }

    const ADD: usize = 1;
    const LESS: usize = 2;

    fn less() -> Operation {
        Operation::LessThan {
            yes: CtorId::at(1),
            no: CtorId::at(0),
        }
    }

    /// `walk(list, count)`: the count when the list is empty, and else the
    /// walk of the rest with one more counted, handed a list of at most
    /// `most` and a count of nought. With `ADD` and `LESS` recognized.
    #[expect(
        clippy::too_many_lines,
        reason = "a numeric program written out by hand"
    )]
    fn counting(most: u64) -> Numeric {
        let mut terms = Terms(0);
        // Values: 0 list, 1 count; the step arm binds 2 rest; then 3 one,
        // 4 count + 1.
        let one = terms.constant(1);
        let stepped = terms.call(ADD, vec![1, 3], Some(Operation::Add));
        let again = terms.call(0, vec![2, 4], None);
        let empty = terms.term(Kind::Copy(1));
        let walk = Block {
            statements: Vec::new(),
            tail: terms.term(Kind::Match {
                on: 0,
                arms: vec![
                    Arm {
                        ctor: 0,
                        test: Test::Empty,
                        fields: Vec::new(),
                        body: Block {
                            statements: Vec::new(),
                            tail: empty,
                        },
                    },
                    Arm {
                        ctor: 1,
                        test: Test::Step(0),
                        fields: vec![(2, Field::Rest)],
                        body: Block {
                            statements: statements(vec![one, stepped], 3),
                            tail: again,
                        },
                    },
                ],
                tracks_implications: false,
            }),
        };
        let operation = |operation| Function {
            counts: vec![true, true],
            entry_inputs: None,
            evaluation: Evaluation::Operation(operation, (1, 0)),
        };
        Numeric {
            functions: vec![
                Function {
                    counts: vec![true, true],
                    entry_inputs: Some(vec![
                        Bounds {
                            low: 0,
                            high: Some(most),
                        },
                        Bounds::at(0),
                    ]),
                    evaluation: Evaluation::Body(walk),
                },
                operation(Operation::Add),
                operation(less()),
            ],
            terms: terms.0,
            ..Numeric::default()
        }
    }

    /// A count beside the list it walks is never more than the list was
    /// long: `count + rest` holds round the recursion, an octagon's sum.
    /// Neither intervals nor differences alone keep it.
    #[test]
    fn a_count_beside_a_walk_is_bounded_by_its_length() {
        let program = counting(1000);
        let (octagons, zones, intervals) = (
            solve::<Octagon>(&program),
            solve::<Zone>(&program),
            solve::<Intervals>(&program),
        );
        assert!(proves_at_least(&octagons, &zones) && proves_at_least(&octagons, &intervals));
        let parameter_bounds =
            |solution: Solution| solution.parameter_bounds[0].clone().expect("handed")[1];
        assert_eq!(
            parameter_bounds(solve::<Octagon>(&program)).high,
            Some(1000)
        );
        assert_ne!(
            parameter_bounds(solve::<Intervals>(&program)).high,
            Some(1000)
        );
        assert_ne!(parameter_bounds(solve::<Zone>(&program)).high, Some(1000));
    }

    /// `walk(bit, total)`: while `bit + 9 < total`, the walk of `bit + 9`;
    /// handed a total of at most `most`. The guard on the sum bounds `bit`
    /// itself, with no walk back through the sum.
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "a numeric program written out by hand"
    )]
    fn a_guard_on_a_sum_bounds_its_operand() {
        let mut terms = Terms(0);
        // Values: 0 bit, 1 total, 2 nine, 3 bit + 9, 4 sum < total.
        let nine = terms.constant(9);
        let sum = terms.call(ADD, vec![0, 2], Some(Operation::Add));
        let below = terms.call(LESS, vec![3, 1], Some(less()));
        let again = terms.call(0, vec![3, 1], None);
        let stop = terms.term(Kind::Copy(0));
        let body = Block {
            statements: statements(vec![nine, sum, below], 2),
            tail: terms.term(Kind::Match {
                on: 4,
                arms: vec![
                    Arm {
                        ctor: 10,
                        test: Test::Tag(0),
                        fields: Vec::new(),
                        body: Block {
                            statements: Vec::new(),
                            tail: stop,
                        },
                    },
                    Arm {
                        ctor: 11,
                        test: Test::Tag(1),
                        fields: Vec::new(),
                        body: Block {
                            statements: Vec::new(),
                            tail: again,
                        },
                    },
                ],
                tracks_implications: false,
            }),
        };
        let operation = |operation| Function {
            counts: vec![true, true],
            entry_inputs: None,
            evaluation: Evaluation::Operation(operation, (1, 0)),
        };
        let program = Numeric {
            functions: vec![
                Function {
                    counts: vec![true, true],
                    entry_inputs: Some(vec![
                        Bounds::at(0),
                        Bounds {
                            low: 0,
                            high: Some(4096),
                        },
                    ]),
                    evaluation: Evaluation::Body(body),
                },
                operation(Operation::Add),
                operation(less()),
            ],
            terms: terms.0,
            ..Numeric::default()
        };
        let solution = solve::<Octagon>(&program);
        let bit = solution.parameter_bounds[0].clone().expect("handed")[0];
        assert!(bit.high.is_some_and(|high| high <= 4096), "{bit:?}");
        // What the call going round is handed is below the total.
        assert!(
            solution.arguments[again_expr(&program)][0]
                .high
                .is_some_and(|high| high < 4096)
        );
    }

    /// A count beside a walk handed a list of at most ten, whose empty end
    /// is reached from the first time round: what it answers grows with
    /// the count it is handed, and the count is widened first, bounded by
    /// the list through their sum, so the answer is never widened past it.
    #[test]
    fn an_answer_growing_with_what_is_handed_waits_for_it_to_be_widened() {
        let solution = solve::<Octagon>(&counting(10));
        assert_eq!(
            solution.result_bounds[0].and_then(|computed| computed.high),
            Some(10)
        );
    }

    /// `main(n)`: `other(5)` and `count(n, 0)`, handed `n` of at most a
    /// thousand; `count(n, i)`: while `i < n`, `count(n, i + 1)`, and else
    /// `i`; `other(x)`: `x + 1`.
    #[expect(
        clippy::too_many_lines,
        reason = "a numeric program written out by hand"
    )]
    fn climbing() -> Numeric {
        const COUNT: usize = 1;
        const ADD: usize = 2;
        const LESS: usize = 3;
        const OTHER: usize = 4;
        let mut terms = Terms(0);
        // main: 0 n, 1 nought, 2 five, 3 other(five).
        let main = {
            let zero = terms.constant(0);
            let five = terms.constant(5);
            let other = terms.call(OTHER, vec![2], None);
            Block {
                statements: statements(vec![zero, five, other], 1),
                tail: terms.call(COUNT, vec![0, 1], None),
            }
        };
        // count: 0 n, 1 i, 2 i < n; going on, 3 one, 4 i + 1.
        let count = {
            let below = terms.call(LESS, vec![1, 0], Some(less()));
            let stop = terms.term(Kind::Copy(1));
            let one = terms.constant(1);
            let next = terms.call(ADD, vec![1, 3], Some(Operation::Add));
            let again = terms.call(COUNT, vec![0, 4], None);
            Block {
                statements: statements(vec![below], 2),
                tail: terms.term(Kind::Match {
                    on: 2,
                    arms: vec![
                        Arm {
                            ctor: 10,
                            test: Test::Tag(0),
                            fields: Vec::new(),
                            body: Block {
                                statements: Vec::new(),
                                tail: stop,
                            },
                        },
                        Arm {
                            ctor: 11,
                            test: Test::Tag(1),
                            fields: Vec::new(),
                            body: Block {
                                statements: statements(vec![one, next], 3),
                                tail: again,
                            },
                        },
                    ],
                    tracks_implications: false,
                }),
            }
        };
        // other: 0 x, 1 one, 2 x + 1.
        let other = {
            let one = terms.constant(1);
            let sum = terms.call(ADD, vec![0, 1], Some(Operation::Add));
            Block {
                statements: statements(vec![one, sum], 1),
                tail: terms.term(Kind::Copy(2)),
            }
        };
        let body = |counts: usize, entry_inputs, block| Function {
            counts: vec![true; counts],
            entry_inputs,
            evaluation: Evaluation::Body(block),
        };
        let operation = |operation| Function {
            counts: vec![true, true],
            entry_inputs: None,
            evaluation: Evaluation::Operation(operation, (1, 0)),
        };
        let functions = vec![
            body(
                1,
                Some(vec![Bounds {
                    low: 0,
                    high: Some(1000),
                }]),
                main,
            ),
            body(2, None, count),
            operation(Operation::Add),
            operation(less()),
            body(1, None, other),
        ];
        assert_eq!(functions.len(), OTHER + 1);
        Numeric {
            functions,
            terms: terms.0,
            ..Numeric::default()
        }
    }

    /// A recursion climbing a thousand settles, widened and all, before
    /// what calls it is walked again, so its caller is walked a few times
    /// rather than once for each step of the climb; and a definition that
    /// only adds, as the climb does, is not walked again each time the sums
    /// the climb works out grow, since nothing reads what an operation's
    /// definition answers.
    #[test]
    fn a_recursion_settles_before_what_reads_it_is_walked_again() {
        for solution in [
            solve::<Octagon>(&climbing()),
            solve::<Intervals>(&climbing()),
        ] {
            assert!(solution.walks[0] <= 3, "{:?}", solution.walks);
            assert!(solution.walks[4] <= 2, "{:?}", solution.walks);
            assert!(solution.walks[1] >= WIDEN, "{:?}", solution.walks);
            let i = solution.parameter_bounds[1].clone().expect("handed")[1];
            assert_eq!((i.low, i.high), (0, Some(1000)));
            assert_eq!(solution.result_bounds[4], Some(Bounds::at(6)));
        }
    }

    /// `main()`: `walk_k(0)` for each `k` from one to `loops`; `walk_k(i)`:
    /// while `i < 3`, `walk_k(i + 1)`, and else `last(k)`; `last(x)`: `x`.
    #[expect(
        clippy::too_many_lines,
        reason = "a numeric program written out by hand"
    )]
    fn many_walks(loops: u64) -> Numeric {
        let first = 4;
        let mut terms = Terms(0);
        let mut main = Vec::new();
        main.push(terms.constant(0));
        let walks: Vec<Block> = (1..=loops)
            .map(|k| {
                let at = first + usize::try_from(k).expect("small") - 1;
                main.push(terms.call(at, vec![0], None));
                // walk_k: 0 i, 1 three, 2 one, 3 i + 1, 4 i < 3, 5 k.
                let three = terms.constant(3);
                let one = terms.constant(1);
                let next = terms.call(1, vec![0, 2], Some(Operation::Add));
                let below = terms.call(2, vec![0, 1], Some(less()));
                let mine = terms.constant(k);
                let last = terms.call(3, vec![5], None);
                let again = terms.call(at, vec![3], None);
                Block {
                    statements: statements(vec![three, one, next, below, mine], 1),
                    tail: terms.term(Kind::Match {
                        on: 4,
                        arms: vec![
                            Arm {
                                ctor: 10,
                                test: Test::Tag(0),
                                fields: Vec::new(),
                                body: Block {
                                    statements: Vec::new(),
                                    tail: last,
                                },
                            },
                            Arm {
                                ctor: 11,
                                test: Test::Tag(1),
                                fields: Vec::new(),
                                body: Block {
                                    statements: Vec::new(),
                                    tail: again,
                                },
                            },
                        ],
                        tracks_implications: false,
                    }),
                }
            })
            .collect();
        let tail = terms.term(Kind::Copy(0));
        let operation = |operation| Function {
            counts: vec![true, true],
            entry_inputs: None,
            evaluation: Evaluation::Operation(operation, (1, 0)),
        };
        let mut functions = vec![
            Function {
                counts: Vec::new(),
                entry_inputs: Some(Vec::new()),
                evaluation: Evaluation::Body(Block {
                    statements: statements(main, 0),
                    tail,
                }),
            },
            operation(Operation::Add),
            operation(less()),
            Function {
                counts: vec![true],
                entry_inputs: None,
                evaluation: Evaluation::Body(Block {
                    statements: Vec::new(),
                    tail: terms.term(Kind::Copy(0)),
                }),
            },
        ];
        functions.extend(walks.into_iter().map(|walk| Function {
            counts: vec![true],
            entry_inputs: None,
            evaluation: Evaluation::Body(walk),
        }));
        Numeric {
            functions,
            terms: terms.0,
            ..Numeric::default()
        }
    }

    /// Each of a dozen recursions hands one definition a number of its
    /// own once it has gone round: what that definition is handed grows a
    /// dozen times, but in one sweep, and each recursion going round hands
    /// it its number from outside, so it is not taken for a climb and
    /// widened.
    #[test]
    fn many_recursions_handing_one_definition_more_are_no_climb() {
        let solution = solve::<Octagon>(&many_walks(12));
        let inputs = solution.parameter_bounds[3].clone().expect("handed")[0];
        assert_eq!((inputs.low, inputs.high), (1, Some(12)));
        assert_eq!(
            solution.result_bounds[3].and_then(|computed| computed.high),
            Some(12)
        );
    }

    /// The term the self-call of the guarded walk was recorded against.
    fn again_expr(program: &Numeric) -> usize {
        let Evaluation::Body(body) = &program.functions[0].evaluation else {
            unreachable!("a body")
        };
        let Kind::Match { arms, .. } = &body.tail.kind else {
            unreachable!("a match")
        };
        arms[1].body.tail.expr
    }

    /// `main` calls a definition counting `count` down with `count` and
    /// `code`; its step arm works out `step` of the code and itself from
    /// values 3 on and calls itself as `step` says, the rest value 2, and
    /// its empty arm answers the code.
    /// The sum is definition 2.
    #[expect(
        clippy::too_many_lines,
        reason = "two definitions and the sum, written out"
    )]
    fn counted_down(
        (count, code): (u64, u64),
        step: impl Fn(&mut Terms) -> (Vec<Term>, Term),
    ) -> Numeric {
        let mut terms = Terms(0);
        let main = Block {
            statements: statements(vec![terms.constant(count), terms.constant(code)], 1),
            tail: terms.call(1, vec![1, 2], None),
        };
        let empty = terms.term(Kind::Copy(1));
        let (worked, tail) = step(&mut terms);
        let body = Block {
            statements: Vec::new(),
            tail: terms.term(Kind::Match {
                on: 0,
                arms: vec![
                    Arm {
                        ctor: 0,
                        test: Test::Empty,
                        fields: Vec::new(),
                        body: Block {
                            statements: Vec::new(),
                            tail: empty,
                        },
                    },
                    Arm {
                        ctor: 1,
                        test: Test::Step(0),
                        fields: vec![(2, Field::Rest)],
                        body: Block {
                            statements: statements(worked, 3),
                            tail,
                        },
                    },
                ],
                tracks_implications: false,
            }),
        };
        Numeric {
            functions: vec![
                Function {
                    counts: vec![true],
                    entry_inputs: Some(vec![Bounds::at(0)]),
                    evaluation: Evaluation::Body(main),
                },
                Function {
                    counts: vec![true, true],
                    entry_inputs: None,
                    evaluation: Evaluation::Body(body),
                },
                Function {
                    counts: vec![true, true],
                    entry_inputs: None,
                    evaluation: Evaluation::Operation(Operation::Add, (1, 0)),
                },
            ],
            terms: terms.0,
            ..Numeric::default()
        }
    }

    /// Doubling a code and adding one, a count's worth of times from
    /// nought, answers one less than two to the count: each call handing a
    /// small count is walked apart, as deep as the count goes, where every
    /// call joined would widen the code without end.
    #[test]
    fn a_small_count_down_is_walked_apart_as_deep_as_it_goes() {
        let program = counted_down((3, 0), |terms| {
            // 3 the code doubled, 4 one, 5 that and one.
            let doubled = terms.call(2, vec![1, 1], Some(Operation::Add));
            let one = terms.constant(1);
            let more = terms.call(2, vec![3, 4], Some(Operation::Add));
            let again = terms.call(1, vec![2, 5], None);
            (vec![doubled, one, more], again)
        });
        let solution = solve::<Octagon>(&program);
        // Each walk apart is handed one count, so knows the code outright.
        assert_eq!(solution.result_bounds[0], Some(Bounds::at(7)));
        // What the definition is handed is what each walk apart was.
        let parameter_bounds = solution.parameter_bounds[1].clone().expect("handed");
        assert_eq!(parameter_bounds[0].high, Some(3));
        assert_eq!(parameter_bounds[1].high, Some(7));
    }

    /// A definition calling itself twice on the rest of a count is walked
    /// apart once for each step of the count, not once for each way down:
    /// what each walk apart found is shared, not copied into every walk
    /// that reaches it.
    #[test]
    fn a_count_down_calling_itself_twice_is_walked_once_a_step() {
        let program = counted_down((40, 1), |terms| {
            // 3 and 4 the rest's answer twice, 5 their sum.
            let first = terms.call(1, vec![2, 1], None);
            let second = terms.call(1, vec![2, 1], None);
            let sum = terms.call(2, vec![3, 4], Some(Operation::Add));
            let tail = terms.term(Kind::Copy(5));
            (vec![first, second, sum], tail)
        });
        // Forty is more than is walked apart: the joined walk answers.
        let solution = solve::<Octagon>(&program);
        assert!(solution.result_bounds[0].is_some());
        let program = counted_down((16, 1), |terms| {
            let first = terms.call(1, vec![2, 1], None);
            let second = terms.call(1, vec![2, 1], None);
            let sum = terms.call(2, vec![3, 4], Some(Operation::Add));
            let tail = terms.term(Kind::Copy(5));
            (vec![first, second, sum], tail)
        });
        let solution = solve::<Octagon>(&program);
        // One doubled sixteen times.
        assert_eq!(solution.result_bounds[0], Some(Bounds::at(1 << 16)));
    }
}
