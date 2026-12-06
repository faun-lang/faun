//! Evaluate one numeric definition over its abstract inputs.

use std::cell::Cell;
use std::rc::Rc;

use crate::Bounds;
use crate::facts::{Operation, SequenceOperation};
use crate::numeric::{
    ArithmeticRecognition, Arm, Block, Built, Call, CallExit, CallRecognition, ComparisonTags,
    Evaluation, Field, FieldBinding, FloatBounds, Kind, MatchImplications, Numeric, SlotBounds,
    Term, Test, Var,
};
use crate::octagon::{Bound, Constraint, Domain, INFINITE, node};
use crate::packs::{Layout, Place};

use super::state::{Joined, Record, Shape, State};
use super::{
    COUNTED, CachedStart, CallInputs, Entry, Found, InitialState, Kept, Known, Phase, Plan,
    Propagation, SIGNS, SPECIALIZATION_BUDGET, TermBounds, WalkResult, started,
};
use super::{PendingCall, RecordedBounds};

/// What one definition answers and hands on, given what `stored` knows.
/// Nothing, while nothing has handed it anything.
#[expect(
    clippy::too_many_lines,
    reason = "the cached start and the answers a definition gives without its body, each short"
)]
pub(super) fn walk<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    stored: &Propagation<D>,
    at: usize,
    TermBounds { terms, matched }: TermBounds<'_>,
    arguments: Option<&mut [Vec<Bounds>]>,
) -> Option<WalkResult<D>> {
    let layout = &plan.layouts[at];
    let entry = &stored.entries[at];
    let cached = plan.started.borrow()[at]
        .as_ref()
        .filter(|cached| cached.entry == *entry)
        .map(|cached| cached.state.clone());
    let initial = if let Some(cached) = cached {
        cached
    } else {
        let initial = started::<D>(layout, entry)?;
        plan.started.borrow_mut()[at] = Some(CachedStart {
            entry: entry.clone(),
            state: initial.clone(),
        });
        initial
    };
    let InitialState::Reachable(state) = initial else {
        return Some(WalkResult::bounds(Bounds::NOTHING));
    };
    let body = match &numeric.functions[at].evaluation {
        Evaluation::Known(bounds) => return Some(WalkResult::bounds(*bounds)),
        Evaluation::Capped(cap) => return Some(WalkResult::bounds(state.values[0].and(*cap))),
        Evaluation::Operation(op, tags) => {
            let computed = operation(*op, *tags, state.values[0], state.values[1]);
            return Some(WalkResult::bounds(computed));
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
        phase: stored.phase,
        terms,
        matched,
        arguments,
    };
    Some(walk.finish(body))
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

/// See [`FunctionWalk::backward`] for operand constraints.
fn defined_by(term: &Term) -> Option<Defined> {
    match &term.kind {
        Kind::Call(Call {
            recognition:
                CallRecognition {
                    arithmetic: Some(arithmetic),
                    ..
                },
            args,
            ..
        }) if args.len() == 2 => Some(Defined::Operation(arithmetic.operation, args[0], args[1])),
        // A nonempty suffix proves the drop count was below the length.
        Kind::Call(Call {
            recognition:
                CallRecognition {
                    sequence: Some(SequenceOperation::Drop),
                    ..
                },
            args,
            ..
        }) if args.len() == 2 => Some(Defined::Operation(Operation::Monus, args[0], args[1])),
        Kind::Copy(from) => Some(Defined::Copy(*from)),
        _ => None,
    }
}

/// One walk over one definition.
struct Destructured {
    scrutinee: Var,
    ctor: usize,
    fields: Vec<Var>,
}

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
    phase: Phase,
    /// What each value being one tag says of the values before it.
    implied: Vec<Option<Rc<Implications>>>,
    /// What each value in scope was built as, where every way it was made
    /// is seen: see [`Record`].
    records: Vec<Option<Rc<Record>>>,
    /// The record of what the term last worked out, where it has one.
    result_record: Option<Rc<Record>>,
    /// Each value an arm in scope took apart: its constructor and the
    /// values its fields were bound to.
    destructured: Vec<Destructured>,
    /// What each definition's answer was built as.
    result_bounds: &'a [Shape],
    /// How each value was worked out, where from operands a narrowed
    /// answer says something of: see [`crate::backward`].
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
    fn finish(mut self, body: &Block) -> WalkResult<D> {
        let computed = self.block(body);
        self.found.result_shape = self.result_record.take();
        WalkResult {
            computed,
            found: self.found,
        }
    }

    fn layout(&self) -> &Layout {
        &self.layouts[self.id]
    }

    fn block(&mut self, block: &Block) -> Bounds {
        for statement in &block.statements {
            let term = &statement.term;
            let stored = self.term(term);
            if matches!(
                term.kind,
                Kind::Call(Call {
                    exit: CallExit::Diverges,
                    ..
                })
            ) {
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
            Kind::Call(Call {
                args, recognition, ..
            }) => {
                let stored = |at: usize| self.state.values[args[at]];
                let operation = recognition
                    .arithmetic
                    .map(|arithmetic| arithmetic.operation);
                match (operation, recognition.sequence) {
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
        self.found.written.push(RecordedBounds::Term {
            expr,
            bounds: stored,
        });
        self.terms[expr] = self.terms[expr].or(stored);
    }

    /// What a term answers, with what each argument it hands holds where it
    /// is handed.
    #[expect(clippy::too_many_lines, reason = "one arm for each kind of term")]
    fn term(&mut self, term: &Term) -> Bounds {
        if let Some(arguments) = &mut self.arguments
            && let Kind::Call(Call { args, .. }) | Kind::Build { args, .. } = &term.kind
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
                    .map(|record| Rc::new(Record::of(record.ctor, record.fields.clone())));
                *value
            }
            Kind::Build {
                ctor,
                args,
                slots,
                built,
            } => {
                for (at, &arg) in args.iter().enumerate() {
                    self.found.built.push(SlotBounds {
                        slot: slots + at,
                        bounds: self.state.values[arg],
                    });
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
            Kind::Call(call) => {
                self.site = term.expr;
                self.call(call)
            }
            Kind::Match {
                on,
                arms,
                implications,
            } => {
                self.found.written.push(RecordedBounds::Scrutinee {
                    expr: term.expr,
                    bounds: self.state.values[*on],
                });
                self.matched[term.expr] = self.matched[term.expr].or(self.state.values[*on]);
                self.branch(*on, arms, *implications)
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "an operation, a sequence operation, a call walked apart and one that is not, each short"
    )]
    fn call(&mut self, call: &Call) -> Bounds {
        let callee = call.callee;
        let args = &call.args;
        let float = call.float.as_ref();
        let arithmetic = call.recognition.arithmetic;
        let stored: Vec<Bounds> = args.iter().map(|&at| self.state.values[at]).collect();
        let mut computed = match (arithmetic, call.recognition.sequence) {
            (
                Some(ArithmeticRecognition {
                    operation: op,
                    tags,
                }),
                _,
            ) => operation(op, tags, stored[0], stored[1]),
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
                return if call.exit == CallExit::Diverges {
                    Bounds::NOTHING
                } else {
                    computed
                };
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
                    Shape::Unseen => Some(Rc::new(Record::empty())),
                    shape => shape.record(),
                };
                self.results[callee].unwrap_or(Bounds::NOTHING)
            }
        };
        // A remainder is below its divisor, even one past what a bound can
        // say exactly, so `n % 2^64` is a number a word holds.
        if matches!(
            arithmetic,
            Some(ArithmeticRecognition {
                operation: Operation::Mod,
                ..
            })
        ) && let Some(divisor) = self.exact[args[1]]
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
        if let Some(FloatBounds { pattern, slots }) = float {
            for &slot in slots {
                self.found.built.push(SlotBounds {
                    slot,
                    bounds: *pattern,
                });
            }
            computed = computed.or(*pattern);
        }
        if let Some(ArithmeticRecognition {
            operation: compare @ (Operation::Equals { .. } | Operation::LessThan { .. }),
            tags,
        }) = arithmetic
        {
            self.result_implications = Some(Rc::new(compared(compare, tags, args)));
        }
        let inputs = self.build_call_inputs(callee, args, stored);
        self.found.calls.push(PendingCall { callee, inputs });
        if call.exit == CallExit::Diverges {
            Bounds::NOTHING
        } else {
            computed
        }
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
        if self.phase != Phase::Specializing {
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
            return Some((Bounds::NOTHING, Some(Rc::new(Record::empty()))));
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
            Known {
                results: self.results,
                result_shape: self.result_bounds,
                fields: self.fields,
                entries: self.entries,
            },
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
        let initial = started::<D>(layout, &entry)?;
        let Evaluation::Body(body) = &self.numeric.functions[callee].evaluation else {
            return None;
        };
        let InitialState::Reachable(state) = initial else {
            return Some((Bounds::NOTHING, Some(Rc::new(Record::empty()))));
        };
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
            phase: self.phase,
            terms: &mut *self.terms,
            matched: &mut *self.matched,
            arguments: self.arguments.as_deref_mut(),
            state,
        };
        let taken = walk.state.values.clone();
        let WalkResult { computed, found } = walk.finish(body);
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
        if self.phase != Phase::Specializing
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
            return if self.phase == Phase::Widening {
                counted
            } else {
                length
            };
        }
        counted.and(length)
    }

    /// Each arm in turn, with what the constructor it matched says of the
    /// value it took apart. What the match holds is what any arm holds, and
    /// what holds after it is what held at the end of any arm that answers.
    fn branch(&mut self, on: Var, arms: &[Arm], mode: MatchImplications) -> Bounds {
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
            if matches!(mode, MatchImplications::Track) {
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
            .retain(|arm| arm.fields.iter().all(|&field| field < level));
    }

    /// What `value` was built as: where an arm in scope took it apart, its
    /// constructor with what each field holds now, which narrowing since
    /// may have learned more of than the record it came with says.
    fn record_of(&self, value: Var) -> Option<Rc<Record>> {
        let Some(Destructured { ctor, fields, .. }) = self
            .destructured
            .iter()
            .rev()
            .find(|arm| arm.scrutinee == value)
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
            Kind::Call(Call {
                recognition:
                    CallRecognition {
                        arithmetic:
                            Some(ArithmeticRecognition {
                                operation: Operation::Add,
                                ..
                            }),
                        ..
                    },
                args,
                ..
            }) if args.len() == 2 => {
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
                        crate::backward::operands(op, stored, operands).is_none_or(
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
        for (at, &FieldBinding { site, field }) in arm.fields.iter().enumerate() {
            let stored = match field {
                Field::Whole => whole,
                Field::Rest => rest,
                Field::Slot { slot, tags, within } => {
                    let built = built
                        .and_then(|fields| fields.get(at))
                        .copied()
                        .or(within)
                        .unwrap_or_else(|| self.fields[slot].unwrap_or(Bounds::NOTHING));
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
            .all(|binding| matches!(binding.field, Field::Slot { .. }));
        if slots && !arm.fields.is_empty() {
            let fields = (first..first + arm.fields.len()).collect();
            self.destructured.push(Destructured {
                scrutinee: on,
                ctor: arm.ctor,
                fields,
            });
        }
    }
}

/// What a comparison of two values says of them where it answers each of
/// its tags.
fn compared(
    operation: Operation,
    ComparisonTags { yes, no }: ComparisonTags,
    atoms: &[usize],
) -> Implications {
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
fn operation(
    op: Operation,
    ComparisonTags { yes, no }: ComparisonTags,
    a: Bounds,
    b: Bounds,
) -> Bounds {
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
        Operation::Or => return a.merged(b, crate::BitwiseMerge::Or),
        Operation::Xor => return a.merged(b, crate::BitwiseMerge::Xor),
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
