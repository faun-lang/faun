//! Evaluate one numeric definition over its abstract inputs.

use std::cell::Cell;
use std::rc::Rc;

use crate::Bounds;
use crate::facts::{Operation, SequenceOperation};
use crate::numeric::{
    ArithmeticRecognition, Arm, Block, Built, Call, CallExit, CallRecognition, ComparisonTags,
    Evaluation, Field, FieldBinding, FloatBounds, Kind, MatchImplications, Numeric, SlotBounds,
    Statement, Term, Test, Var,
};
use crate::octagon::{Bound, Constraint, Domain, INFINITE, SIGNS, Sign, node};
use crate::packs::{Layout, PackPosition};

use super::state::{Joined, Record, Scope, Shape, State};
use super::{Argument, PendingCall, RecordedBounds};
use super::{
    COUNTED, CachedStart, CallInputs, Entry, Found, InitialState, Kept, Known, Phase, Plan,
    Propagation, SPECIALIZATION_BUDGET, WalkResult, started,
};

mod forwarded;
mod grid;
mod list_elements;
pub(super) use grid::{has_coordinates, reads_coordinates};

#[expect(
    clippy::too_many_lines,
    reason = "the cached start and the answers a definition gives without its body, each short"
)]
pub(super) fn walk<D: Domain>(
    numeric: &Numeric,
    plan: &Plan<D>,
    stored: &Propagation<D>,
    at: usize,
    arguments: Option<&mut Vec<Argument>>,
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
    let InitialState::Reachable { state, scope } = initial else {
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
        induction: &entry.induction,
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
        forwarded: None,
        destructured: Vec::new(),
        result_bounds: &stored.result_shape,
        defined: vec![None; count],
        coordinates: grid::Coordinates::default(),
        result_implications: None,
        exact: vec![None; count],
        scope,
        state,
        phase: stored.phase,
        record_terms: !stored.terms.is_empty(),
        arguments,
    };
    Some(walk.finish(body))
}

#[derive(Clone, Copy, Debug)]
enum Defined {
    Rest(Var),
    Element(usize),
    Copy(Var),
    Operation(Operation, Var, Var),
}

/// Cap backward propagation at four passes.
const BACKWARD: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Said {
    Holds(Constraint),
    Shift(Constraint),
    Within(usize, Bounds),
    Differ(usize, usize),
}

type Implications = Vec<(Bounds, Vec<Said>)>;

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
            Said::Shift(_) | Said::Differ(..) => second.contains(&said).then_some(said),
        })
        .collect()
}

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

fn reaches(stored: Bounds, test: Test) -> bool {
    match test {
        Test::Wrapper => true,
        Test::Empty => stored.low == 0,
        Test::Step(_) => stored.high != Some(0),
        Test::Tag(tag) => stored.low <= tag && stored.high.is_none_or(|high| tag <= high),
    }
}

struct PackPair {
    pack: usize,
    first: usize,
    second: usize,
}

struct Destructured {
    scrutinee: Var,
    ctor: usize,
    fields: Vec<Var>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Continuation {
    Return,
    Resume,
}

struct FunctionWalk<'a, D> {
    id: usize,
    induction: &'a [Option<super::steps::PairBounds>],
    length: Option<Bounds>,
    numeric: &'a Numeric,
    plan: &'a Plan<D>,
    layouts: &'a [Layout],
    counts_down: &'a [Vec<usize>],
    entries: &'a [Entry],
    site: usize,
    context: Option<Vec<Bounds>>,
    /// Nested specializations share the same budget.
    budget: &'a Cell<usize>,
    results: &'a [Option<Bounds>],
    fields: &'a [Option<Bounds>],
    found: Found<D>,
    scope: Scope,
    state: State<D>,
    phase: Phase,
    implied: Vec<Option<Rc<Implications>>>,
    /// A record is available only when all paths construct it alike.
    records: Vec<Option<Rc<Record>>>,
    result_record: Option<Rc<Record>>,
    // The identity observed by the current term, consumed by record.
    forwarded: Option<u16>,
    destructured: Vec<Destructured>,
    result_bounds: &'a [Shape],
    defined: Vec<Option<Defined>>,
    coordinates: grid::Coordinates,
    result_implications: Option<Rc<Implications>>,
    exact: Vec<Option<u128>>,
    record_terms: bool,
    arguments: Option<&'a mut Vec<Argument>>,
}

impl<D: Domain> FunctionWalk<'_, D> {
    fn finish(mut self, body: &Block) -> WalkResult<D> {
        let computed = if !D::DIRECT_FACTS || self.induction(true) {
            self.block(body, Continuation::Return)
        } else {
            Bounds::NOTHING
        };
        self.found.result_shape = self.result_record.take();
        WalkResult {
            computed,
            found: self.found,
        }
    }

    fn induction(&mut self, entry: bool) -> bool {
        let Some(stepping) = &self.plan.loops[self.id] else {
            return true;
        };
        for (pair, starting) in stepping.pairs.iter().zip(self.induction) {
            let Some(starting) = starting else {
                continue;
            };
            let (a, b) = (pair.first, pair.second);
            if entry && let Some((least, most)) = pair.difference(starting) {
                self.between(a, b, least, most);
            }
            if self.state.values[a].is_nothing() || self.state.values[b].is_nothing() {
                continue;
            }
            let (first, second) = pair.bounds(starting, self.state.values[a], self.state.values[b]);
            if !self.narrow(a, first) || !self.narrow(b, second) {
                return false;
            }
            for (anchor, ceiling) in pair.ceilings(starting) {
                let left = ceiling - Bound::from(self.state.values[b].low);
                let right = ceiling - Bound::from(self.state.values[a].low);
                if !self.constrain(Constraint::difference(a, anchor, left))
                    || !self.constrain(Constraint::difference(b, anchor, right))
                {
                    return false;
                }
            }
            let least =
                Bound::from(self.state.values[a].low) + Bound::from(self.state.values[b].low);
            for (anchor, most) in pair.sums_at_zero(starting) {
                if least > most && !self.narrow(anchor, Bounds { low: 1, high: None }) {
                    return false;
                }
            }
        }
        true
    }

    const fn layout(&self) -> &Layout {
        &self.layouts[self.id]
    }

    fn block(&mut self, block: &Block, after: Continuation) -> Bounds {
        for statement in &block.statements {
            if !self.statement(statement) {
                return Bounds::NOTHING;
            }
        }
        let stored = self.term(&block.tail, after);
        self.record(block.tail.expr, stored);
        stored
    }

    fn statement(&mut self, statement: &Statement) -> bool {
        let term = &statement.term;
        let sum = self.sum_step(statement);
        let stored = sum.unwrap_or_else(|| self.term(term, Continuation::Resume));
        if matches!(
            term.kind,
            Kind::Call(Call {
                exit: CallExit::Diverges,
                ..
            })
        ) {
            self.record(term.expr, stored);
            return false;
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
        self.exact.push(exact);
        if sum.is_some() {
            self.defined.push(None);
        } else {
            self.define(level, term);
            self.relate(level, term);
        }
        self.record(term.expr, self.state.values[level]);
        self.checked_length(term, level)
    }

    /// A length checked goes no further, so what it checked is within
    /// the check, as is each number it was worked out from.
    fn checked_length(&mut self, term: &Term, level: Var) -> bool {
        let Kind::Call(call) = &term.kind else {
            return true;
        };
        if D::DIRECT_FACTS
            && let Some([a, b, _]) = self.plan.extents.rectangle(call)
            && let Some(&Some(limit)) = self.numeric.result_length_limits.get(call.callee)
        {
            // Even a nonempty seed only reduces space for the product.
            let product = Bounds {
                low: 0,
                high: Some(limit),
            };
            let holds = if a == b {
                self.narrow(a, crate::backward::square_root(product))
            } else {
                self.ordered_product(a, b, product)
            };
            return holds && self.backward();
        }
        let &[checked] = &call.args[..] else {
            return true;
        };
        if !matches!(
            self.numeric.functions[call.callee].evaluation,
            Evaluation::Capped(_)
        ) || call.recognition.arithmetic.is_some()
        {
            return true;
        }
        self.narrow(checked, self.state.values[level]) && self.backward()
    }

    fn sum_step(&mut self, statement: &Statement) -> Option<Bounds> {
        // A walk for a separate call can start outside the joined entry.
        if self.context.is_some() {
            return None;
        }
        let sums = &self.entries[self.id].sums;
        if sums.is_empty() {
            return None;
        }
        let (at, increment) = self.numeric.reductions[self.id]
            .iter()
            .enumerate()
            .find_map(|(at, reduction)| Some((at, reduction.increment(statement)?)))?;
        let increment = self.state.values[increment];
        if increment.is_nothing() {
            return None;
        }
        // The starting total plus one increment per removed element bounds
        // both the accumulator and this step, which runs on a nonempty arm.
        self.found.increments.resize(sums.len(), Bounds::NOTHING);
        let found = &mut self.found.increments[at];
        *found = found.or(increment);
        sums[at].limit(*found)
    }

    fn define(&mut self, level: Var, term: &Term) {
        let definition = defined_by(term);
        if D::DIRECT_FACTS {
            self.record_index(level, definition);
            if let Some(source) = self.forwarded(term) {
                self.coordinates.forward(level, source);
            }
        }
        self.defined.push(definition);
    }

    fn forwarded(&self, term: &Term) -> Option<Var> {
        let Kind::Call(call) = &term.kind else {
            return None;
        };
        match call.recognition.sequence {
            Some(SequenceOperation::Length | SequenceOperation::Replace) => {
                return call.args.first().copied();
            }
            Some(_) => return None,
            None => {}
        }
        if matches!(
            self.numeric.functions[call.callee].evaluation,
            Evaluation::Capped(_)
        ) {
            return call.args.first().copied();
        }
        let summary = self.plan.extent_lengths.get(call.callee)?.as_ref()?;
        let same = summary.equal_argument(|param| {
            let value = self.state.values[*call.args.get(param)?];
            (value.high == Some(value.low)).then_some(Bound::from(value.low))
        })?;
        call.args.get(same).copied()
    }

    fn push(&mut self, stored: Bounds, place: Option<PackPosition>) {
        self.state.values.push(stored);
        self.scope.push(place);
        self.state.fresh.push(true);
        if let Some(PackPosition { pack, slot: at }) = place {
            let domain = self.state.pack(pack);
            domain.forget(at);
            if !stored.is_nothing() {
                domain.introduce(at, stored);
            }
        }
    }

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
        let Some(PackPosition { pack, slot: at }) = self.scope.place(level) else {
            return true;
        };
        self.state.pack(pack).narrow(at, narrowed) && self.state.sync(pack, &self.scope)
    }

    fn constrain(&mut self, constraint: Constraint) -> bool {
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
        if let (
            Some(PackPosition { pack, slot: at }),
            Some(PackPosition {
                pack: with,
                slot: other,
            }),
        ) = (self.scope.place(x), self.scope.place(y))
            && pack == with
        {
            if !self.state.pack(pack).add(constraint.renamed(at, other)) {
                return false;
            }
            return self.state.sync(pack, &self.scope);
        }
        let (first, second) = by_bounds(constraint, first, second);
        self.narrow(x, first) && self.narrow(y, second)
    }

    fn between(&mut self, x: usize, y: usize, least: Option<Bound>, most: Option<Bound>) {
        if self.state.values[x].is_nothing() || self.state.values[y].is_nothing() {
            return;
        }
        let (
            Some(PackPosition { pack, slot: at }),
            Some(PackPosition {
                pack: with,
                slot: other,
            }),
        ) = (self.scope.place(x), self.scope.place(y))
        else {
            return;
        };
        if pack != with {
            return;
        }
        // A fresh value has no relations to preserve, so assigning it from an
        // existing one can use the fast path.
        if self.state.fresh.get(x).copied().unwrap_or(false) {
            self.state.fresh[x] = false;
            if self.state.pack(pack).assign(at, other, least, most) {
                self.state.sync(pack, &self.scope);
            }
            return;
        }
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
            self.state.sync(pack, &self.scope);
        }
    }

    fn selection(&mut self, level: Var, on: Var, arms: &[Arm]) {
        let Some(Defined::Operation(Operation::LessThan { .. }, a, b)) = self.defined[on] else {
            return;
        };
        let Some(tags) = self.implied[on].as_ref() else {
            return;
        };
        // compared records the true and false outcomes in that order.
        let [(yes, _), (no, _)] = tags.as_slice() else {
            return;
        };
        let mut min = true;
        let mut max = true;
        for arm in arms {
            let (Test::Tag(tag), Kind::Copy(from)) = (arm.test, &arm.body.tail.kind) else {
                return;
            };
            let (smaller, larger) = if *yes == Bounds::at(tag) {
                (a, b)
            } else if *no == Bounds::at(tag) {
                (b, a)
            } else {
                return;
            };
            min &= *from == smaller;
            max &= *from == larger;
        }
        if min {
            self.coordinates.minimum(level, a, b);
        }
        if min || max {
            for arg in [a, b] {
                self.between(level, arg, max.then_some(0), min.then_some(0));
            }
        }
    }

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
                args,
                recognition,
                callee,
                ..
            }) => {
                // Past climbing, an operand that holds nothing is never
                // reached and has no bounds to relate by. Climbing keeps
                // relating it, since that moves where bounds are widened.
                if args.iter().any(|&arg| self.state.values[arg].is_nothing()) {
                    if self.phase != Phase::Widening {
                        return;
                    }
                    self.found.widening_only = true;
                }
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
                    (Some(Operation::Mod), _) if D::DIRECT_FACTS && stored(1).low > 0 => {
                        self.between(level, args[1], None, Some(-1));
                    }
                    (Some(op @ (Operation::Mul | Operation::Div)), _) if D::DIRECT_FACTS => {
                        if let Some(limit) = self.scale_limit(op, args) {
                            self.between(level, limit, None, Some(0));
                        }
                        if op == Operation::Div
                            && let Some((low, high)) = self.midpoint(args)
                        {
                            self.between(level, low, Some(0), None);
                            self.between(level, high, None, Some(-1));
                        }
                    }
                    (None, None) if D::DIRECT_FACTS => {
                        if let Some((param, offset)) = self.plan.counted_results[*callee]
                            .as_ref()
                            .and_then(super::counted_result::Length::related_to)
                        {
                            self.between(level, args[param], Some(offset), Some(offset));
                        } else if matches!(
                            self.numeric.functions[*callee].evaluation,
                            Evaluation::Capped(_)
                        ) {
                            self.between(level, args[0], Some(0), Some(0));
                        }
                    }
                    _ => {}
                }
            }
            Kind::Match { on, arms, .. } if D::DIRECT_FACTS => self.selection(level, *on, arms),
            Kind::Const { .. } | Kind::Match { .. } => {}
        }
    }

    fn apply(&mut self, said: &[Said]) -> bool {
        let mut packed: Vec<Vec<Constraint>> = vec![Vec::new(); self.state.packs.len()];
        for &said in said {
            let holds = match said {
                Said::Holds(constraint) => {
                    let (x, y) = constraint.variables();
                    if let Some(pair) = self.constraint_pack(constraint, x, y) {
                        self.state.fresh[x] = false;
                        self.state.fresh[y] = false;
                        packed[pair.pack].push(constraint.renamed(pair.first, pair.second));
                        true
                    } else {
                        self.constrain(constraint)
                    }
                }
                Said::Shift(shift) => {
                    self.state.keep_shift(shift);
                    true
                }
                Said::Within(level, bounds) => self.narrow(level, bounds),
                Said::Differ(a, b) => {
                    let (first, second) = (self.state.values[a], self.state.values[b]);
                    self.narrow(a, exclude(first, second))
                        && self.narrow(b, exclude(second, first))
                        && self.order_strictly(a, b)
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
            if !holds || !self.state.sync(pack, &self.scope) {
                return false;
            }
        }
        true
    }

    /// Numbers that differ, one of them no greater than the other, are
    /// strictly ordered.
    fn order_strictly(&mut self, a: Var, b: Var) -> bool {
        if !D::DIRECT_FACTS {
            return true;
        }
        [(a, b), (b, a)].into_iter().all(|(less, more)| {
            self.difference(less, more) > 0
                || self.constrain(Constraint::difference(less, more, -1))
        })
    }

    fn constraint_pack(&self, constraint: Constraint, first: Var, second: Var) -> Option<PackPair> {
        if constraint.from == constraint.to
            || self.state.values[first].is_nothing()
            || self.state.values[second].is_nothing()
        {
            return None;
        }
        self.common_pack(first, second)
    }

    fn said_since(&self, outer: &State<D>, level: usize) -> Vec<Said> {
        let mut said: Vec<Said> = (0..level)
            .filter(|&at| self.state.values[at] != outer.values[at])
            .map(|at| Said::Within(at, self.state.values[at]))
            .collect();
        said.extend(self.state.shifts.iter().filter_map(|&shift| {
            let (x, y) = shift.variables();
            (x < level && y < level && !outer.shifts.contains(&shift)).then_some(Said::Shift(shift))
        }));
        for pack in 0..outer.packs.len() {
            let (now, before) = (&self.state.packs[pack], &outer.packs[pack]);
            if Rc::ptr_eq(now, before) || now == before {
                continue;
            }
            let members = self.scope.members(pack);
            let live = &members[..members.partition_point(|&member| member < level)];
            for (at, &first) in live.iter().enumerate() {
                for (other, &second) in live.iter().enumerate().skip(at + 1) {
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

    /// What a term passes as `param`, holding `value`. A call to itself
    /// from the entry passes a stepped parameter only what the closed form
    /// in its entry holds, however much more the walk says it can hold.
    fn passed(&self, kind: &Kind, param: usize, value: Bounds) -> Bounds {
        let Kind::Call(Call { callee, .. }) = kind else {
            return value;
        };
        if *callee != self.id || self.context.is_some() {
            return value;
        }
        let stepped = self.plan.loops[self.id]
            .as_ref()
            .is_some_and(|stepping| stepping.is_stepped(param));
        if !stepped {
            return value;
        }
        self.entries[self.id].values[param].map_or(value, |held| value.and(held))
    }

    fn record(&mut self, expr: usize, stored: Bounds) {
        if self.record_terms {
            self.found.written.push(RecordedBounds::Term {
                from: self.forwarded.take(),
                expr,
                bounds: stored,
            });
        }
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each kind of term")]
    fn term(&mut self, term: &Term, after: Continuation) -> Bounds {
        self.result_implications = None;
        self.result_record = None;
        if D::DIRECT_FACTS
            && let Kind::Call(call) = &term.kind
            && call
                .recognition
                .arithmetic
                .is_some_and(|recognized| recognized.operation == Operation::Monus)
            && !self.refresh_offsets(&call.args)
        {
            return Bounds::NOTHING;
        }
        // A term passed a value that holds nothing is never evaluated, so
        // it is passed nothing: what its other arguments hold says nothing.
        if let Kind::Call(Call { args, .. }) | Kind::Build { args, .. } = &term.kind
            && let Some(arguments) = self.arguments.take()
        {
            if args.iter().all(|&arg| !self.state.values[arg].is_nothing()) {
                for (param, &arg) in args.iter().enumerate() {
                    arguments.push(Argument {
                        expr: term.expr,
                        param,
                        bounds: self.passed(&term.kind, param, self.state.values[arg]),
                    });
                }
            }
            self.arguments = Some(arguments);
        }
        match &term.kind {
            Kind::Copy(from) => {
                if after == Continuation::Resume {
                    self.result_implications.clone_from(&self.implied[*from]);
                }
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
                self.result_record = self.constant_record(term.expr, record.as_ref());
                *value
            }
            Kind::Build {
                ctor,
                args,
                slots,
                built,
            } => {
                for (at, &arg) in args.iter().enumerate() {
                    // Copying an item back to the same field adds no values.
                    // Counting it again would keep a widened bound alive.
                    if matches!(self.defined[arg], Some(Defined::Element(source)) if source == slots + at)
                    {
                        continue;
                    }
                    self.found.built.push(SlotBounds {
                        slot: slots + at,
                        bounds: self.state.values[arg],
                    });
                }
                self.result_record = Some(Rc::new(self.built_record(*ctor, built, args)));
                match *built {
                    Built::Wrap => args
                        .first()
                        .map_or(Bounds::ANY, |&arg| self.state.values[arg]),
                    Built::Empty => Bounds::at(0),
                    Built::Step(rest) => args
                        .get(rest)
                        .map_or(Bounds::ANY, |&arg| self.state.values[arg].up()),
                    Built::Push(rest) => args
                        .get(rest)
                        .map_or(Bounds::ANY, |&arg| self.state.values[arg].up())
                        .and(self.numeric.pushed.unwrap_or(Bounds::ANY)),
                    Built::Tag(tag) => Bounds::at(tag),
                }
            }
            Kind::Call(call) => {
                self.site = term.expr;
                // Still visit the call. The same body can serve both proved
                // and unproved callers, and all inputs must reach it.
                let result = self.call(call, after);
                if let Some(&Some((limit, yes))) = self.numeric.all_below.get(call.callee)
                    && self
                        .elements(call.args[0])
                        .and_then(|e| e.high)
                        .is_some_and(|high| high < limit)
                {
                    result.and(Bounds::at(yes))
                } else {
                    result
                }
            }
            Kind::Match {
                on,
                arms,
                implications,
            } => {
                if self.record_terms {
                    self.found.written.push(RecordedBounds::Scrutinee {
                        expr: term.expr,
                        bounds: self.state.values[*on],
                    });
                }
                self.branch(*on, arms, *implications, after)
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "an operation, a sequence operation, a call walked apart and one that is not, each short"
    )]
    fn call(&mut self, call: &Call, after: Continuation) -> Bounds {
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
            (None, Some(op)) => {
                self.sequence_elements(callee, op, args);
                self.sequence(op, &stored)
            }
            (None, None)
                if let Evaluation::Capped(cap) = &self.numeric.functions[callee].evaluation =>
            {
                stored[0].and(*cap)
            }
            (None, None) if let Some(Some(radix)) = self.plan.digit_builds.get(callee) => radix
                .length(&stored)
                .and(self.length.unwrap_or(Bounds::ANY)),
            (None, None) if let Some(Some(join)) = self.plan.joins.get(callee) => join
                .length(&stored, self.fields, self.elements(args[0]))
                .and(self.length.unwrap_or(Bounds::ANY)),
            (None, None)
                if D::DIRECT_FACTS
                    && let Some(length) = &self.plan.counted_results[callee] =>
            {
                self.result_record =
                    if self.tracks_list_result(callee) && self.covered(callee, args, &stored) {
                        self.called_record(callee)
                    } else {
                        None
                    };
                self.counted_call_bounds(callee, length, &stored)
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
                    self.returned_lengths(callee, &stored, computed)
                };
            }
            // The callee's entry may exclude calls analyzed separately, so its
            // result tells us nothing about those calls.
            (None, None) if !self.covered(callee, args, &stored) => {
                self.result_record = None;
                Bounds::ANY
            }
            (None, None) => {
                self.result_record = self.called_record(callee);
                self.results[callee].unwrap_or(Bounds::NOTHING)
            }
        };
        if D::DIRECT_FACTS && !computed.is_nothing() {
            computed = self.direct_result(arithmetic, call.recognition.sequence, args, computed);
            computed = self.grid_result(arithmetic, call.recognition.sequence, args, computed);
            if let Some(ArithmeticRecognition {
                operation: operation @ (Operation::Div | Operation::Mod),
                ..
            }) = arithmetic
            {
                computed = self.division_below(operation, args, computed);
            }
            if call.recognition.sequence == Some(SequenceOperation::Replace) {
                let (list, index) = (args[0], args[1]);
                let within = self.difference(index, list) < 0 || self.below_product(index, list);
                self.found.written.push(RecordedBounds::Check {
                    expr: self.site,
                    omitted: within.then_some(super::Check::Replacement),
                });
            }
        }
        // A remainder is below its divisor, so `n % 2^64` fits in a word.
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
        if let Some(count) = call.count
            && let [input] = stored.as_slice()
            && let Some(bounds) = count.bounds(*input)
        {
            computed = computed.and(bounds);
        }
        if let Some(format) = call.truncation
            && let [input] = stored.as_slice()
            && let Some(bounds) = format.truncated_bounds(*input)
        {
            computed = computed.and(bounds);
        }
        // Recognized arithmetic has IEEE semantics even when its reference
        // body was analyzed with wider arguments. Keep the full format
        // for unknown inputs, including every possible NaN payload.
        if let Some(FloatBounds {
            operation,
            pattern,
            slots,
        }) = float
        {
            let finite = operation.nonnegative(&stored);
            for &slot in slots {
                self.found.built.push(SlotBounds {
                    slot,
                    bounds: finite.unwrap_or(*pattern),
                });
            }
            computed = finite.unwrap_or_else(|| computed.or(*pattern));
        }
        if after == Continuation::Resume
            && let Some(ArithmeticRecognition {
                operation: compare @ (Operation::Equals { .. } | Operation::LessThan { .. }),
                tags,
            }) = arithmetic
        {
            self.result_implications = Some(Rc::new(self.comparison(compare, tags, args)));
        }
        computed = self.returned_lengths(callee, &stored, computed);
        let inputs = self.build_call_inputs(callee, args, stored);
        self.found.calls.push(PendingCall { callee, inputs });
        if call.exit == CallExit::Diverges {
            Bounds::NOTHING
        } else {
            computed
        }
    }

    fn returned_lengths(&mut self, callee: usize, inputs: &[Bounds], mut result: Bounds) -> Bounds {
        let Some(facts) = self.numeric.returned_lengths.get(callee) else {
            return result;
        };
        if !D::DIRECT_FACTS || result.is_nothing() {
            return result;
        }
        for piece in &facts.pieces {
            let bound = piece.bounds(inputs);
            if let Some(field) = piece.field {
                let record = self
                    .result_record
                    .get_or_insert_with(|| Rc::new(Record::unknown_cases(&facts.cases)));
                Rc::make_mut(record).narrow_field(field.constructor.index(), field.index, bound);
            } else {
                result = result.and(bound);
            }
        }
        result
    }

    fn called_record(&self, callee: usize) -> Option<Rc<Record>> {
        if D::DIRECT_FACTS
            && let Some(Some(record)) = self.numeric.external_records.get(callee)
        {
            return Some(Rc::new(Record::of(record.ctor, record.fields.clone())));
        }
        match &self.result_bounds[callee] {
            Shape::Unseen => Some(Rc::new(Record::empty())),
            shape => shape.record(),
        }
    }

    fn counted_call_bounds(
        &self,
        callee: usize,
        length: &super::counted_result::Length,
        inputs: &[Bounds],
    ) -> Bounds {
        let cap = self
            .numeric
            .result_length_limits
            .get(callee)
            .copied()
            .flatten();
        let bounds = length.bounds(inputs).and(Bounds { low: 0, high: cap });
        if callee == self.id {
            bounds.and(length.induction_bounds(self.plan.loops[callee].as_ref(), self.induction))
        } else {
            bounds
        }
    }

    /// Propagate only changed extrema on monotone recursive arguments so caller
    /// bounds settle without one update per iteration.
    fn build_call_inputs(
        &self,
        called: usize,
        atoms: &[usize],
        values: Vec<Bounds>,
    ) -> CallInputs<D> {
        let mut inputs = self.unmodified_inputs(called, atoms, values);
        // Specialized inputs may be outside the general entry's bounds, so
        // propagate them unchanged.
        if called == self.id && self.context.is_none() {
            inputs.from_itself = true;

            for (at, &atom) in atoms.iter().enumerate() {
                // A recursive walk on its own tail introduces no new
                // elements. Only the other callers supply their range.
                if matches!(self.defined[atom], Some(Defined::Rest(source)) if source == at)
                    && self.numeric.functions[called].entry_inputs.is_none()
                {
                    inputs.set_elements(at, Bounds::NOTHING);
                }
                let values = &mut inputs.values;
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
        if let Some(Some(growth)) = self.numeric.growth.get(called) {
            let at = growth.list;
            let elements = if inputs.from_itself {
                Bounds::NOTHING
            } else {
                self.elements(atoms[at])
                    .and_then(|seed| growth.bound(&inputs.values, seed, self.numeric.length))
                    .unwrap_or(Bounds::ANY)
            };
            inputs.set_elements(at, elements);
        }
        inputs
    }

    /// A decreasing count bounds recursion during specialization, so it does
    /// not need widening.
    fn try_specialize_call(
        &mut self,
        callee: usize,
        args: &[Var],
        stored: &[Bounds],
    ) -> Option<(Bounds, Option<Rc<Record>>)> {
        // Specialize after the general result has settled so narrowing discards
        // only unreachable results.
        if self.phase != Phase::Specializing {
            return None;
        }
        // If the joined result already fits in half a word, specialization has
        // little to gain.
        let counted = &self.counts_down[callee];
        if counted.is_empty() {
            return None;
        }
        // The budget cannot prevent specialization of a call outside the
        // general entry's bounds.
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
        if stored.iter().any(|value| value.is_nothing()) {
            return Some((Bounds::NOTHING, Some(Rc::new(Record::empty()))));
        }
        self.evaluate_call_context(callee, args, stored)
    }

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
        let mut entry = Entry::new::<D>(args.len(), &self.layouts[callee]);
        entry.merge_inputs(&inputs, None, None);
        if D::DIRECT_FACTS {
            entry.merge_induction(
                &inputs.values,
                inputs.relations.as_ref(),
                &inputs.products,
                self.plan.loops[callee].as_ref(),
                None,
            );
        }
        let read = self.plan.read(
            callee,
            Known {
                results: self.results,
                result_shape: self.result_bounds,
                fields: self.fields,
                entries: self.entries,
            },
        );
        // The last walk needs fresh call arguments even if the result is
        // cached.
        if self.arguments.is_none()
            && let Some(kept) = self.plan.kept(callee, &entry, &read)
        {
            return Some(self.record_specialization(&kept));
        }
        // Only a cache miss consumes budget.
        self.budget.set(self.budget.get().saturating_sub(1));
        let layout = &self.layouts[callee];
        let initial = started::<D>(layout, &entry)?;
        let Evaluation::Body(body) = &self.numeric.functions[callee].evaluation else {
            return None;
        };
        let InitialState::Reachable { state, scope } = initial else {
            return Some((Bounds::NOTHING, Some(Rc::new(Record::empty()))));
        };
        let count = state.values.len();
        let walk = FunctionWalk {
            id: callee,
            induction: &entry.induction,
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
            forwarded: None,
            destructured: Vec::new(),
            result_bounds: self.result_bounds,
            defined: vec![None; count],
            coordinates: grid::Coordinates::default(),
            result_implications: None,
            exact: vec![None; count],
            phase: self.phase,
            record_terms: self.record_terms,
            arguments: self.arguments.as_deref_mut(),
            scope,
            state,
        };
        let mut taken = walk.state.values.clone();
        self.plan
            .bound_ordered_parameters(callee, &entry, &mut taken);
        let WalkResult { computed, found } = walk.finish(body);
        let kept = Rc::new(Kept {
            forwarded: forwarded::input(body, args.len(), &found.written),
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

    fn record_specialization(&mut self, kept: &Rc<Kept<D>>) -> (Bounds, Option<Rc<Record>>) {
        self.forwarded = kept.forwarded;
        self.found.parts.push(Rc::clone(kept));
        (kept.computed, kept.found.result_shape.clone())
    }

    fn covered(&self, callee: usize, args: &[Var], stored: &[Bounds]) -> bool {
        if self.phase != Phase::Specializing
            || self.counts_down[callee].is_empty()
            || !self.plan.specialized_sites.borrow()[self.site]
        {
            return true;
        }
        let inputs = self.build_call_inputs(callee, args, stored.to_vec());
        let mut entry = self.entries[callee].clone();
        !entry.merge_inputs(&inputs, None, self.plan.loops[callee].as_ref())
    }

    fn unmodified_inputs(
        &self,
        called: usize,
        atoms: &[usize],
        values: Vec<Bounds>,
    ) -> CallInputs<D> {
        let (relations, unknown) = if self.layouts[called].relates_parameters {
            let unknown = values.iter().map(|stored| stored.is_nothing()).collect();
            (Some(self.related(atoms, &values)), unknown)
        } else {
            (None, Vec::new())
        };
        let mut records = Vec::new();
        for (at, &atom) in atoms.iter().enumerate() {
            if let Some(record) = self.record_of(atom) {
                records.resize(at, None);
                records.push(Some(record));
            }
        }
        CallInputs {
            products: self.product_limits(called, atoms),
            values,
            records,
            relations,
            unknown,
            from_itself: false,
        }
    }

    fn common_pack(&self, first: Var, second: Var) -> Option<PackPair> {
        let first = self.scope.place(first)?;
        let second = self.scope.place(second)?;
        (first.pack == second.pack).then_some(PackPair {
            pack: first.pack,
            first: first.slot,
            second: second.slot,
        })
    }

    fn no_more(&self, first: usize, second: usize) -> bool {
        self.common_pack(first, second).is_some_and(|pair| {
            self.state.packs[pair.pack].get(
                node(pair.first, Sign::Positive),
                node(pair.second, Sign::Positive),
            ) <= 0
        })
    }

    fn difference(&self, first: Var, second: Var) -> Bound {
        let a = self.state.values[first];
        let b = self.state.values[second];
        if a.is_nothing() || b.is_nothing() {
            return INFINITE;
        }
        if first == second {
            return 0;
        }
        let scalar = a
            .high
            .map_or(INFINITE, |high| Bound::from(high) - Bound::from(b.low))
            .min(self.added_difference(first, second));
        self.common_pack(first, second).map_or(scalar, |pair| {
            scalar.min(self.state.packs[pair.pack].get(
                node(pair.first, Sign::Positive),
                node(pair.second, Sign::Positive),
            ))
        })
    }

    /// The most `first - second` can be where `second` is `first` and
    /// something more.
    fn added_difference(&self, first: Var, second: Var) -> Bound {
        let Some(Defined::Operation(Operation::Add, a, b)) = self.defined[second] else {
            return INFINITE;
        };
        [(a, b), (b, a)]
            .into_iter()
            .filter(|&(base, _)| base == first)
            .map(|(_, more)| -Bound::from(self.state.values[more].low))
            .min()
            .unwrap_or(INFINITE)
    }

    // Both (x * m) / d and (x / d) * m are at most x when m <= d.
    // Floor division only reduces the result and division by zero gives zero.
    fn scale_limit(&self, op: Operation, args: &[Var]) -> Option<Var> {
        if op == Operation::Mul {
            let &[a, b] = args else { return None };
            return [(a, b), (b, a)].into_iter().find_map(|(quotient, factor)| {
                let Defined::Operation(Operation::Div, dividend, divisor) = self.defined[quotient]?
                else {
                    return None;
                };
                (self.difference(factor, divisor) <= 0).then_some(dividend)
            });
        }
        let Some(Defined::Operation(Operation::Mul, a, b)) = self.defined[args[0]] else {
            return None;
        };
        [(a, b), (b, a)].into_iter().find_map(|(numerator, value)| {
            (self.difference(numerator, args[1]) <= 0 || self.reduced_by(numerator, args[1]))
                .then_some(value)
        })
    }

    // A remainder is below its divisor, and division by zero gives
    // zero. Look through a wrapping conversion of the denominator
    // only when its bounds rule out any change, including wrap to zero.
    fn reduced_by(&self, value: Var, denominator: Var) -> bool {
        let Some(Defined::Operation(Operation::Mod, _, modulus)) = self.defined[value] else {
            return false;
        };
        if modulus == denominator {
            return true;
        }
        let Some(Defined::Operation(Operation::Mod, original, width)) = self.defined[modulus]
        else {
            return false;
        };
        original == denominator
            && self.state.values[original]
                .high
                .zip(self.exact[width])
                .is_some_and(|(high, limit)| u128::from(high) < limit)
    }

    /// Where the dividend is below the divisor in every context that
    /// reaches the division, the quotient is zero and the remainder the
    /// dividend.
    fn division_below(&mut self, operation: Operation, args: &[Var], computed: Bounds) -> Bounds {
        let below = self.difference(args[0], args[1]) < 0;
        self.found.written.push(RecordedBounds::Check {
            expr: self.site,
            omitted: below.then_some(super::Check::Division),
        });
        match operation {
            _ if !below => computed,
            Operation::Div => computed.and(Bounds::at(0)),
            _ => computed.and(self.state.values[args[0]]),
        }
    }

    fn division_bounds(&self, args: &[Var]) -> Bounds {
        let high = self.counter_quotient(args[0], args[1]);
        let mut bounds = Bounds { low: 0, high };
        if let Some((low, high)) = self.midpoint(args) {
            bounds = bounds.and(Bounds {
                low: self.state.values[low].low,
                high: self.state.values[high]
                    .high
                    .and_then(|high| high.checked_sub(1)),
            });
        }
        bounds
    }

    fn midpoint(&self, args: &[Var]) -> Option<(Var, Var)> {
        if self.exact[args[1]] != Some(2) {
            return None;
        }
        let mut sum = args[0];
        while let Some(Defined::Copy(from)) = self.defined[sum] {
            sum = from;
        }
        let Some(Defined::Operation(Operation::Add, a, b)) = self.defined[sum] else {
            return None;
        };
        if self.difference(a, b) < 0 {
            Some((a, b))
        } else if self.difference(b, a) < 0 {
            Some((b, a))
        } else {
            None
        }
    }

    fn refresh_offsets(&mut self, operands: &[Var]) -> bool {
        operands.iter().all(|&operand| {
            self.offset_bounds(operand)
                .is_none_or(|bounds| self.narrow(operand, bounds))
        })
    }

    /// A later guard can narrow the source after an addition was evaluated.
    fn offset_bounds(&self, source: Var) -> Option<Bounds> {
        let (source, offset) = self.added_offset(source);
        (offset != 0).then(|| self.state.values[source].plus(Bounds::at(offset)))
    }

    fn added_offset(&self, mut source: Var) -> (Var, u64) {
        let mut offset = 0u64;
        let exact = |var: Var| self.exact[var].and_then(|known| u64::try_from(known).ok());
        while let Some(defined) = self.defined[source] {
            match defined {
                Defined::Copy(from) => source = from,
                Defined::Operation(Operation::Add, first, second) => {
                    let Some((from, added)) = exact(second).map_or_else(
                        || exact(first).map(|amount| (second, amount)),
                        |amount| Some((first, amount)),
                    ) else {
                        break;
                    };
                    let Some(total) = offset.checked_add(added) else {
                        return (source, offset);
                    };
                    offset = total;
                    source = from;
                }
                Defined::Operation(..) | Defined::Rest(_) | Defined::Element(_) => break,
            }
        }
        (source, offset)
    }

    fn comparison(&self, op: Operation, tags: ComparisonTags, args: &[Var]) -> Implications {
        let mut implications = compared(op, tags, args);
        if D::DIRECT_FACTS && self.plan.extents.coordinates(self.id) {
            // Keep the comparison of the underlying values even when the sums
            // themselves are local to a short-circuiting arm.
            for (_, said) in &mut implications {
                for at in 0..said.len() {
                    let Said::Holds(constraint) = said[at] else {
                        continue;
                    };
                    let (left, right) = constraint.variables();
                    let (a, more) = self.added_offset(left);
                    let (b, less) = self.added_offset(right);
                    let bound = constraint.bound - Bound::from(more) + Bound::from(less);
                    if bound < -1 && (a != left || b != right) {
                        said.push(Said::Shift(Constraint::difference(a, b, bound)));
                    }
                }
            }
        }
        implications
    }

    fn grid_result(
        &self,
        arithmetic: Option<ArithmeticRecognition>,
        sequence: Option<SequenceOperation>,
        args: &[Var],
        stored: Bounds,
    ) -> Bounds {
        let bounded = match (arithmetic, sequence, args) {
            (None, Some(SequenceOperation::Drop), &[length, index])
                if stored.low == 0 && self.below_product(index, length) =>
            {
                Bounds { low: 1, high: None }
            }
            (
                Some(ArithmeticRecognition {
                    operation: Operation::LessThan { .. },
                    tags,
                }),
                _,
                &[left, right],
            ) if stored.high != Some(stored.low)
                && (self.below_product(left, right) || self.quotient_below(left, right)) =>
            {
                Bounds::at(tags.yes)
            }
            _ => return stored,
        };
        stored.and(bounded)
    }

    fn difference_bounds(&mut self, left: Var, right: Var, monus: bool) -> Bounds {
        let mut least = -self.difference(right, left);
        if monus {
            if !self.plan.extent_lengths.is_empty()
                && let Some(grid) = self.neighbour_difference(left, right)
            {
                least = least.max(grid);
            }
            self.found.written.push(RecordedBounds::Check {
                expr: self.site,
                omitted: (least >= 0).then_some(super::Check::Subtraction),
            });
        }
        bounds_of(
            Some(least.max(0)),
            Some(self.difference(left, right).max(0)),
        )
    }

    fn direct_result(
        &mut self,
        arithmetic: Option<ArithmeticRecognition>,
        sequence: Option<SequenceOperation>,
        args: &[Var],
        stored: Bounds,
    ) -> Bounds {
        let operation = arithmetic.map(|recognized| recognized.operation);
        let bounds = match (operation, sequence) {
            (Some(op @ (Operation::Mul | Operation::Div)), _) => {
                if let Some(limit) = self.scale_limit(op, args) {
                    let high = self.state.values[limit].high;
                    return stored.and(Bounds { low: 0, high });
                }
                if op != Operation::Div {
                    return stored;
                }
                self.division_bounds(args)
            }
            (Some(Operation::Monus), _) | (None, Some(SequenceOperation::Drop)) => {
                self.difference_bounds(args[0], args[1], operation == Some(Operation::Monus))
            }
            (Some(Operation::LessThan { .. } | Operation::Equals { .. }), _) => {
                let tags = arithmetic.expect("a comparison has tags").tags;
                let x = self.difference(args[0], args[1]);
                let y = self.difference(args[1], args[0]);
                match operation {
                    Some(Operation::LessThan { .. }) if x < 0 => Bounds::at(tags.yes),
                    Some(Operation::LessThan { .. }) if y <= 0 => Bounds::at(tags.no),
                    Some(Operation::Equals { .. }) if x < 0 || y < 0 => Bounds::at(tags.no),
                    Some(Operation::Equals { .. }) if x == 0 && y == 0 => Bounds::at(tags.yes),
                    _ => return stored,
                }
            }
            _ => return stored,
        };
        stored.and(bounds)
    }

    /// What the pack and the definitions of two values say of them, signed
    /// as an octagon's nodes are.
    fn relation(&self, first: Var, from: Sign, second: Var, to: Sign) -> Bound {
        let packed = self.common_pack(first, second).map_or(INFINITE, |pair| {
            self.state.packs[pair.pack].get(node(pair.first, from), node(pair.second, to))
        });
        packed.min(match (from, to) {
            (Sign::Positive, Sign::Positive) => self.added_difference(first, second),
            (Sign::Negative, Sign::Negative) => self.added_difference(second, first),
            _ => INFINITE,
        })
    }

    fn related(&self, atoms: &[usize], values: &[Bounds]) -> D {
        let most = |stored: Bounds, sign: Sign| -> Bound {
            if sign == Sign::Negative {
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
                for (from, to) in SIGNS {
                    let (u, v) = (most(values[at], from), most(values[other], to.opposite()));
                    let mut bound = if u >= INFINITE || v >= INFINITE {
                        INFINITE
                    } else {
                        u + v
                    };
                    bound = bound.min(self.relation(first, from, second, to));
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

    fn sequence(&mut self, op: SequenceOperation, stored: &[Bounds]) -> Bounds {
        if op == SequenceOperation::Take
            && self.context.is_some()
            && stored[0].high.is_some_and(|len| len <= stored[1].low)
        {
            self.forwarded = Some(0);
        }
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
        // An unreached path can receive a shorter sequence later during
        // widening, so delay the maximum length until widening ends.
        if counted.is_nothing() {
            return if self.phase == Phase::Widening {
                self.found.widening_only = true;
                counted
            } else {
                length
            };
        }
        counted.and(length)
    }

    fn branch(
        &mut self,
        on: Var,
        arms: &[Arm],
        mode: MatchImplications,
        after: Continuation,
    ) -> Bounds {
        let stored = self.state.values[on];
        let arms = arms.iter().filter(|arm| reaches(stored, arm.test));
        let mut joined = Joined::default();
        match after {
            Continuation::Return => self.returning_arms(on, arms, &mut joined),
            Continuation::Resume => {
                let implications = self.binding_arms(on, arms, mode, &mut joined);
                self.result_implications =
                    (!implications.is_empty()).then(|| Rc::new(implications));
            }
        }
        let bounds = joined.bounds;
        self.result_record = joined.result_shape();
        bounds
    }

    /// Returning arms need the enclosing state only for their siblings.
    fn returning_arms<'a>(
        &mut self,
        on: Var,
        arms: impl Iterator<Item = &'a Arm>,
        joined: &mut Joined,
    ) {
        let mut arms = arms.peekable();
        let level = self.state.values.len();
        let mut outer = None;
        while let Some(arm) = arms.next() {
            if let Some(saved) = &outer {
                self.state.clone_from(saved);
                self.truncate(level);
            } else if arms.peek().is_some() {
                outer = Some(self.state.clone());
            }
            if self.enter(on, arm) {
                let found = self.block(&arm.body, Continuation::Return);
                joined.take(found, self.result_record.take());
            }
        }
    }

    fn binding_arms<'a>(
        &mut self,
        on: Var,
        arms: impl Iterator<Item = &'a Arm>,
        mode: MatchImplications,
        joined: &mut Joined,
    ) -> Implications {
        let outer = self.state.clone();
        let level = outer.values.len();
        let mut surviving: Option<State<D>> = None;
        let mut implications = Vec::new();
        let mut arms = arms.enumerate().peekable();
        while let Some((index, arm)) = arms.next() {
            if index != 0 {
                self.state.clone_from(&outer);
                self.truncate(level);
            }
            if !self.enter(on, arm) {
                continue;
            }
            let found = self.block(&arm.body, Continuation::Resume);
            joined.take(found, self.result_record.take());
            let result_shape = self.result_implications.take();
            if found.is_nothing() {
                continue;
            }
            if matches!(mode, MatchImplications::Track) {
                self.gather(&mut implications, found, result_shape, &outer, level);
                if let Some((_, said)) = implications.last_mut() {
                    said.extend(self.collect_implications(&arm.body.tail, level));
                }
            }
            self.state.truncate(level);
            if let Some(surviving) = &mut surviving {
                surviving.join(&self.state);
            } else if arms.peek().is_some() {
                surviving = Some(self.state.clone());
            } else {
                self.truncate(level);
                return implications;
            }
        }
        self.state = surviving.unwrap_or(outer);
        self.truncate(level);
        implications
    }

    fn truncate(&mut self, level: usize) {
        self.scope.truncate(level);
        self.implied.truncate(level);
        self.records.truncate(level);
        self.defined.truncate(level);
        self.coordinates.truncate(level);
        self.exact.truncate(level);
        self.destructured
            .retain(|arm| arm.fields.iter().all(|&field| field < level));
    }

    fn record_of(&self, value: Var) -> Option<Rc<Record>> {
        let Some(Destructured { ctor, fields, .. }) = self
            .destructured
            .iter()
            .rev()
            .find(|arm| arm.scrutinee == value)
        else {
            return self.records[value].clone();
        };
        let mut record = self.record_with_fields(*ctor, fields);
        record.elements = self.elements(value);
        Some(Rc::new(record))
    }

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
            Said::Holds(constraint) | Said::Shift(constraint) => {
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

    fn enter(&mut self, on: Var, arm: &Arm) -> bool {
        self.state.narrowed.clear();
        self.entered(on, arm)
            && (!D::DIRECT_FACTS || self.induction(false))
            && self.backward()
            && (!D::DIRECT_FACTS || self.induction(false))
    }

    // For a <= b, a² <= a*b <= b². Use the two ends separately:
    // the product interval may contain no perfect square.
    fn ordered_product(&mut self, a: Var, b: Var, product: Bounds) -> bool {
        for (small, large) in [(a, b), (b, a)] {
            if self.difference(small, large) <= 0 {
                let Bounds { low, high } = crate::backward::square_root(product);
                return self.narrow(small, Bounds { low: 0, high })
                    && self.narrow(large, Bounds { low, high: None });
            }
        }
        true
    }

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
                    Some(Defined::Operation(Operation::Mul, a, b)) if a == b => {
                        self.narrow(a, crate::backward::square_root(stored))
                    }
                    Some(Defined::Operation(op, a, b)) => crate::backward::operands(
                        op,
                        stored,
                        self.state.values[a],
                        self.state.values[b],
                    )
                    .is_none_or(|bounds| {
                        self.narrow(a, bounds.first)
                            && self.narrow(b, bounds.second)
                            && (op != Operation::Mul || self.ordered_product(a, b, stored))
                    }),
                    None | Some(Defined::Rest(_) | Defined::Element(_)) => true,
                };
                if !holds {
                    return false;
                }
            }
        }
        true
    }

    fn entered(&mut self, on: Var, arm: &Arm) -> bool {
        let stored = self.state.values[on];
        let level = self.state.values.len();
        match arm.test {
            Test::Wrapper => {
                self.bind_fields(on, arm, stored, Bounds::NOTHING);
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
        self.remember_list(on, arm, level);
        self.exact.resize(self.state.values.len(), None);
        // Only a tag-valued bound distinguishes constructors.
        match arm.test {
            Test::Tag(tag) => self.take_implied(on, tag),
            _ => true,
        }
    }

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

    fn left_by(&mut self, value: Var) -> bool {
        let Some(arms) = self.implied[value].clone() else {
            return true;
        };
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

    fn bind_fields(&mut self, on: Var, arm: &Arm, whole: Bounds, rest: Bounds) {
        let record = self.record_of(on);
        let first = self.state.values.len();
        let built = record.as_ref().and_then(|record| record.fields(arm.ctor));
        for (at, &FieldBinding { site, field }) in arm.fields.iter().enumerate() {
            let nested = self.destructured_record(on, arm, at, field, record.as_deref());
            let stored = match field {
                Field::Whole => whole,
                Field::Rest => rest,
                Field::Slot { slot, tags, within } => {
                    let built = built
                        .and_then(|fields| fields.get(at))
                        .copied()
                        .or(within)
                        .unwrap_or_else(|| self.slot_bounds(on, arm, at, slot));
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
            self.records.push(nested);
        }
        // The destructured fields refine the record only within this arm.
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

fn by_bounds(constraint: Constraint, first: Bounds, second: Bounds) -> (Bounds, Bounds) {
    let span = |stored: Bounds, sign: Sign| -> (Option<Bound>, Option<Bound>) {
        let (low, high) = (Bound::from(stored.low), stored.high.map(Bound::from));
        if sign == Sign::Negative {
            (high.map(|high| -high), Some(-low))
        } else {
            (Some(low), high)
        }
    };
    let at_most = |most: Option<Bound>, sign: Sign| -> Bounds {
        match (most, sign) {
            (None, _) => Bounds::ANY,
            (Some(most), Sign::Positive) => bounds_of(None, Some(most)),
            (Some(most), Sign::Negative) => bounds_of(Some(-most), None),
        }
    };
    let from_sign = Sign::of_node(constraint.from);
    let to_sign = Sign::of_node(constraint.to);
    if constraint.own() {
        let half = constraint.bound.div_euclid(2);
        return if from_sign == Sign::Negative {
            let least = bounds_of(Some(-half), None);
            (first.and(least), second.and(least))
        } else {
            let most = bounds_of(None, Some(half));
            (first.and(most), second.and(most))
        };
    }
    let (from, to) = (span(first, from_sign), span(second, to_sign));
    let u_most = to.1.map(|most| constraint.bound + most);
    let minus_v_most = from.0.map(|least| constraint.bound - least);
    (
        first.and(at_most(u_most, from_sign)),
        second.and(at_most(minus_v_most, to_sign.opposite())),
    )
}

pub(super) fn bounds_of(least: Option<Bound>, most: Option<Bound>) -> Bounds {
    let low = least.map_or(0, |least| u64::try_from(least.max(0)).unwrap_or(u64::MAX));
    let high = match most {
        None => None,
        Some(most) if most < 0 => return Bounds::NOTHING,
        Some(most) => u64::try_from(most).ok(),
    };
    Bounds { low, high }
}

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
