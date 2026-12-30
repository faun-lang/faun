//! [`stepped`] finds the parameters a recursive definition steps by a
//! constant each time it calls itself, and bounds them in closed form.
//!
//! A count passed on as the rest of its own match goes down by one; a value
//! built one larger, appended to, or added a constant goes up by that much.
//! A count that goes down at every call bounds how many times the
//! definition calls itself in a row, so each stepped parameter is bounded
//! by what the first call passes, its steps and that count. The solver
//! takes those bounds for a call from outside, and does not climb to them
//! one call to itself at a time.
//!
//! Why the bounds hold, for a definition entered with values `v`:
//! - Each call to itself passes each stepped parameter exactly as it was,
//!   moved by a constant. A count moves down only as the rest of a match
//!   that found it nonzero, and every natural is at least zero, so a
//!   counter `q` moved down by at least `d` at every call allows at most
//!   `K = v[q] / d` calls in a row.
//! - After `k <= K` calls, parameter `p` moved by `least <= by <= most`
//!   each time is within `v[p] + k * least ..= v[p] + k * most`.
//! - A relation `u - w <= b` between two stepped parameters moves by
//!   `D`, the most any one call moves `u - w`, at each call, so it
//!   holds with `b + K * D` where `D > 0`, and as it was otherwise.
//! - A length built one larger is capped as building caps it.
//!
//! `K` and a step can each be as wide as a word or wider, so their product
//! saturates. A saturated bound is past every word, so it bounds nothing.

use crate::Bounds;
use crate::bounds::COUNTED_STEP;
use crate::domain::{Bound, INFINITE};
use crate::facts::{Operation, SequenceOperation};
use crate::numeric::{
    ArithmeticRecognition, Arm, Block, Built, Call, CallRecognition, Evaluation, Field, Kind,
    Numeric, Term, Test,
};

mod pairs;
pub(super) use pairs::{Pair, PairBounds};

/// How a definition that calls itself steps its parameters, for those it
/// steps by a constant at every call to itself.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Loop {
    /// Each call to itself: how far it moves each parameter. Only those
    /// of stepped parameters are read.
    calls: Vec<Vec<Bound>>,
    stepped: Vec<Option<Step>>,
    counters: Vec<Counter>,
    pub(super) pairs: Vec<Pair>,
    /// Whether a word holds a [counted](Bounds::widened) number.
    counts: bool,
}

/// How far the calls to itself move one parameter, and where a call
/// moving it up caps it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Step {
    least: Bound,
    most: Bound,
    cap: Option<Bound>,
}

/// A parameter every call to itself moves down, by at least `by`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Counter {
    limit: Option<u64>,
    param: usize,
    by: Bound,
}

impl Counter {
    fn decreasing(param: usize, moves: &[Moved]) -> Option<Self> {
        let most = moves.iter().map(|moved| moved.by).max()?;
        (most < 0).then_some(Self {
            param,
            by: -most,
            limit: None,
        })
    }
}

/// The greatest lengths building and appending give.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Caps {
    pub pushed: Option<Bounds>,
    pub length: Option<Bounds>,
    /// Whether a word holds a [counted](Bounds::widened) number.
    pub counts: bool,
}

/// How `body`, the body of definition `at` with `params` parameters, steps
/// them; nothing where it never calls itself, or steps nothing it can
/// bound.
pub(super) fn stepped(
    body: &Block,
    at: usize,
    params: usize,
    caps: Caps,
    numeric: &Numeric,
) -> Option<Loop> {
    let mut scan = Scan {
        at,
        numeric,
        chosen: (0..params)
            .map(|param| {
                vec![Some(Moved {
                    param,
                    by: 0,
                    limit: OffsetLimit::Exact,
                    cap: None,
                })]
            })
            .collect(),
        exact: vec![None; params],
        fields: vec![Vec::new(); params],
        calls: Vec::new(),
    };
    scan.block(body);
    let mut info = Loop::new(&scan.calls, params, caps)?;
    let limit = |param| {
        numeric.sequence_params.binary_search(&(at, param)).ok()?;
        caps.length
    };
    for counter in &mut info.counters {
        counter.limit = limit(counter.param).and_then(|b| b.high);
    }
    for pair in &mut info.pairs {
        pair.limits = [pair.first, pair.second].map(|i| limit(i).unwrap_or(Bounds::ANY));
    }
    Some(info)
}

impl Loop {
    pub(super) fn stable(&self, at: usize) -> bool {
        self.stepped[at].is_some_and(|s| s.least == 0 && s.most == 0)
    }

    fn new(calls: &[Vec<Option<Moved>>], params: usize, caps: Caps) -> Option<Self> {
        let moves = |param: usize| -> Option<Vec<Moved>> {
            calls
                .iter()
                .map(|call| call[param].filter(|moved| moved.param == param && moved.is_exact()))
                .collect()
        };
        let counters: Vec<Counter> = (0..params)
            .filter_map(|param| Counter::decreasing(param, &moves(param)?))
            .collect();
        let stepped: Vec<Option<Step>> = (0..params)
            .map(|param| Step::of(&moves(param)?, caps))
            .map(|step| {
                step.filter(|step| step.most <= 0 || !counters.is_empty() || step.cap.is_some())
            })
            .collect();
        let pairs = pairs::find(calls, params);
        if pairs.is_empty() && stepped.iter().all(Option::is_none) {
            return None;
        }
        let calls = calls.iter().map(|call| offsets(call)).collect();
        Some(Self {
            calls,
            stepped,
            counters,
            pairs,
            counts: caps.counts,
        })
    }

    pub(super) fn counted_returns(&self) -> impl Iterator<Item = (usize, Option<usize>)> + '_ {
        let shifts = |by| {
            self.stepped
                .iter()
                .enumerate()
                .filter_map(move |(param, step)| {
                    step.is_some_and(|step| step.least == by && step.most == by)
                        .then_some(param)
                })
        };
        let counted = shifts(-1).flat_map(move |count| {
            std::iter::once((count, None)).chain(shifts(1).map(move |built| (count, Some(built))))
        });
        counted.chain(shifts(0).map(|stable| (stable, None)))
    }

    /// Whether the definition calls itself only so many times in a row.
    pub(super) const fn counts_down(&self) -> bool {
        !self.counters.is_empty()
    }

    /// Whether the closed form bounds `param`.
    pub(super) fn is_stepped(&self, param: usize) -> bool {
        self.stepped[param].is_some()
    }

    /// How many times in a row a definition first passed `values` can
    /// call itself; nothing where no counter bounds it.
    pub(super) fn calls(&self, values: &[Bounds]) -> Option<Bound> {
        self.counters
            .iter()
            .filter_map(|counter| {
                let passed = values[counter.param];
                if passed.is_nothing() {
                    return Some(0);
                }
                passed
                    .high
                    .into_iter()
                    .chain(counter.limit)
                    .min()
                    .map(|high| Bound::from(high) / counter.by)
            })
            .min()
    }

    /// What `param` can be, from a first call passing `found` and calling
    /// itself at most `calls` times.
    pub(super) fn value(&self, param: usize, found: Bounds, calls: Option<Bound>) -> Bounds {
        let Some(step) = self.stepped[param] else {
            return found;
        };
        if found.is_nothing() {
            return found;
        }
        let low = if step.least < 0 {
            calls.map_or(0, |calls| {
                natural(after(Bound::from(found.low), calls, step.least)).unwrap_or(0)
            })
        } else {
            found.low
        };
        let high = if step.most > 0 {
            let moved = calls
                .zip(found.high)
                .map(|(calls, high)| after(Bound::from(high), calls, step.most));
            let up = match (moved, step.cap) {
                (Some(moved), Some(cap)) => Some(moved.min(cap)),
                (moved, cap) => moved.or(cap),
            };
            up.zip(found.high)
                .and_then(|(up, high)| natural(up.max(Bound::from(high))))
        } else {
            found.high
        };
        if self.counts && step.most <= Bound::from(COUNTED_STEP) {
            found.widened(low, high)
        } else {
            Bounds::new(low, high)
        }
    }

    /// What bounds a relation `x - y <= bound` between two parameters
    /// once the definition has called itself at most `calls` times.
    pub(super) fn relation(&self, x: usize, y: usize, bound: Bound, calls: Option<Bound>) -> Bound {
        if !self.is_stepped(x) || !self.is_stepped(y) || bound >= INFINITE {
            return bound;
        }
        let most = self
            .calls
            .iter()
            .map(|call| call[x].saturating_sub(call[y]))
            .max()
            .unwrap_or(0);
        if most <= 0 {
            return bound;
        }
        calls.map_or(INFINITE, |calls| after(bound, calls, most).min(INFINITE))
    }
}

fn offsets(call: &[Option<Moved>]) -> Vec<Bound> {
    call.iter()
        .map(|moved| moved.map_or(0, |moved| moved.by))
        .collect()
}

impl Step {
    fn of(moves: &[Moved], caps: Caps) -> Option<Self> {
        let least = moves.iter().map(|moved| moved.by).min()?;
        let most = moves.iter().map(|moved| moved.by).max()?;
        let cap = moves
            .iter()
            .filter(|moved| moved.by > 0)
            .map(|moved| caps.high(moved.cap?))
            .try_fold(0, |most: Bound, high| Some(most.max(high?)));
        Some(Self { least, most, cap })
    }
}

/// How a call passes its values into a definition that steps its
/// parameters: from outside, the closed form of each; from the
/// definition's own walk, nothing the closed form bounds.
pub(super) enum Passed<'a> {
    Exactly,
    FromItself(&'a Loop),
    FromOutside {
        stepping: &'a Loop,
        calls: Option<Bound>,
    },
}

impl<'a> Passed<'a> {
    pub(super) fn new(stepping: Option<&'a Loop>, from_itself: bool, values: &[Bounds]) -> Self {
        match stepping {
            None => Self::Exactly,
            Some(stepping) if from_itself => Self::FromItself(stepping),
            Some(stepping) => Self::FromOutside {
                stepping,
                calls: stepping.calls(values),
            },
        }
    }

    pub(super) fn skips(&self, param: usize) -> bool {
        matches!(self, Self::FromItself(stepping) if stepping.is_stepped(param))
    }

    pub(super) fn value(&self, param: usize, found: Bounds) -> Bounds {
        match *self {
            Self::FromOutside { stepping, calls } => stepping.value(param, found, calls),
            _ => found,
        }
    }

    pub(super) fn relation(&self, x: usize, y: usize, bound: Bound) -> Bound {
        match *self {
            Self::FromOutside { stepping, calls } => stepping.relation(x, y, bound, calls),
            _ => bound,
        }
    }
}

impl Caps {
    fn high(self, cap: Cap) -> Option<Bound> {
        let bounds = match cap {
            Cap::Pushed => self.pushed,
            Cap::Length => self.length,
        };
        bounds?.high.map(Bound::from)
    }
}

/// Where `calls` moves by `by` take `start`.
const fn after(start: Bound, calls: Bound, by: Bound) -> Bound {
    start.saturating_add(calls.saturating_mul(by))
}

/// The natural `value` is, where a `u64` holds it.
fn natural(value: Bound) -> Option<u64> {
    u64::try_from(value.max(0)).ok()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cap {
    Pushed,
    Length,
}

/// Where a value is one parameter moved by a constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Moved {
    param: usize,
    by: Bound,
    limit: OffsetLimit,
    /// Where the last move up was building or appending, which caps it.
    cap: Option<Cap>,
}

const CONSTANT: usize = usize::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OffsetLimit {
    Exact,
    AtMost,
    AtLeast,
}

impl Moved {
    const fn is_exact(self) -> bool {
        matches!(self.limit, OffsetLimit::Exact)
    }

    fn constant(value: u64) -> Self {
        Self {
            param: CONSTANT,
            by: Bound::from(value),
            limit: OffsetLimit::Exact,
            cap: None,
        }
    }
}

#[derive(Clone)]
struct FieldMove {
    field: super::super::ResultField,
    moved: Moved,
}

struct Scan<'a> {
    at: usize,
    numeric: &'a Numeric,
    exact: Vec<Option<u128>>,
    fields: Vec<Vec<FieldMove>>,
    /// What each local can be, by the arms of the match it names.
    chosen: Vec<Vec<Option<Moved>>>,
    calls: Vec<Vec<Option<Moved>>>,
}

/// The most ways the matches a call passes are told apart.
const MOST_CHOICES: usize = 8;

/// What a local is however it is chosen, where that is one thing.
const fn single(chosen: &[Option<Moved>]) -> Option<Moved> {
    match *chosen {
        [moved] => moved,
        _ => None,
    }
}

impl Scan<'_> {
    fn moved(&self, var: usize) -> Option<Moved> {
        single(&self.chosen[var])
    }

    /// What `block` gives, by each way through the matches that choose it.
    fn block(&mut self, block: &Block) -> Vec<Option<Moved>> {
        let level = self.chosen.len();
        for statement in &block.statements {
            let chosen = self.choices(&statement.term);
            let exact = match statement.term.kind {
                Kind::Const { exact, .. } => exact,
                Kind::Copy(from) => self.exact[from],
                _ => None,
            };
            self.fields.push(self.result_fields(&statement.term));
            self.exact.push(exact);
            self.chosen.push(chosen);
        }
        let result = self.choices(&block.tail);
        self.leave(level);
        result
    }

    fn choices(&mut self, term: &Term) -> Vec<Option<Moved>> {
        match &term.kind {
            Kind::Copy(from) => self.chosen[*from].clone(),
            Kind::Match { on, arms, .. } => {
                let mut chosen = Vec::new();
                for arm in arms {
                    for moved in self.arm(*on, arm) {
                        if !chosen.contains(&moved) {
                            chosen.push(moved);
                        }
                    }
                }
                chosen
            }
            _ => vec![self.term(term)],
        }
    }

    fn leave(&mut self, level: usize) {
        self.exact.truncate(level);
        self.fields.truncate(level);
        self.chosen.truncate(level);
    }

    /// A value moved down keeps its cap; one moved up has the cap of what
    /// moved it, if any.
    fn shifted(&self, var: usize, by: Bound, cap: Option<Cap>) -> Option<Moved> {
        let moved = self.moved(var)?;
        Some(Moved {
            by: moved.by.checked_add(by)?,
            cap: if by < 0 { moved.cap } else { cap },
            ..moved
        })
    }

    fn term(&mut self, term: &Term) -> Option<Moved> {
        match &term.kind {
            Kind::Copy(from) => self.moved(*from),
            Kind::Build { args, built, .. } => match *built {
                Built::Wrap => args.first().and_then(|&arg| self.moved(arg)),
                Built::Step(rest) => self.shifted(args[rest], 1, None),
                Built::Push(rest) => self.shifted(args[rest], 1, Some(Cap::Pushed)),
                Built::Empty => Some(Moved::constant(0)),
                Built::Tag(_) => None,
            },
            Kind::Call(call) => self.call(call),
            Kind::Match { .. } => single(&self.choices(term)),
            Kind::Const { value, .. } if value.high == Some(value.low) => {
                Some(Moved::constant(value.low))
            }
            Kind::Const { .. } => None,
        }
    }

    fn arm(&mut self, on: usize, arm: &Arm) -> Vec<Option<Moved>> {
        let level = self.chosen.len();
        for (index, binding) in arm.fields.iter().enumerate() {
            let moved = match (arm.test, binding.field) {
                (Test::Step(_), Field::Rest) => self.shifted(on, -1, None),
                (_, Field::Whole) => self.moved(on),
                _ => self.fields[on]
                    .iter()
                    .find(|field| {
                        field.field.constructor.index() == arm.ctor && field.field.index == index
                    })
                    .map(|field| field.moved),
            };
            self.fields.push(Vec::new());
            self.exact.push(None);
            self.chosen.push(vec![moved]);
        }
        let result = self.block(&arm.body);
        self.leave(level);
        result
    }

    fn constant(&self, var: usize) -> Option<Bound> {
        self.exact[var].and_then(|exact| Bound::try_from(exact).ok())
    }

    /// A call to itself is recorded whatever it is recognized as: the
    /// solver passes it what it passes all the same. One passing what a
    /// match gives is a call from each of its arms.
    fn call(&mut self, call: &Call) -> Option<Moved> {
        let Call {
            callee,
            args,
            recognition,
            ..
        } = call;
        if *callee == self.at {
            let mut calls = vec![Vec::with_capacity(args.len())];
            for &arg in args {
                let chosen = &self.chosen[arg];
                if chosen.is_empty() || calls.len() * chosen.len() > MOST_CHOICES {
                    let moved = self.moved(arg);
                    for call in &mut calls {
                        call.push(moved);
                    }
                } else {
                    calls = calls
                        .iter()
                        .flat_map(|call| chosen.iter().map(|&moved| [&call[..], &[moved]].concat()))
                        .collect();
                }
            }
            self.calls.append(&mut calls);
            return None;
        }
        self.called(*callee, args, recognition)
    }

    fn called(
        &self,
        callee: usize,
        args: &[usize],
        recognition: &CallRecognition,
    ) -> Option<Moved> {
        match recognition {
            CallRecognition {
                arithmetic:
                    Some(ArithmeticRecognition {
                        operation: Operation::Add,
                        ..
                    }),
                ..
            } if args.len() == 2 => match (self.constant(args[0]), self.constant(args[1])) {
                (_, Some(by)) => self.shifted(args[0], by, None),
                (Some(by), _) => self.shifted(args[1], by, None),
                _ => None,
            },
            CallRecognition {
                arithmetic: None,
                sequence: Some(SequenceOperation::Append),
            } => self.shifted(args[0], 1, Some(Cap::Length)),
            CallRecognition {
                arithmetic: None,
                sequence: Some(SequenceOperation::Prepend | SequenceOperation::ReverseOnto),
            } => self
                .growing_concat(args[0], args[1])
                .or_else(|| self.growing_concat(args[1], args[0])),
            CallRecognition {
                arithmetic: None,
                sequence: Some(SequenceOperation::Length | SequenceOperation::Replace),
            } => self.moved(args[0]),
            _ if matches!(
                self.numeric.functions[callee].evaluation,
                Evaluation::Capped(_)
            ) =>
            {
                self.moved(args[0])
            }
            _ => self
                .slice_moves(callee, args)
                .find_map(|(path, moved)| path.is_empty().then_some(moved)),
        }
    }

    fn growing_concat(&self, base: usize, added: usize) -> Option<Moved> {
        let start = self.moved(base)?;
        if start.param == CONSTANT || start.limit == OffsetLimit::AtMost {
            return None;
        }
        let count = self
            .moved(added)
            .filter(|added| added.param == CONSTANT && added.is_exact());
        let moved = self.shifted(base, count.map_or(0, |count| count.by), Some(Cap::Length))?;
        Some(Moved {
            limit: if count.is_some() {
                moved.limit
            } else {
                OffsetLimit::AtLeast
            },
            ..moved
        })
    }

    fn slice_moves(
        &self,
        callee: usize,
        args: &[usize],
    ) -> impl Iterator<Item = (&[super::super::ResultField], Moved)> {
        self.numeric
            .slices
            .get(callee)
            .into_iter()
            .flatten()
            .filter_map(|piece| {
                let moved = self.moved(args[piece.parameter])?;
                if moved.limit == OffsetLimit::AtLeast {
                    return None;
                }
                Some((
                    piece.fields.as_ref(),
                    Moved {
                        limit: OffsetLimit::AtMost,
                        ..moved
                    },
                ))
            })
    }

    fn result_fields(&self, term: &Term) -> Vec<FieldMove> {
        match &term.kind {
            Kind::Copy(from) => self.fields[*from].clone(),
            Kind::Call(call) => self
                .slice_moves(call.callee, &call.args)
                .filter_map(|(path, moved)| {
                    let &[field] = path else { return None };
                    Some(FieldMove { field, moved })
                })
                .collect(),
            _ => Vec::new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Cap, Caps, Loop, Moved, OffsetLimit};
    use crate::Bounds;
    use crate::domain::{Bound, INFINITE};

    fn moves(calls: &[&[Option<Bound>]], cap: Option<Cap>) -> Vec<Vec<Option<Moved>>> {
        calls
            .iter()
            .map(|call| {
                call.iter()
                    .enumerate()
                    .map(|(param, by)| {
                        by.map(|by| Moved {
                            param,
                            by,
                            limit: OffsetLimit::Exact,
                            cap,
                        })
                    })
                    .collect()
            })
            .collect()
    }

    fn bounds(low: u64, high: u64) -> Bounds {
        Bounds::new(low, Some(high))
    }

    /// How each call to itself moves each parameter, and each parameter's
    /// closed form from the first call's values.
    struct Case<'a> {
        calls: &'a [&'a [Option<Bound>]],
        cap: Option<Cap>,
        first: &'a [Bounds],
        expected: &'a [Bounds],
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "a table of cases")]
    fn bounds_stepped_parameters_from_first_call() {
        let caps = Caps {
            pushed: Some(bounds(0, 100)),
            length: None,
            counts: false,
        };
        let cases = [
            // A countdown reaches zero.
            Case {
                calls: &[&[Some(-1)]],
                cap: None,
                first: &[bounds(3, 10)],
                expected: &[bounds(0, 10)],
            },
            // A count up beside it goes up as far as the countdown goes down.
            Case {
                calls: &[&[Some(-1), Some(1)]],
                cap: None,
                first: &[bounds(3, 10), bounds(2, 5)],
                expected: &[bounds(0, 10), bounds(2, 15)],
            },
            // Two steps down at a time allow half as many calls.
            Case {
                calls: &[&[Some(-2), Some(3)]],
                cap: None,
                first: &[bounds(0, 10), bounds(0, 0)],
                expected: &[bounds(0, 10), bounds(0, 15)],
            },
            // A list built one longer at each call, with nothing counting down,
            // is capped as building caps it.
            Case {
                calls: &[&[Some(1)]],
                cap: Some(Cap::Pushed),
                first: &[bounds(0, 3)],
                expected: &[bounds(0, 100)],
            },
            // A parameter one call passes something else is not bounded.
            Case {
                calls: &[&[Some(-1), Some(1)], &[Some(-1), None]],
                cap: None,
                first: &[bounds(0, 10), bounds(4, 5)],
                expected: &[bounds(0, 10), bounds(4, 5)],
            },
        ];
        for Case {
            calls,
            cap,
            first,
            expected,
        } in cases
        {
            let stepping =
                Loop::new(&moves(calls, cap), first.len(), caps).expect("something is stepped");
            let count = stepping.calls(first);
            let found: Vec<Bounds> = (0..first.len())
                .map(|param| stepping.value(param, first[param], count))
                .collect();
            assert_eq!(found, expected, "{calls:?}");
        }
    }

    /// A count up beside a countdown moves their difference by two at each
    /// call.
    #[test]
    fn bounds_relations_of_stepped_parameters() {
        let stepping = Loop::new(&moves(&[&[Some(-1), Some(1)]], None), 2, Caps::default())
            .expect("something is stepped");
        let count = stepping.calls(&[bounds(0, 10), bounds(0, 5)]);
        assert_eq!(stepping.relation(0, 1, 5, count), 5);
        assert_eq!(stepping.relation(1, 0, 5, count), 25);
        assert_eq!(stepping.relation(1, 0, 5, None), INFINITE);
    }

    /// As many calls as a word counts, times a step this wide, is more than a
    /// `Bound` holds.
    #[test]
    fn a_step_too_wide_to_multiply_bounds_nothing() {
        let first = [bounds(0, u64::MAX), bounds(2, 2)];
        for by in [1 << 63, 5 << 100, Bound::MAX] {
            let stepping = Loop::new(&moves(&[&[Some(-1), Some(by)]], None), 2, Caps::default())
                .expect("something is stepped");
            let count = stepping.calls(&first);
            assert_eq!(stepping.value(1, first[1], count), Bounds::new(2, None));
            assert_eq!(stepping.relation(1, 0, 2, count), INFINITE);
            assert_eq!(stepping.relation(0, 1, 5, count), 5);
        }
    }

    #[test]
    fn paired_steps_require_every_back_edge() {
        let variable = Bounds::new(0, None);
        let stepped = moves(&[&[Some(-2), Some(3)], &[Some(-4), Some(6)]], None);
        let plan = Loop::new(&stepped, 2, Caps::default()).unwrap();
        let pair = &plan.pairs[0];
        let entry = pair
            .entry(&[Bounds::at(10), Bounds::at(0)], None, &[])
            .unwrap();
        assert_eq!(
            pair.bounds(&entry, Bounds::at(0), variable).1,
            Bounds::at(15)
        );

        let other = moves(&[&[Some(-2), Some(3)], &[Some(-4), Some(7)]], None);
        assert!(
            Loop::new(&other, 2, Caps::default())
                .unwrap()
                .pairs
                .is_empty()
        );
    }

    #[test]
    fn the_quotient_bound_requires_an_invariant_factor_on_every_entry() {
        use crate::solve::{Divisor, ProductLimit};

        let whole = Divisor::whole(2);
        let product = ProductLimit {
            product: 0,
            divisor: whole,
            high: 17,
        };
        let values = [Bounds::ANY, Bounds::at(2), Bounds::ANY];
        for step in [0, -1] {
            let edges = moves(&[&[Some(-1), Some(1), Some(step)]], None);
            let plan = Loop::new(&edges, 3, Caps::default()).unwrap();
            let pair = &plan.pairs[0];
            let entry = pair
                .entry(&values, None, std::slice::from_ref(&product))
                .unwrap();
            assert_eq!(pair.quotient(&entry, 1, whole), (step == 0).then_some(19));
            let mut joined = Some(entry);
            pair.entry(&values, None, &[])
                .unwrap()
                .merge(&mut joined, None);
            assert_eq!(pair.quotient(joined.as_ref().unwrap(), 1, whole), None);
        }
    }

    #[test]
    fn the_quotient_bound_is_by_the_anchor_less_what_every_entry_takes_off() {
        use crate::solve::{Divisor, ProductLimit};

        let less = |less| Divisor { param: 2, less };
        let product = |divisor| ProductLimit {
            product: 0,
            divisor,
            high: 17,
        };
        let values = [Bounds::ANY, Bounds::at(0), Bounds::ANY];
        let edges = moves(&[&[Some(-1), Some(1), Some(0)]], None);
        let plan = Loop::new(&edges, 3, Caps::default()).unwrap();
        let pair = &plan.pairs[0];
        let entry = |divisor| pair.entry(&values, None, &[product(divisor)]).unwrap();
        let inside = entry(less(2));
        assert_eq!(pair.quotient(&inside, 1, less(2)), Some(17));
        assert_eq!(pair.quotient(&inside, 1, less(0)), None);
        // A sum past what it is where the divisor is nought has the anchor
        // past what is taken off it.
        assert_eq!(pair.anchors_past(&inside, 1).collect::<Vec<_>>(), [(2, 3)]);
        assert_eq!(pair.anchors_past(&inside, 0).count(), 0);
        let mut joined = Some(inside);
        entry(less(3)).merge(&mut joined, None);
        let joined = joined.unwrap();
        for by in [0, 2, 3] {
            assert_eq!(pair.quotient(&joined, 1, less(by)), None);
        }
        assert_eq!(pair.anchors_past(&joined, 1).count(), 0);
    }

    #[test]
    fn reset_bounds_the_run_after_a_multi_byte_separator() {
        let options = [&[Some(-1), Some(1)][..], &[Some(-3), None]];
        let mut edges = moves(&options, None);
        edges[1][0].as_mut().unwrap().limit = OffsetLimit::AtMost;
        edges[1][1] = Some(Moved::constant(0));
        let stepping = Loop::new(&edges, 2, Caps::default()).unwrap();
        let pair = &stepping.pairs[0];
        let entry = pair
            .entry(&[Bounds::at(100), Bounds::at(0)], None, &[])
            .unwrap();
        assert_eq!(
            pair.bounds(&entry, Bounds::at(2), Bounds::ANY).1,
            bounds(0, 98)
        );

        // Restarting at four after consuming three can grow the potential.
        edges[1][1] = Some(Moved::constant(4));
        assert!(
            Loop::new(&edges, 2, Caps::default()).is_none_or(|stepping| stepping.pairs.is_empty())
        );
    }

    #[test]
    fn a_resetting_count_is_bounded_by_a_list_but_not_an_unbounded_natural() {
        let mut edges = moves(&[&[Some(-1), Some(1)], &[Some(-1), None]], None);
        edges[1][1] = Some(Moved::constant(0));
        let mut stepping = Loop::new(&edges, 2, Caps::default()).unwrap();
        let pair = &mut stepping.pairs[0];
        for limit in [Bounds::ANY, bounds(0, 255)] {
            pair.limits[0] = limit;
            let entry = pair
                .entry(&[Bounds::ANY, Bounds::at(0)], None, &[])
                .unwrap();
            assert_eq!(pair.bounds(&entry, Bounds::ANY, Bounds::ANY).1, limit);
        }
    }

    #[test]
    fn growing_buffer_bounds_a_counter_only_if_it_keeps_up() {
        let mut edges = moves(&[&[Some(1), Some(1)]], None);
        edges[0][1].as_mut().unwrap().limit = OffsetLimit::AtLeast;
        let stepping = Loop::new(&edges, 2, Caps::default()).unwrap();
        let pair = &stepping.pairs[0];
        let entry = pair
            .entry(&[Bounds::at(1), Bounds::at(1)], None, &[])
            .unwrap();
        let mut parameters = [Bounds::ANY, bounds(1, 16)];
        pair.bound_ordered_parameters(&entry, &mut parameters);
        assert_eq!(parameters, [bounds(0, 16), bounds(1, 16)]);

        edges[0][1].as_mut().unwrap().by = 0;
        assert!(
            Loop::new(&edges, 2, Caps::default()).is_none_or(|stepping| stepping.pairs.is_empty())
        );
    }

    /// Nothing counting down and nothing capping a parameter that goes up
    /// leaves it to climbing.
    #[test]
    fn leaves_unbounded_count_up_to_climbing() {
        assert_eq!(
            Loop::new(&moves(&[&[Some(1)]], None), 1, Caps::default()),
            None
        );
    }
}
