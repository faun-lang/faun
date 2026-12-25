//! Bounds of values that follow from the branches around them.
//!
//! A class gives the values that a value can have anywhere it is read. Inside
//! an arm that is taken when `v < 4`, `v` can be smaller than its class allows,
//! and converting it to two bits there loses nothing. The class can't express
//! this, because the same value is also read outside the arm. This module finds
//! such bounds once, so that each target doesn't have to.

use super::model::{Exit, Range};
use super::{Binary, Class, Op, Program, RegionId, Relation, ValueId, Width, model::Comparison};

/// Returns which conversions never change the value, indexed by the value that
/// each writes.
///
/// A target can use the source of such a conversion directly. The source
/// program may already have proved that the value fits. Otherwise the proof
/// comes from the branches around the conversion, the value's class or the
/// width of its load.
#[must_use]
pub fn conversions_taking_nothing(program: &Program) -> Vec<bool> {
    walked(program).whole
}

/// Returns which divisions and remainders have a divisor that can't be zero,
/// indexed by the value that each writes.
///
/// A target can then leave out the test for zero. Such a divisor is one of
/// these:
///
/// - a constant other than zero
/// - a value whose class excludes zero
/// - a value that an enclosing arm has tested
/// - a loop parameter that is given such a value on every edge into the loop
#[must_use]
pub fn nonzero_divisors(program: &Program) -> Vec<bool> {
    walked(program).divisors
}

/// Returns upper bounds for the results of branches and for loop parameters.
///
/// Both lists are indexed by value, with `None` where no tighter bound is
/// known. An arm taken when `v < c` that yields `v` yields less than `c`, so a
/// branch's result can have a tighter bound than its class.
///
/// The rules for a loop parameter are checked once against the loop's continue
/// edges, without repeating them until they settle. Suppose the parameter
/// starts at most `hi`. It stays at most `hi` if every continue edge passes
/// it on in one of these ways:
///
/// - Unchanged. A parameter that starts at a constant and is unchanged on every
///   edge gets no bound, because it is that constant.
/// - Less one, on a path where it isn't zero.
/// - Less one, on a path where the new value isn't zero, if it started nonzero.
///
/// The other edges can pass it on plus one, on a path where it is below `n`, if
/// `n` is at most `N`. It then stays at most the larger of `hi` and `N`.
///
/// It can also go up by one on every edge while another parameter goes down by
/// one from at most `h` to zero. Their sum doesn't change, so it stays at most
/// `hi + h`. This rule is only used if that total fits in a byte and the word
/// is at most 16 bits.
///
/// The initial value of a loop parameter can itself be a sum of two bounded
/// values, the bitwise AND with a bounded value, or one less than a value that
/// isn't zero. Only one such step is followed. No other parameters are bounded.
#[must_use]
pub(super) fn highs(program: &Program) -> (Vec<Option<u64>>, Vec<Option<u64>>) {
    let walk = walked(program);
    (walk.highs, walk.params)
}

fn walked(program: &Program) -> Walk<'_> {
    let count = program.values_count();
    let mut walk = Walk {
        program,
        definitions: program.definitions(),
        path: Vec::new(),
        whole: vec![false; count],
        highs: vec![None; count],
        params: vec![None; count],
        nonzero: vec![false; count],
        divisors: vec![false; count],
    };
    for function in program.functions() {
        if let Some(body) = function.body() {
            walk.region(body);
        }
    }
    walk
}

const fn loaded_max(width: Width) -> Option<u64> {
    match width {
        Width::Byte => Some(0xff),
        Width::Bits16 => Some(0xffff),
        Width::Bits32 => Some(0xffff_ffff),
        Width::Bits64 | Width::Word => None,
    }
}

/// A comparison known on the current path, and whether it holds or fails.
#[derive(Clone, Copy)]
struct Found {
    comparison: Comparison,
    holds: bool,
}

struct Walk<'a> {
    program: &'a Program,
    definitions: super::definitions::Definitions<'a>,
    /// The comparisons known from the enclosing arms.
    path: Vec<Found>,
    whole: Vec<bool>,
    /// The upper bound of each branch result, from the values its arms yield.
    highs: Vec<Option<u64>>,
    /// The upper bound of each loop parameter, from how it counts.
    params: Vec<Option<u64>>,
    /// Whether each value is a loop parameter that is never zero in its loop.
    nonzero: Vec<bool>,
    /// Whether the divisor of each division is known not to be zero.
    divisors: Vec<bool>,
}

/// The largest bound given to a counter that goes up while another goes down.
///
/// A machine with a word of at most 16 bits counts more cheaply in a byte
/// register than in a word. With a wider bound or on a wider machine, the
/// narrower class would only add a conversion to each iteration.
const PAIRED_MOST: u64 = 0xFF;
const PAIRED_WORD_BITS: u16 = 16;

enum Step {
    /// Unchanged, or one less without going below zero.
    Down,
    /// One more, on a path where it is below a value that is at most this.
    Up(u64),
}

/// A continue edge of a loop: the comparisons known on its path, and the values
/// it passes on.
struct Edge {
    path: Vec<Found>,
    values: Range,
}

impl Walk<'_> {
    /// Collects the continue edges of the loop with body `region`, without
    /// those of inner loops.
    fn continues(&self, region: RegionId, path: &mut Vec<Found>, edges: &mut Vec<Edge>) {
        for (op, _) in self.program.walk(region) {
            if let Op::If {
                condition,
                then_region,
                else_region,
            } = *op
            {
                for (arm, held) in [(then_region, true), (else_region, false)] {
                    let depth = path.len();
                    path.extend(self.found(condition, held));
                    self.continues(arm, path, edges);
                    path.truncate(depth);
                }
            }
        }
        if let Some(terminator) = self.program.region(region).terminator
            && terminator.exit == Exit::Continue
        {
            edges.push(Edge {
                path: path.clone(),
                values: terminator.values,
            });
        }
    }

    /// Returns the comparison known in the arm where `condition` is `held`. If
    /// the condition is a comparison tested for equality with zero, the result
    /// is that comparison, negated.
    fn found(&self, condition: ValueId, held: bool) -> Option<Found> {
        let Some(Op::Compare {
            relation,
            left,
            right,
        }) = self.definitions.op(condition)
        else {
            return None;
        };
        if relation == Relation::Equal
            && self.definitions.number(right) == Some(0)
            && let Some(negated) = self.found(left, !held)
        {
            return Some(negated);
        }
        Some(Found {
            comparison: Comparison::new(relation, left, right),
            holds: held,
        })
    }

    /// Returns the upper bound of `value` that `found` gives. If `v < c` holds,
    /// `v` is at most `c - 1`. If `c < v` fails, `v` is at most `c`.
    fn most(&self, found: Found, value: ValueId) -> Option<u64> {
        let Comparison {
            relation: Relation::Less,
            left,
            right,
        } = found.comparison
        else {
            return None;
        };
        match found.holds {
            true if left == value => self.definitions.number(right)?.checked_sub(1),
            false if right == value => self.definitions.number(left),
            _ => None,
        }
    }

    /// Returns whether `found` shows that `value` isn't zero, because `v == 0`
    /// fails or `c < v` holds.
    fn excludes_zero(&self, found: Found, value: ValueId) -> bool {
        let Comparison {
            relation,
            left,
            right,
        } = found.comparison;
        match relation {
            Relation::Equal => {
                !found.holds
                    && ((left == value && self.definitions.number(right) == Some(0))
                        || (right == value && self.definitions.number(left) == Some(0)))
            }
            Relation::Less => found.holds && right == value,
            Relation::FloatNotAbove(_) => false,
        }
    }

    fn region(&mut self, region: RegionId) {
        for (op, results) in self.program.walk(region) {
            match *op {
                Op::Convert { value } => {
                    self.whole[results[0].index()] = self.program.fitted.contains(&results[0])
                        || self.below(value, self.program.class(results[0]));
                }
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    let answers = [(then_region, true), (else_region, false)]
                        .map(|(arm, held)| self.arm(arm, self.found(condition, held)));
                    for (at, &result) in results.iter().enumerate() {
                        // An arm that doesn't yield gives the results no
                        // values.
                        self.highs[result.index()] = answers
                            .iter()
                            .flatten()
                            .map(|highs| highs[at])
                            .try_fold(0, |most, high| Some(most.max(high?)));
                    }
                }
                Op::Loop { initial, body } => self.loop_body(initial, body),
                Op::Binary {
                    op: Binary::Div | Binary::Mod,
                    right,
                    ..
                } => self.divisors[results[0].index()] = self.is_nonzero(right),
                _ => {}
            }
        }
    }

    fn loop_body(&mut self, initial: Range, body: RegionId) {
        self.bound_params(initial, body);
        for param in self.nonzero_params(initial, body) {
            self.nonzero[param.index()] = true;
        }
        self.region(body);
    }

    /// Returns the loop parameters that are never zero. Each one starts
    /// nonzero, and every continue edge passes on the parameter itself or a
    /// value that isn't zero on that path.
    fn nonzero_params(&self, initial: Range, body: RegionId) -> Vec<ValueId> {
        let program = self.program;
        let mut edges = Vec::new();
        self.continues(body, &mut Vec::new(), &mut edges);
        let params = program.values(program.region(body).params);
        let starts = program.values(initial);
        params
            .iter()
            .zip(starts)
            .enumerate()
            .filter(|&(at, (&param, &start))| {
                self.is_nonzero(start)
                    && edges.iter().all(|edge| {
                        let passed = program.values(edge.values)[at];
                        passed == param
                            || self.is_nonzero(passed)
                            || self.finds_nonzero(&edge.path, passed)
                    })
            })
            .map(|(_, (&param, _))| param)
            .collect()
    }

    /// Bounds each loop parameter that a rule of [`highs`] recognizes.
    fn bound_params(&mut self, initial: Range, body: RegionId) {
        let program = self.program;
        let mut edges = Vec::new();
        self.continues(body, &mut Vec::new(), &mut edges);
        if edges.is_empty() {
            return;
        }
        let params = program.values(program.region(body).params);
        let starts = program.values(initial);
        let mut down = Vec::new();
        for (at, (&param, &start)) in params.iter().zip(starts).enumerate() {
            // A parameter that starts at a constant and never changes is that
            // constant, so a bound adds nothing.
            if self.definitions.number(start).is_some()
                && edges
                    .iter()
                    .all(|edge| program.values(edge.values)[at] == param)
            {
                continue;
            }
            let nonzero = self.is_nonzero(start);
            let Some(start) = self.start_high(start) else {
                continue;
            };
            let most = edges.iter().try_fold(start, |most, edge| {
                let passed = program.values(edge.values)[at];
                match self.step(param, passed, &edge.path, nonzero)? {
                    Step::Down => Some(most),
                    Step::Up(bound) => Some(most.max(bound)),
                }
            });
            if most.is_some() && self.every_edge(&edges, param, at, Binary::Sub) {
                down.push(start);
            }
            self.params[param.index()] = most;
        }
        if let Some(&left) = down.iter().min() {
            self.bound_paired(initial, body, &edges, left);
        }
    }

    /// Bounds each parameter that every edge increases by one while another
    /// counts down to zero from at most `left`. Their sum doesn't change, so
    /// the parameter is at most its initial value plus `left`.
    fn bound_paired(&mut self, initial: Range, body: RegionId, edges: &[Edge], left: u64) {
        let program = self.program;
        if program.word().bits() > PAIRED_WORD_BITS {
            return;
        }
        let params = program.values(program.region(body).params);
        let starts = program.values(initial);
        for (at, (&param, &start)) in params.iter().zip(starts).enumerate() {
            if self.params[param.index()].is_none()
                && self.every_edge(edges, param, at, Binary::Add)
                && let Some(start) = self.start_high(start)
            {
                self.params[param.index()] = start
                    .checked_add(left)
                    .filter(|&total| total <= PAIRED_MOST);
            }
        }
    }

    /// Returns whether every edge passes on `param`, the parameter at index
    /// `at`, as `param op 1`.
    fn every_edge(&self, edges: &[Edge], param: ValueId, at: usize, op: Binary) -> bool {
        let one = |value: ValueId| self.definitions.number(value) == Some(1);
        edges.iter().all(|edge| {
            let passed = self.program.values(edge.values)[at];
            match self.definitions.op(passed) {
                Some(Op::Binary {
                    op: stepped,
                    left,
                    right,
                }) if stepped == op => {
                    (left == param && one(right))
                        || (op == Binary::Add && right == param && one(left))
                }
                _ => false,
            }
        })
    }

    fn is_nonzero(&self, value: ValueId) -> bool {
        self.nonzero[value.index()]
            || self.finds_nonzero(&self.path, value)
            || self
                .definitions
                .number(value)
                .is_some_and(|number| number != 0)
            || self
                .program
                .class(value)
                .facts()
                .is_some_and(|facts| facts.low > 0)
    }

    fn finds_nonzero(&self, path: &[Found], value: ValueId) -> bool {
        path.iter().any(|&found| self.excludes_zero(found, value))
    }

    /// Returns how `passed` changes `param` on a continue edge under `path`.
    ///
    /// `param - 1` counts as a step down only if it can't go below zero. Either
    /// `param` isn't zero on this path, or `param` starts nonzero and
    /// `param - 1` isn't zero on this path.
    fn step(
        &self,
        param: ValueId,
        passed: ValueId,
        path: &[Found],
        started_nonzero: bool,
    ) -> Option<Step> {
        if passed == param {
            return Some(Step::Down);
        }
        let Some(Op::Binary { op, left, right }) = self.definitions.op(passed) else {
            return None;
        };
        let one = |value: ValueId| self.definitions.number(value) == Some(1);
        match op {
            Binary::Sub if left == param && one(right) => (self.finds_nonzero(path, param)
                || (started_nonzero && self.finds_nonzero(path, passed)))
            .then_some(Step::Down),
            Binary::Add if (left == param && one(right)) || (right == param && one(left)) => {
                path.iter().find_map(|found| {
                    let Comparison {
                        relation,
                        left,
                        right,
                    } = found.comparison;
                    (found.holds && relation == Relation::Less && left == param)
                        .then(|| self.high(right))
                        .flatten()
                        .map(Step::Up)
                })
            }
            _ => None,
        }
    }

    /// Walks an arm where `found` is known. Returns the upper bound of each
    /// value the arm yields, or `None` if it doesn't yield.
    fn arm(&mut self, region: RegionId, found: Option<Found>) -> Option<Vec<Option<u64>>> {
        let depth = self.path.len();
        self.path.extend(found);
        self.region(region);
        let answers = self
            .program
            .region(region)
            .terminator
            .filter(|terminator| terminator.exit == Exit::Yield)
            .map(|terminator| {
                self.program
                    .values(terminator.values)
                    .iter()
                    .map(|&value| self.high(value))
                    .collect()
            });
        self.path.truncate(depth);
        answers
    }

    /// Returns the upper bound of `value` on the current path, if one is known.
    fn high(&self, value: ValueId) -> Option<u64> {
        self.high_stepping(value, false)
    }

    /// Returns the upper bound of a loop parameter's initial value or a
    /// conversion's source. This also looks at the operands of a sum,
    /// difference or mask.
    fn start_high(&self, value: ValueId) -> Option<u64> {
        self.high_stepping(value, true)
    }

    /// Returns the upper bound of `value`. If `steps` is set, it also looks at
    /// the operands of a sum, difference or mask, but no further back than
    /// that.
    fn high_stepping(&self, value: ValueId, steps: bool) -> Option<u64> {
        let declared = self
            .program
            .class(value)
            .facts()
            .and_then(|facts| facts.high);
        self.path
            .iter()
            .filter_map(|&found| self.most(found, value))
            .chain(declared)
            .chain(self.read(value))
            .chain(self.definitions.number(value))
            .chain(self.highs[value.index()])
            .chain(self.params[value.index()])
            .chain(self.converted(value, steps))
            .chain(steps.then(|| self.stepped(value)).flatten())
            .min()
    }

    /// Returns the upper bound of a sum, a difference or a mask.
    ///
    /// A sum counts only if its total can't overflow, and a difference only if
    /// it takes one from a value that isn't zero. A mask is at most either
    /// operand.
    fn stepped(&self, value: ValueId) -> Option<u64> {
        let Some(Op::Binary { op, left, right }) = self.definitions.op(value) else {
            return None;
        };
        match op {
            Binary::Add => self
                .high_stepping(left, false)?
                .checked_add(self.high_stepping(right, false)?)
                .filter(|&total| self.holds(value, total)),
            Binary::Sub if self.definitions.number(right) == Some(1) && self.is_nonzero(left) => {
                self.high_stepping(left, false)?.checked_sub(1)
            }
            Binary::And => [left, right]
                .into_iter()
                .filter_map(|side| self.high_stepping(side, false))
                .min(),
            _ => None,
        }
    }

    /// Returns whether a sum of up to `total` fits in the class of `value`. A
    /// word can be as narrow as 16 bits.
    fn holds(&self, value: ValueId, total: u64) -> bool {
        let class = self.program.class(value);
        if class.width().is_some() {
            keeps(class, total)
        } else {
            u16::try_from(total).is_ok()
        }
    }

    /// Returns the upper bound of the source of a conversion. Converting a
    /// value never makes it larger.
    fn converted(&self, value: ValueId, steps: bool) -> Option<u64> {
        match self.definitions.op(value) {
            Some(Op::Convert { value: source }) => self.high_stepping(source, steps),
            _ => None,
        }
    }

    /// Returns the bound given by the operation that produced `value`. A
    /// comparison returns zero or one, and a load is limited by its width.
    fn read(&self, value: ValueId) -> Option<u64> {
        match self.definitions.op(value)? {
            Op::Compare { .. } => Some(1),
            Op::Load { width, .. } => loaded_max(width),
            _ => None,
        }
    }

    /// Returns whether `class` can hold `value` on the current path.
    fn below(&self, value: ValueId, class: Class) -> bool {
        self.start_high(value)
            .is_some_and(|high| keeps(class, high))
    }
}

/// Returns whether `class` can hold every number up to `high`.
fn keeps(class: Class, high: u64) -> bool {
    class
        .width()
        .is_some_and(|width| width >= 64 || high >> width == 0)
}
